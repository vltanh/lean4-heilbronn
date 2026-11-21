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

/-! The scalar contradiction of the HA/RE route Rpmpmmpppmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmml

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

def splitBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((120267/200000),(74187017/100400000)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((281391/500000),(156699/200000)), ((83293/250000),(110777/200000)), ((101431/125000),1), ((31/251),(390939/1000000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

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
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-528819161483/20080000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-244611196705743/1008016000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5291515404537/25100000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-17963919/200000000))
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

def seeds : List Endpoint := [⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨157, false, (7219723351/12600200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨469, false, (2324465728002367/5040080000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨146, false, (8043894823117/20080000000000)⟩, ⟨457, false, (16642479293/62500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨46, false, (3282343576883/10040000000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (42877499599/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (23730057393/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (20875773020657/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (70619761191/200000000000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨249, true, (110514833281/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (244611196705743/1008016000000000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨89, true, (224968935939/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (219873227746167/502000000000000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (151385691/781250000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (10979902993619/25100000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (3005209037/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,6,9) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,7) true (7219723351/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((7219723351/12600200000))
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
    cap_seed hs (4,8,9) false (1854214230378077/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((1854214230378077/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (2324465728002367/5040080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((2324465728002367/5040080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (9681963776883/20080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((9681963776883/20080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (8048935321327/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((8048935321327/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (8043894823117/20080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((8043894823117/20080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (16642479293/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((16642479293/62500000000))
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
    cap_seed hs (3,4,6) true (2802705704997633/5040080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((2802705704997633/5040080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (39462338393619/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((39462338393619/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51441896359/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51441896359/63001000000))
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
    cap_seed hs (2,4,8) false (679657187/1260020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((679657187/1260020000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (21659797527/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21659797527/25200400000))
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
    cap_seed hs (2,3,4) true (14021346213/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((14021346213/25200400000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,8) false (61787017/100400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((61787017/100400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) true (3282343576883/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((3282343576883/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51240679699/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51240679699/63001000000))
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
    cap_seed hs (0,3,4) true (42877499599/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((42877499599/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (200871624214257/1008016000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-200871624214257/1008016000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (10737661606381/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-10737661606381/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (20875773020657/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-20875773020657/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (70619761191/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-70619761191/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (155028201/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-155028201/251000000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,4,9) true (110514833281/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-110514833281/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (244611196705743/1008016000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-244611196705743/1008016000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (170779425573/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-170779425573/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (6375094527844001/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-6375094527844001/25200400000000000))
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
    floor_seed hs (0,8,9) true (224968935939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-224968935939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (0,4,9) true (219873227746167/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-219873227746167/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (20123500401/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-20123500401/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-3404047353557/7843750000000))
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
    floor_seed hs (0,3,4) true (10979902993619/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-10979902993619/25100000000000))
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
    floor_seed hs (0,2,4) true (2299797527/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2299797527/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (-1,[34, 247]), (1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [[(1,[234, 467]), (-1,[246, 347]), (-1,[247, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,7,9⟩
def clause : Clause := [[(-1,[238, 789]), (1,[278, 389]), (-1,[289, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 6 7
def clause : Clause := [[(-1,[246, 37]), (-1,[467, 23]), (1,[267, 34]), (-1,[247, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(1,[137, 48]), (-1,[178, 34]), (-1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (1,[157, 234]), (-1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(-1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (1,[379, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (-1,[56, 249]), (1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (1,[567, 134]), (-1,[467, 135]), (-1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 3 4 1 6
def clause : Clause := [[(1,[134, 679]), (-1,[146, 379]), (-1,[136, 479]), (-1,[346, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (-1,[247]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,0,2,7,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (-1,[247, 148]), (1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,6,7,8⟩
def clause : Clause := [[(-1,[246, 478]), (-1,[247, 468]), (1,[248, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(1,[134, 168]), (-1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 9 0 5 6 8
def clause : Clause := [[(-1,[56, 289]), (-1,[568, 29]), (1,[68, 259]), (-1,[58, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,4,1,8)
def clause : Clause := [[(-1,[124]), (1,[128]), (-1,[248]), (1,[148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (1,[47, 248]), (-1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 8 3 5 6 9
def clause : Clause := [[(-1,[356, 789]), (-1,[569, 378]), (-1,[369, 578]), (1,[359, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.supportPent (4,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(1,[278]), (-1,[289]), (1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(1,[126, 59]), (-1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 6 9 0 2 1 7
def clause : Clause := [[(-1,[12, 679]), (1,[127, 69]), (-1,[17, 269]), (-1,[27, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨9,5,1,6,8⟩
def clause : Clause := [[(-1,[159, 689]), (1,[569, 189]), (-1,[589, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨9,3,5,1,6⟩
def clause : Clause := [[(-1,[359, 169]), (1,[139, 569]), (-1,[369, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 7 8 2 3 5 9
def clause : Clause := [[(-1,[235, 789]), (1,[359, 278]), (-1,[259, 378]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C148

namespace C149
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 8 0 2 5 6
def clause : Clause := [[(-1,[25, 678]), (1,[256, 78]), (-1,[56, 278]), (-1,[26, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (1,[257]), (-1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,0,2,7,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    signed_clause hs C105.terms (by simpa [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C106.terms (by simpa [C106.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    signed_clause hs C139.terms (by
      have h := p.upper_area.2
      norm_num [C139.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    signed_clause hs C148.terms (by
      have h := p.upper_area.1
      norm_num [C148.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 70, 57], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 1, [80, 67, 57], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [22, 76, 50], ⟨278, false, (176701/500000)⟩⟩, ⟨.polynomial 3, [70, 69, 40], ⟨289, true, (385163/1000000)⟩⟩, ⟨.polynomial 4, [62, 58, 47], ⟨359, true, (6093/20000)⟩⟩, ⟨.polynomial 5, [13, 53, 45], ⟨147, false, (9107/20000)⟩⟩, ⟨.polynomial 6, [52, 50, 46], ⟨158, true, (226989/500000)⟩⟩, ⟨.polynomial 7, [94, 89, 93, 91, 35], ⟨46, true, (4587/40000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (4587/40000)⟩, ⟨158, true, (226989/500000)⟩, ⟨147, false, (9107/20000)⟩, ⟨359, true, (6093/20000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨278, false, (176701/500000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 74, 83, 76, 27], ⟨126, true, (102471/1000000)⟩⟩, ⟨.polynomial 9, [101, 70, 98, 74, 44], ⟨358, true, (21331/200000)⟩⟩, ⟨.polynomial 10, [9, 71, 88, 74, 35], ⟨138, true, (77469/500000)⟩⟩, ⟨.polynomial 11, [111, 73, 104, 85, 36], ⟨47, true, (51813/500000)⟩⟩, ⟨.polynomial 12, [88, 74, 86, 76, 37], ⟨147, true, (217419/1000000)⟩⟩, ⟨.polynomial 13, [88, 75, 87, 76, 38], ⟨467, true, (4979/50000)⟩⟩, ⟨.polynomial 14, [88, 74, 86, 76, 39], ⟨479, true, (16187/100000)⟩⟩, ⟨.polynomial 15, [91, 72, 6, 79, 24], ⟨123, true, (158291/500000)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (158291/500000)⟩, ⟨479, true, (16187/100000)⟩, ⟨467, true, (4979/50000)⟩, ⟨147, true, (217419/1000000)⟩, ⟨47, true, (51813/500000)⟩, ⟨138, true, (77469/500000)⟩, ⟨358, true, (21331/200000)⟩, ⟨126, true, (102471/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 61, 84, 69, 34], ⟨149, true, (106347/1000000)⟩⟩, ⟨.polynomial 17, [81, 58, 74, 0, 26], ⟨139, true, (84039/500000)⟩⟩, ⟨.polynomial 18, [11, 59, 63, 60, 22], ⟨189, true, (121907/1000000)⟩⟩, ⟨.polynomial 19, [97, 55, 15, 74, 16], ⟨389, true, (125831/1000000)⟩⟩, ⟨.polynomial 20, [95, 110, 6, 121, 94, 111, 55], ⟨267, true, (1067/10000)⟩⟩, ⟨.polynomial 21, [78, 106, 62, 114, 3, 13, 52], ⟨369, true, (133721/1000000)⟩⟩, ⟨.polynomial 22, [62, 115, 77, 108, 11, 10, 51], ⟨137, true, (162729/1000000)⟩⟩, ⟨.polynomial 23, [78, 108, 59, 116, 3, 11, 52], ⟨379, true, (153483/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (153483/1000000)⟩, ⟨137, true, (162729/1000000)⟩, ⟨369, true, (133721/1000000)⟩, ⟨267, true, (1067/10000)⟩, ⟨389, true, (125831/1000000)⟩, ⟨189, true, (121907/1000000)⟩, ⟨139, true, (84039/500000)⟩, ⟨149, true, (106347/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [2, 123, 90, 116, 22, 108, 50], ⟨236, true, (8727/50000)⟩⟩, ⟨.polynomial 25, [82, 108, 66, 117, 7, 109, 53], ⟨369, true, (155579/1000000)⟩⟩, ⟨.polynomial 26, [118, 100, 84, 126, 116, 103, 51], ⟨57, true, (228429/1000000)⟩⟩, ⟨.polynomial 27, [86, 101, 4, 104, 85, 103, 30], ⟨234, true, (289359/1000000)⟩⟩, ⟨.polynomial 28, [86, 101, 83, 105, 18, 102, 53], ⟨578, true, (21349/200000)⟩⟩, ⟨.polynomial 29, [87, 101, 5, 106, 24, 103, 54], ⟨579, true, (213067/1000000)⟩⟩, ⟨.polynomial 30, [70, 2, 85, 106, 19, 104, 50], ⟨137, true, (194381/1000000)⟩⟩, ⟨.polynomial 31, [86, 103, 67, 3, 11, 105, 51], ⟨379, true, (33371/200000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (33371/200000)⟩, ⟨137, true, (194381/1000000)⟩, ⟨579, true, (213067/1000000)⟩, ⟨578, true, (21349/200000)⟩, ⟨234, true, (289359/1000000)⟩, ⟨57, true, (228429/1000000)⟩, ⟨369, true, (155579/1000000)⟩, ⟨236, true, (8727/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [119, 23, 84, 130, 116, 108, 50], ⟨46, true, (140807/1000000)⟩⟩, ⟨.polynomial 33, [120, 99, 85, 127, 117, 105, 63], ⟨259, true, (157039/500000)⟩⟩, ⟨.polynomial 34, [98, 100, 91, 106, 97, 102, 56], ⟨146, true, (7813/40000)⟩⟩, ⟨.polynomial 35, [135, 93, 109, 127, 131, 100, 59], ⟨47, true, (119337/1000000)⟩⟩, ⟨.polynomial 36, [112, 94, 105, 101, 110, 95, 30], ⟨235, true, (17469/50000)⟩⟩, ⟨.polynomial 37, [73, 96, 18, 95, 76, 27, 48], ⟨178, true, (7/64)⟩⟩, ⟨.polynomial 38, [137, 95, 122, 22, 135, 97, 71], ⟨256, true, (81939/500000)⟩⟩, ⟨.polynomial 39, [116, 8, 90, 23, 113, 98, 53], ⟨257, true, (35547/200000)⟩⟩]
def state4 : List Endpoint := [⟨257, true, (35547/200000)⟩, ⟨256, true, (81939/500000)⟩, ⟨178, true, (7/64)⟩, ⟨235, true, (17469/50000)⟩, ⟨47, true, (119337/1000000)⟩, ⟨146, true, (7813/40000)⟩, ⟨259, true, (157039/500000)⟩, ⟨46, true, (140807/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨257, true, (35547/200000)⟩, ⟨256, true, (81939/500000)⟩, ⟨178, true, (7/64)⟩, ⟨235, true, (17469/50000)⟩, ⟨47, true, (119337/1000000)⟩, ⟨146, true, (7813/40000)⟩, ⟨259, true, (157039/500000)⟩, ⟨46, true, (140807/1000000)⟩, ⟨379, true, (33371/200000)⟩, ⟨137, true, (194381/1000000)⟩, ⟨579, true, (213067/1000000)⟩, ⟨578, true, (21349/200000)⟩, ⟨234, true, (289359/1000000)⟩, ⟨57, true, (228429/1000000)⟩, ⟨369, true, (155579/1000000)⟩, ⟨236, true, (8727/50000)⟩, ⟨267, true, (1067/10000)⟩, ⟨389, true, (125831/1000000)⟩, ⟨189, true, (121907/1000000)⟩, ⟨139, true, (84039/500000)⟩, ⟨149, true, (106347/1000000)⟩, ⟨479, true, (16187/100000)⟩, ⟨467, true, (4979/50000)⟩, ⟨147, true, (217419/1000000)⟩, ⟨138, true, (77469/500000)⟩, ⟨358, true, (21331/200000)⟩, ⟨126, true, (102471/1000000)⟩, ⟨147, false, (9107/20000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨469, false, (2324465728002367/5040080000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨457, false, (16642479293/62500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (42877499599/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (70619761191/200000000000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨249, true, (110514833281/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (244611196705743/1008016000000000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (224968935939/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (3005209037/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 34, 36, 40, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 78, 79, 81, 85, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 126, 127, 128, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [88, 19, 82, 80, 86, 74, 50], ⟨469, true, (45339/200000)⟩⟩, ⟨.polynomial 40, [89, 20, 83, 81, 87, 75, 35], ⟨123, true, (32441/100000)⟩⟩, ⟨.polynomial 41, [3, 21, 84, 78, 8, 76, 52], ⟨569, true, (44643/250000)⟩⟩, ⟨.polynomial 42, [74, 12, 25, 79, 73, 77, 44], ⟨567, true, (8969/62500)⟩⟩, ⟨.polynomial 43, [112, 68, 101, 86, 110, 3, 52], ⟨69, true, (4739/50000)⟩⟩, ⟨.polynomial 44, [106, 66, 100, 78, 104, 16, 43], ⟨78, true, (177127/1000000)⟩⟩, ⟨.polynomial 45, [18, 8, 95, 79, 4, 73, 47], ⟨278, true, (31891/200000)⟩⟩, ⟨.polynomial 46, [83, 68, 72, 80, 26, 18, 45], ⟨178, true, (116459/1000000)⟩⟩]
def state5 : List Endpoint := [⟨178, true, (116459/1000000)⟩, ⟨278, true, (31891/200000)⟩, ⟨78, true, (177127/1000000)⟩, ⟨69, true, (4739/50000)⟩, ⟨567, true, (8969/62500)⟩, ⟨569, true, (44643/250000)⟩, ⟨123, true, (32441/100000)⟩, ⟨469, true, (45339/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [13, 16, 82, 29, 87, 71, 49], ⟨679, true, (51191/500000)⟩⟩, ⟨.polynomial 48, [110, 70, 84, 101, 22, 26, 38], ⟨37, true, (39009/200000)⟩⟩, ⟨.polynomial 49, [13, 71, 85, 38, 10, 27, 39], ⟨237, true, (134301/1000000)⟩⟩, ⟨.polynomial 50, [15, 5, 78], ⟨48, true, (48683/125000)⟩⟩, ⟨.polynomial 51, [108, 7, 9], ⟨59, true, (22897/62500)⟩⟩, ⟨.polynomial 52, [2, 100, 91], ⟨234, true, (320301/1000000)⟩⟩, ⟨.polynomial 53, [3, 14, 89], ⟨235, true, (101259/250000)⟩⟩, ⟨.polynomial 54, [30, 97, 29], ⟨239, true, (423119/1000000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (423119/1000000)⟩, ⟨235, true, (101259/250000)⟩, ⟨234, true, (320301/1000000)⟩, ⟨59, true, (22897/62500)⟩, ⟨48, true, (48683/125000)⟩, ⟨237, true, (134301/1000000)⟩, ⟨37, true, (39009/200000)⟩, ⟨679, true, (51191/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [105, 103, 43], ⟨127, true, (320767/1000000)⟩⟩, ⟨.polynomial 56, [105, 99, 16], ⟨249, true, (14059/25000)⟩⟩, ⟨.polynomial 57, [19, 100, 15], ⟨259, true, (8709/20000)⟩⟩, ⟨.polynomial 58, [35, 101, 10], ⟨279, true, (151041/500000)⟩⟩, ⟨.polynomial 59, [95, 28, 30], ⟨359, true, (236461/500000)⟩⟩, ⟨.polynomial 60, [44, 88, 13], ⟨148, true, (213439/500000)⟩⟩, ⟨.polynomial 61, [89, 43, 83], ⟨489, true, (34787/100000)⟩⟩, ⟨.polynomial 62, [19, 34, 85], ⟨568, true, (343249/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (343249/1000000)⟩, ⟨489, true, (34787/100000)⟩, ⟨148, true, (213439/500000)⟩, ⟨359, true, (236461/500000)⟩, ⟨279, true, (151041/500000)⟩, ⟨259, true, (8709/20000)⟩, ⟨249, true, (14059/25000)⟩, ⟨127, true, (320767/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [35, 34, 85], ⟨589, true, (103203/250000)⟩⟩, ⟨.polynomial 64, [123, 62], ⟨57, true, (236273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 101, 0, 16, 14, 103, 95], ⟨478, true, (15557/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [85, 101, 121, 127, 14, 6, 92], ⟨569, true, (23711/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 102, 122, 128, 22, 101, 20], ⟨678, true, (111097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [87, 103, 123, 129, 121, 46, 47], ⟨689, true, (168731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [86, 3, 24, 34, 139, 16, 121], ⟨237, true, (158421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [86, 97, 125, 127, 139, 121, 120], ⟨246, true, (32981/125000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (32981/125000)⟩, ⟨237, true, (158421/1000000)⟩, ⟨689, true, (168731/1000000)⟩, ⟨678, true, (111097/1000000)⟩, ⟨569, true, (23711/125000)⟩, ⟨478, true, (15557/125000)⟩, ⟨57, true, (236273/1000000)⟩, ⟨589, true, (103203/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨246, true, (32981/125000)⟩, ⟨237, true, (158421/1000000)⟩, ⟨689, true, (168731/1000000)⟩, ⟨678, true, (111097/1000000)⟩, ⟨569, true, (23711/125000)⟩, ⟨478, true, (15557/125000)⟩, ⟨589, true, (103203/250000)⟩, ⟨568, true, (343249/1000000)⟩, ⟨489, true, (34787/100000)⟩, ⟨148, true, (213439/500000)⟩, ⟨359, true, (236461/500000)⟩, ⟨279, true, (151041/500000)⟩, ⟨259, true, (8709/20000)⟩, ⟨249, true, (14059/25000)⟩, ⟨127, true, (320767/1000000)⟩, ⟨239, true, (423119/1000000)⟩, ⟨235, true, (101259/250000)⟩, ⟨234, true, (320301/1000000)⟩, ⟨178, true, (116459/1000000)⟩, ⟨278, true, (31891/200000)⟩, ⟨78, true, (177127/1000000)⟩, ⟨69, true, (4739/50000)⟩, ⟨469, true, (45339/200000)⟩, ⟨257, true, (35547/200000)⟩, ⟨256, true, (81939/500000)⟩, ⟨146, true, (7813/40000)⟩, ⟨46, true, (140807/1000000)⟩, ⟨379, true, (33371/200000)⟩, ⟨137, true, (194381/1000000)⟩, ⟨578, true, (21349/200000)⟩, ⟨369, true, (155579/1000000)⟩, ⟨139, true, (84039/500000)⟩, ⟨149, true, (106347/1000000)⟩, ⟨138, true, (77469/500000)⟩, ⟨358, true, (21331/200000)⟩, ⟨126, true, (102471/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (42877499599/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (70619761191/200000000000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (224968935939/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (3005209037/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 25, 26, 27, 31, 32, 33, 37, 39, 40, 41, 43, 46, 51, 52, 56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [60, 69, 94, 95, 103, 23, 14], ⟨267, true, (34941/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [59, 5, 22, 96, 109, 17, 16], ⟨236, true, (23041/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [59, 82, 90, 3, 108, 102, 99], ⟨57, true, (152289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [60, 83, 91, 4, 107, 102, 29], ⟨67, true, (60213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [61, 84, 92, 5, 91, 82, 78], ⟨157, true, (84563/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [62, 85, 93, 6, 91, 36, 37], ⟨179, true, (23399/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 82, 41, 4, 18, 16, 74], ⟨569, true, (100121/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 83, 42, 5, 18, 34, 1], ⟨679, true, (150817/1000000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (150817/1000000)⟩, ⟨569, true, (100121/500000)⟩, ⟨179, true, (23399/200000)⟩, ⟨157, true, (84563/250000)⟩, ⟨67, true, (60213/500000)⟩, ⟨57, true, (152289/500000)⟩, ⟨236, true, (23041/125000)⟩, ⟨267, true, (34941/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [62, 38, 92, 6, 64, 51], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 34, 44, 9, 100, 88, 42], ⟨368, true, (112013/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [62, 15, 29, 98, 99, 19], ⟨147, true, (115607/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [63, 16, 30, 99, 24, 19], ⟨479, true, (18973/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [64, 17, 31, 100, 36, 85, 19], ⟨567, true, (205267/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 18, 32, 101, 25, 83, 19], ⟨579, true, (227153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 36, 98, 14, 119, 110, 107], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 37, 99, 15, 104, 101], ⟨126, true, (105089/1000000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (105089/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (227153/1000000)⟩, ⟨567, true, (205267/1000000)⟩, ⟨479, true, (18973/100000)⟩, ⟨147, true, (115607/500000)⟩, ⟨368, true, (112013/1000000)⟩, ⟨356, false, (659989/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [66, 85, 0, 40, 104, 88, 5], ⟨467, true, (120783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 12, 45, 94, 96, 88, 26], ⟨478, true, (5137/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [61, 4, 45, 95, 126, 124, 119], ⟨27, true, (29063/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [59, 85, 7, 1, 36, 110, 34], ⟨237, true, (25117/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [60, 86, 8, 2, 102, 53, 51], ⟨137, true, (230909/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [61, 87, 9, 3, 102, 11, 51], ⟨367, true, (19951/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [62, 88, 10, 4, 64, 54], ⟨147, false, (376891/1000000)⟩⟩, ⟨.polynomial 65, [49, 8, 48], ⟨14, true, (468787/1000000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (468787/1000000)⟩, ⟨147, false, (376891/1000000)⟩, ⟨367, true, (19951/125000)⟩, ⟨137, true, (230909/1000000)⟩, ⟨237, true, (25117/125000)⟩, ⟨27, true, (29063/250000)⟩, ⟨478, true, (5137/40000)⟩, ⟨467, true, (120783/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [21, 44, 53], ⟨58, true, (11769/20000)⟩⟩, ⟨.polynomial 67, [120, 46, 18], ⟨59, true, (194011/500000)⟩⟩, ⟨.polynomial 68, [6, 114, 106], ⟨234, true, (48367/125000)⟩⟩, ⟨.polynomial 0, [25, 11, 103], ⟨123, true, (382417/1000000)⟩⟩, ⟨.polynomial 1, [26, 112, 58], ⟨239, true, (432907/1000000)⟩⟩, ⟨.polynomial 2, [117, 48, 11], ⟨248, true, (4761/12500)⟩⟩, ⟨.polynomial 2, [82, 118, 12], ⟨278, false, (317977/1000000)⟩⟩, ⟨.polynomial 69, [31, 115, 53], ⟨249, true, (583543/1000000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (583543/1000000)⟩, ⟨278, false, (317977/1000000)⟩, ⟨248, true, (4761/12500)⟩, ⟨239, true, (432907/1000000)⟩, ⟨123, true, (382417/1000000)⟩, ⟨234, true, (48367/125000)⟩, ⟨59, true, (194011/500000)⟩, ⟨58, true, (11769/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨249, true, (583543/1000000)⟩, ⟨278, false, (317977/1000000)⟩, ⟨248, true, (4761/12500)⟩, ⟨239, true, (432907/1000000)⟩, ⟨123, true, (382417/1000000)⟩, ⟨234, true, (48367/125000)⟩, ⟨59, true, (194011/500000)⟩, ⟨58, true, (11769/20000)⟩, ⟨14, true, (468787/1000000)⟩, ⟨147, false, (376891/1000000)⟩, ⟨367, true, (19951/125000)⟩, ⟨137, true, (230909/1000000)⟩, ⟨237, true, (25117/125000)⟩, ⟨27, true, (29063/250000)⟩, ⟨478, true, (5137/40000)⟩, ⟨467, true, (120783/1000000)⟩, ⟨126, true, (105089/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (227153/1000000)⟩, ⟨567, true, (205267/1000000)⟩, ⟨479, true, (18973/100000)⟩, ⟨147, true, (115607/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨679, true, (150817/1000000)⟩, ⟨569, true, (100121/500000)⟩, ⟨179, true, (23399/200000)⟩, ⟨157, true, (84563/250000)⟩, ⟨67, true, (60213/500000)⟩, ⟨57, true, (152289/500000)⟩, ⟨267, true, (34941/250000)⟩, ⟨246, true, (32981/125000)⟩, ⟨689, true, (168731/1000000)⟩, ⟨678, true, (111097/1000000)⟩, ⟨178, true, (116459/1000000)⟩, ⟨256, true, (81939/500000)⟩, ⟨146, true, (7813/40000)⟩, ⟨379, true, (33371/200000)⟩, ⟨578, true, (21349/200000)⟩, ⟨369, true, (155579/1000000)⟩, ⟨139, true, (84039/500000)⟩, ⟨358, true, (21331/200000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (42877499599/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (224968935939/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 50, 56, 57, 59, 61, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 129, 130, 132, 133, 134, 136, 137, 138, 139, 140] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [34, 84, 24], ⟨259, true, (2857/6250)⟩⟩, ⟨.polynomial 71, [30, 85, 24], ⟨279, true, (383581/1000000)⟩⟩, ⟨.polynomial 3, [87, 86, 33], ⟨289, true, (230447/500000)⟩⟩, ⟨.polynomial 72, [84, 13, 18], ⟨346, true, (373391/1000000)⟩⟩, ⟨.polynomial 73, [83, 15, 30], ⟨135, true, (662161/1000000)⟩⟩, ⟨.polynomial 74, [84, 15, 24], ⟨356, true, (3663/8000)⟩⟩, ⟨.polynomial 4, [85, 42, 24], ⟨359, true, (15219/31250)⟩⟩, ⟨.polynomial 5, [28, 21, 40], ⟨148, true, (238049/500000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (238049/500000)⟩, ⟨359, true, (15219/31250)⟩, ⟨356, true, (3663/8000)⟩, ⟨135, true, (662161/1000000)⟩, ⟨346, true, (373391/1000000)⟩, ⟨289, true, (230447/500000)⟩, ⟨279, true, (383581/1000000)⟩, ⟨259, true, (2857/6250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [23, 22, 40], ⟨468, true, (72061/200000)⟩⟩, ⟨.polynomial 76, [23, 29, 80], ⟨489, true, (82231/200000)⟩⟩, ⟨.polynomial 6, [36, 47, 43], ⟨158, true, (35091/62500)⟩⟩, ⟨.polynomial 77, [30, 48, 43], ⟨568, true, (423109/1000000)⟩⟩, ⟨.polynomial 78, [116, 52, 109, 103, 73], ⟨38, true, (94319/1000000)⟩⟩, ⟨.polynomial 9, [110, 93, 0, 96, 83], ⟨358, true, (21379/200000)⟩⟩, ⟨.polynomial 10, [18, 94, 105, 96, 76], ⟨138, true, (167157/1000000)⟩⟩, ⟨.polynomial 79, [104, 29, 103, 7, 72], ⟨147, true, (244727/1000000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (244727/1000000)⟩, ⟨138, true, (167157/1000000)⟩, ⟨358, true, (21379/200000)⟩, ⟨38, true, (94319/1000000)⟩, ⟨568, true, (423109/1000000)⟩, ⟨158, true, (35091/62500)⟩, ⟨489, true, (82231/200000)⟩, ⟨468, true, (72061/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [46, 30, 104, 7, 73], ⟨467, true, (6247/50000)⟩⟩, ⟨.polynomial 81, [105, 7, 17, 31, 74], ⟨479, true, (104911/500000)⟩⟩, ⟨.polynomial 82, [100, 91, 57, 94, 67], ⟨149, true, (13319/125000)⟩⟩, ⟨.polynomial 83, [97, 11, 4, 54, 70], ⟨168, true, (48929/500000)⟩⟩, ⟨.polynomial 84, [15, 92, 98, 93, 64], ⟨139, true, (84153/500000)⟩⟩, ⟨.polynomial 18, [10, 93, 94, 1, 65], ⟨189, true, (2296/15625)⟩⟩, ⟨.polynomial 85, [34, 93, 20, 99, 23], ⟨379, true, (42739/250000)⟩⟩, ⟨.polynomial 19, [114, 94, 20, 100, 24], ⟨389, true, (161999/1000000)⟩⟩]
def state15 : List Endpoint := [⟨389, true, (161999/1000000)⟩, ⟨379, true, (42739/250000)⟩, ⟨189, true, (2296/15625)⟩, ⟨139, true, (84153/500000)⟩, ⟨168, true, (48929/500000)⟩, ⟨149, true, (13319/125000)⟩, ⟨479, true, (104911/500000)⟩, ⟨467, true, (6247/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [62, 126, 108, 121, 27, 118, 87], ⟨236, true, (49557/250000)⟩⟩, ⟨.polynomial 25, [103, 31, 97, 122, 4, 119, 90], ⟨369, true, (170973/1000000)⟩⟩, ⟨.polynomial 86, [116, 43, 102, 126, 115, 120, 81], ⟨46, true, (143491/1000000)⟩⟩, ⟨.polynomial 28, [106, 29, 104, 117, 13, 115, 89], ⟨578, true, (61907/500000)⟩⟩, ⟨.polynomial 29, [107, 28, 5, 118, 21, 116, 90], ⟨579, true, (64167/250000)⟩⟩, ⟨.polynomial 31, [106, 29, 100, 34, 5, 117, 86], ⟨379, true, (97627/500000)⟩⟩, ⟨.polynomial 87, [113, 43, 125, 42, 127, 118, 100], ⟨257, true, (205179/1000000)⟩⟩, ⟨.polynomial 88, [128, 115, 25, 129, 125, 34, 85], ⟨36, true, (200481/1000000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (200481/1000000)⟩, ⟨257, true, (205179/1000000)⟩, ⟨379, true, (97627/500000)⟩, ⟨579, true, (64167/250000)⟩, ⟨578, true, (61907/500000)⟩, ⟨46, true, (143491/1000000)⟩, ⟨369, true, (170973/1000000)⟩, ⟨236, true, (49557/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [126, 29, 20, 130, 39, 116, 86], ⟨68, true, (47617/250000)⟩⟩, ⟨.polynomial 34, [115, 117, 111, 33, 29, 119, 92], ⟨146, true, (202069/1000000)⟩⟩, ⟨.polynomial 90, [29, 118, 112, 33, 28, 120, 93], ⟨156, true, (204107/1000000)⟩⟩, ⟨.polynomial 35, [138, 114, 123, 132, 48, 118, 96], ⟨47, true, (30689/250000)⟩⟩, ⟨.polynomial 37, [107, 31, 14, 115, 61, 22, 84], ⟨178, true, (116539/1000000)⟩⟩, ⟨.polynomial 38, [139, 115, 131, 41, 137, 32, 105], ⟨256, true, (173881/1000000)⟩⟩, ⟨.polynomial 40, [68, 17, 122, 120, 38, 116, 98], ⟨469, true, (47309/200000)⟩⟩, ⟨.polynomial 41, [1, 18, 123, 34, 38, 117, 99], ⟨569, true, (202061/1000000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (202061/1000000)⟩, ⟨469, true, (47309/200000)⟩, ⟨256, true, (173881/1000000)⟩, ⟨178, true, (116539/1000000)⟩, ⟨47, true, (30689/250000)⟩, ⟨156, true, (204107/1000000)⟩, ⟨146, true, (202069/1000000)⟩, ⟨68, true, (47617/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨569, true, (202061/1000000)⟩, ⟨469, true, (47309/200000)⟩, ⟨256, true, (173881/1000000)⟩, ⟨178, true, (116539/1000000)⟩, ⟨47, true, (30689/250000)⟩, ⟨156, true, (204107/1000000)⟩, ⟨146, true, (202069/1000000)⟩, ⟨68, true, (47617/250000)⟩, ⟨36, true, (200481/1000000)⟩, ⟨257, true, (205179/1000000)⟩, ⟨379, true, (97627/500000)⟩, ⟨579, true, (64167/250000)⟩, ⟨578, true, (61907/500000)⟩, ⟨46, true, (143491/1000000)⟩, ⟨369, true, (170973/1000000)⟩, ⟨236, true, (49557/250000)⟩, ⟨389, true, (161999/1000000)⟩, ⟨189, true, (2296/15625)⟩, ⟨139, true, (84153/500000)⟩, ⟨149, true, (13319/125000)⟩, ⟨479, true, (104911/500000)⟩, ⟨467, true, (6247/50000)⟩, ⟨147, true, (244727/1000000)⟩, ⟨138, true, (167157/1000000)⟩, ⟨489, true, (82231/200000)⟩, ⟨468, true, (72061/200000)⟩, ⟨148, true, (238049/500000)⟩, ⟨356, true, (3663/8000)⟩, ⟨135, true, (662161/1000000)⟩, ⟨248, true, (4761/12500)⟩, ⟨123, true, (382417/1000000)⟩, ⟨234, true, (48367/125000)⟩, ⟨59, true, (194011/500000)⟩, ⟨14, true, (468787/1000000)⟩, ⟨147, false, (376891/1000000)⟩, ⟨367, true, (19951/125000)⟩, ⟨137, true, (230909/1000000)⟩, ⟨237, true, (25117/125000)⟩, ⟨27, true, (29063/250000)⟩, ⟨478, true, (5137/40000)⟩, ⟨126, true, (105089/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨679, true, (150817/1000000)⟩, ⟨157, true, (84563/250000)⟩, ⟨67, true, (60213/500000)⟩, ⟨57, true, (152289/500000)⟩, ⟨246, true, (32981/125000)⟩, ⟨678, true, (111097/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (224968935939/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 30, 31, 32, 34, 35, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 62, 63, 66, 67, 68, 70, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 91, [25, 18, 24, 85, 1, 23, 59], ⟨689, true, (88041/500000)⟩⟩, ⟨.polynomial 92, [84, 85, 27, 87, 82, 37, 52], ⟨347, true, (53449/500000)⟩⟩, ⟨.polynomial 93, [89, 42, 31, 87, 98, 8, 72], ⟨168, true, (28751/250000)⟩⟩, ⟨.polynomial 43, [111, 82, 36, 92, 109, 4, 69], ⟨69, true, (96067/1000000)⟩⟩, ⟨.polynomial 44, [106, 82, 36, 88, 105, 16, 60], ⟨78, true, (20043/100000)⟩⟩, ⟨.polynomial 45, [36, 8, 99, 89, 35, 44, 64], ⟨278, true, (100327/500000)⟩⟩, ⟨.polynomial 46, [34, 84, 86, 90, 24, 18, 62], ⟨178, true, (60471/500000)⟩⟩, ⟨.polynomial 48, [109, 85, 93, 104, 53, 23, 56], ⟨37, true, (225553/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (225553/1000000)⟩, ⟨178, true, (60471/500000)⟩, ⟨278, true, (100327/500000)⟩, ⟨78, true, (20043/100000)⟩, ⟨69, true, (96067/1000000)⟩, ⟨168, true, (28751/250000)⟩, ⟨347, true, (53449/500000)⟩, ⟨689, true, (88041/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 94, [16, 4, 22], ⟨39, true, (467521/1000000)⟩⟩, ⟨.polynomial 95, [22, 5, 10], ⟨49, true, (476103/1000000)⟩⟩, ⟨.polynomial 50, [14, 5, 49], ⟨48, true, (451611/1000000)⟩⟩, ⟨.polynomial 96, [110, 52, 16], ⟨15, true, (214881/500000)⟩⟩, ⟨.polynomial 51, [111, 8, 12], ⟨59, true, (48891/125000)⟩⟩, ⟨.polynomial 97, [58, 9, 56], ⟨79, true, (36731/100000)⟩⟩, ⟨.polynomial 52, [51, 107, 12], ⟨234, true, (200417/500000)⟩⟩, ⟨.polynomial 53, [52, 24, 101], ⟨235, true, (99823/200000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (99823/200000)⟩, ⟨234, true, (200417/500000)⟩, ⟨79, true, (36731/100000)⟩, ⟨59, true, (48891/125000)⟩, ⟨15, true, (214881/500000)⟩, ⟨48, true, (451611/1000000)⟩, ⟨49, true, (476103/1000000)⟩, ⟨39, true, (467521/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [31, 105, 30], ⟨239, true, (462201/1000000)⟩⟩, ⟨.polynomial 55, [111, 110, 51], ⟨127, true, (199613/500000)⟩⟩, ⟨.polynomial 98, [112, 47, 73], ⟨128, true, (52831/125000)⟩⟩, ⟨.polynomial 56, [66, 108, 20], ⟨249, true, (593393/1000000)⟩⟩, ⟨.polynomial 99, [113, 14, 59], ⟨248, true, (422079/1000000)⟩⟩, ⟨.polynomial 100, [30, 15, 33], ⟨258, true, (529647/1000000)⟩⟩, ⟨.polynomial 101, [112, 111, 21], ⟨289, true, (93649/200000)⟩⟩, ⟨.polynomial 102, [21, 33, 43], ⟨349, true, (255987/500000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (255987/500000)⟩, ⟨289, true, (93649/200000)⟩, ⟨258, true, (529647/1000000)⟩, ⟨248, true, (422079/1000000)⟩, ⟨249, true, (593393/1000000)⟩, ⟨128, true, (52831/125000)⟩, ⟨127, true, (199613/500000)⟩, ⟨239, true, (462201/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [110, 34, 35], ⟨359, true, (272461/500000)⟩⟩, ⟨.polynomial 60, [47, 64, 18], ⟨148, true, (247047/500000)⟩⟩, ⟨.polynomial 103, [47, 65, 74], ⟨468, true, (182231/500000)⟩⟩, ⟨.polynomial 61, [66, 47, 105], ⟨489, true, (431247/1000000)⟩⟩, ⟨.polynomial 104, [72, 40, 21], ⟨158, true, (18219/31250)⟩⟩, ⟨.polynomial 105, [14], ⟨123, true, (200417/500000)⟩⟩, ⟨.polynomial 106, [18], ⟨13, true, (214881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [108, 117, 77, 23, 129, 49, 111], ⟨179, true, (1862/15625)⟩⟩]
def state21 : List Endpoint := [⟨179, true, (1862/15625)⟩, ⟨13, true, (214881/500000)⟩, ⟨123, true, (200417/500000)⟩, ⟨158, true, (18219/31250)⟩, ⟨489, true, (431247/1000000)⟩, ⟨468, true, (182231/500000)⟩, ⟨148, true, (247047/500000)⟩, ⟨359, true, (272461/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨179, true, (1862/15625)⟩, ⟨13, true, (214881/500000)⟩, ⟨123, true, (200417/500000)⟩, ⟨158, true, (18219/31250)⟩, ⟨489, true, (431247/1000000)⟩, ⟨468, true, (182231/500000)⟩, ⟨148, true, (247047/500000)⟩, ⟨359, true, (272461/500000)⟩, ⟨349, true, (255987/500000)⟩, ⟨289, true, (93649/200000)⟩, ⟨258, true, (529647/1000000)⟩, ⟨248, true, (422079/1000000)⟩, ⟨249, true, (593393/1000000)⟩, ⟨128, true, (52831/125000)⟩, ⟨127, true, (199613/500000)⟩, ⟨239, true, (462201/1000000)⟩, ⟨235, true, (99823/200000)⟩, ⟨234, true, (200417/500000)⟩, ⟨79, true, (36731/100000)⟩, ⟨59, true, (48891/125000)⟩, ⟨48, true, (451611/1000000)⟩, ⟨49, true, (476103/1000000)⟩, ⟨39, true, (467521/1000000)⟩, ⟨178, true, (60471/500000)⟩, ⟨278, true, (100327/500000)⟩, ⟨78, true, (20043/100000)⟩, ⟨69, true, (96067/1000000)⟩, ⟨168, true, (28751/250000)⟩, ⟨347, true, (53449/500000)⟩, ⟨256, true, (173881/1000000)⟩, ⟨156, true, (204107/1000000)⟩, ⟨146, true, (202069/1000000)⟩, ⟨68, true, (47617/250000)⟩, ⟨36, true, (200481/1000000)⟩, ⟨257, true, (205179/1000000)⟩, ⟨379, true, (97627/500000)⟩, ⟨579, true, (64167/250000)⟩, ⟨578, true, (61907/500000)⟩, ⟨369, true, (170973/1000000)⟩, ⟨389, true, (161999/1000000)⟩, ⟨189, true, (2296/15625)⟩, ⟨139, true, (84153/500000)⟩, ⟨149, true, (13319/125000)⟩, ⟨138, true, (167157/1000000)⟩, ⟨356, true, (3663/8000)⟩, ⟨367, true, (19951/125000)⟩, ⟨137, true, (230909/1000000)⟩, ⟨237, true, (25117/125000)⟩, ⟨27, true, (29063/250000)⟩, ⟨126, true, (105089/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 34, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 55, 59, 67, 68, 69, 70, 72, 73, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [79, 88, 50, 33, 21, 8, 42], ⟨469, true, (240113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [80, 89, 51, 34, 20, 8, 84], ⟨569, true, (225843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 90, 52, 35, 20, 37, 2], ⟨679, true, (84713/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [79, 33, 53, 103, 112, 19, 5], ⟨236, true, (54501/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [80, 34, 54, 104, 112, 101, 100], ⟨246, true, (267221/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [81, 35, 55, 105, 53, 39, 19], ⟨267, true, (87/500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [82, 36, 56, 106, 110, 16, 19], ⟨268, true, (46393/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [80, 35, 102, 54, 114, 109, 108], ⟨57, true, (314513/1000000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (314513/1000000)⟩, ⟨268, true, (46393/200000)⟩, ⟨267, true, (87/500)⟩, ⟨246, true, (267221/1000000)⟩, ⟨236, true, (54501/250000)⟩, ⟨679, true, (84713/500000)⟩, ⟨569, true, (225843/1000000)⟩, ⟨469, true, (240113/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [81, 36, 103, 55, 37, 52, 93], ⟨567, true, (5763/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [81, 98, 43, 56, 20, 99, 93], ⟨478, true, (133643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 98, 59, 6, 19, 49, 50], ⟨689, true, (24327/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 49, 103, 7, 117, 12, 110], ⟨16, true, (2103/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [82, 50, 104, 8, 36, 99, 93], ⟨678, true, (117443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 44, 62, 8, 111, 103, 56], ⟨368, true, (23211/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [82, 4, 38, 109, 122, 34], ⟨47, true, (24617/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [83, 5, 39, 110, 111, 21], ⟨147, true, (127219/500000)⟩⟩]
def state23 : List Endpoint := [⟨147, true, (127219/500000)⟩, ⟨47, true, (24617/200000)⟩, ⟨368, true, (23211/200000)⟩, ⟨678, true, (117443/1000000)⟩, ⟨16, true, (2103/15625)⟩, ⟨689, true, (24327/125000)⟩, ⟨478, true, (133643/1000000)⟩, ⟨567, true, (5763/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [84, 6, 40, 111, 11, 21], ⟨467, true, (25809/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [85, 7, 41, 112, 29, 21], ⟨479, true, (55343/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [86, 8, 42, 113, 112, 104, 21], ⟨157, true, (4401/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [86, 18, 111, 14, 115, 112], ⟨126, true, (52753/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [80, 1, 66, 109, 110, 104, 26], ⟨478, true, (135557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [72, 12, 66, 110, 62, 104, 103], ⟨179, true, (59651/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [81, 58, 57, 111, 131, 129, 125], ⟨27, true, (7493/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [79, 104, 5, 2, 40, 121, 38], ⟨237, true, (11333/50000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (11333/50000)⟩, ⟨27, true, (7493/62500)⟩, ⟨179, true, (59651/500000)⟩, ⟨478, true, (135557/1000000)⟩, ⟨126, true, (52753/500000)⟩, ⟨157, true, (4401/12500)⟩, ⟨479, true, (55343/250000)⟩, ⟨467, true, (25809/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨237, true, (11333/50000)⟩, ⟨27, true, (7493/62500)⟩, ⟨179, true, (59651/500000)⟩, ⟨478, true, (135557/1000000)⟩, ⟨126, true, (52753/500000)⟩, ⟨157, true, (4401/12500)⟩, ⟨479, true, (55343/250000)⟩, ⟨467, true, (25809/200000)⟩, ⟨147, true, (127219/500000)⟩, ⟨47, true, (24617/200000)⟩, ⟨368, true, (23211/200000)⟩, ⟨678, true, (117443/1000000)⟩, ⟨16, true, (2103/15625)⟩, ⟨689, true, (24327/125000)⟩, ⟨567, true, (5763/25000)⟩, ⟨57, true, (314513/1000000)⟩, ⟨268, true, (46393/200000)⟩, ⟨267, true, (87/500)⟩, ⟨246, true, (267221/1000000)⟩, ⟨236, true, (54501/250000)⟩, ⟨679, true, (84713/500000)⟩, ⟨569, true, (225843/1000000)⟩, ⟨469, true, (240113/1000000)⟩, ⟨13, true, (214881/500000)⟩, ⟨359, true, (272461/500000)⟩, ⟨39, true, (467521/1000000)⟩, ⟨178, true, (60471/500000)⟩, ⟨278, true, (100327/500000)⟩, ⟨78, true, (20043/100000)⟩, ⟨69, true, (96067/1000000)⟩, ⟨168, true, (28751/250000)⟩, ⟨347, true, (53449/500000)⟩, ⟨256, true, (173881/1000000)⟩, ⟨68, true, (47617/250000)⟩, ⟨257, true, (205179/1000000)⟩, ⟨579, true, (64167/250000)⟩, ⟨578, true, (61907/500000)⟩, ⟨369, true, (170973/1000000)⟩, ⟨139, true, (84153/500000)⟩, ⟨149, true, (13319/125000)⟩, ⟨138, true, (167157/1000000)⟩, ⟨356, true, (3663/8000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 31, 46, 47, 48, 49, 50, 51, 52, 53, 56, 58, 60, 61, 62, 65, 66, 67, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [46, 71, 6, 3, 81, 40, 38], ⟨137, true, (47719/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [47, 72, 7, 4, 49, 40], ⟨147, false, (73557/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 73, 37, 38, 43, 12, 39], ⟨367, true, (21651/125000)⟩⟩, ⟨.polynomial 107, [12, 31, 6], ⟨48, true, (7173/15625)⟩⟩, ⟨.polynomial 66, [19, 32, 40], ⟨58, true, (638757/1000000)⟩⟩, ⟨.polynomial 67, [95, 34, 26], ⟨59, true, (41491/100000)⟩⟩, ⟨.polynomial 108, [39, 35, 19], ⟨89, true, (481151/1000000)⟩⟩, ⟨.polynomial 68, [7, 92, 38], ⟨234, true, (213279/500000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (213279/500000)⟩, ⟨89, true, (481151/1000000)⟩, ⟨59, true, (41491/100000)⟩, ⟨58, true, (638757/1000000)⟩, ⟨48, true, (7173/15625)⟩, ⟨367, true, (21651/125000)⟩, ⟨147, false, (73557/200000)⟩, ⟨137, true, (47719/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 109, [8, 42, 87], ⟨235, true, (524839/1000000)⟩⟩, ⟨.polynomial 0, [28, 13, 87], ⟨123, true, (41651/100000)⟩⟩, ⟨.polynomial 2, [95, 37, 13], ⟨248, true, (429211/1000000)⟩⟩, ⟨.polynomial 2, [69, 96, 14], ⟨278, false, (62169/200000)⟩⟩, ⟨.polynomial 69, [30, 94, 34], ⟨249, true, (300167/500000)⟩⟩, ⟨.polynomial 70, [45, 95, 34], ⟨259, true, (123181/250000)⟩⟩, ⟨.polynomial 71, [31, 96, 34], ⟨279, true, (218213/500000)⟩⟩, ⟨.polynomial 3, [31, 97, 28], ⟨289, true, (519581/1000000)⟩⟩]
def state26 : List Endpoint := [⟨289, true, (519581/1000000)⟩, ⟨279, true, (218213/500000)⟩, ⟨259, true, (123181/250000)⟩, ⟨249, true, (300167/500000)⟩, ⟨278, false, (62169/200000)⟩, ⟨248, true, (429211/1000000)⟩, ⟨123, true, (41651/100000)⟩, ⟨235, true, (524839/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [47, 13, 23], ⟨346, true, (409151/1000000)⟩⟩, ⟨.polynomial 73, [96, 16, 22], ⟨135, true, (27347/40000)⟩⟩, ⟨.polynomial 74, [97, 15, 32], ⟨356, true, (62091/125000)⟩⟩, ⟨.polynomial 5, [27, 22, 45], ⟨148, true, (510937/1000000)⟩⟩, ⟨.polynomial 75, [27, 23, 31], ⟨468, true, (76409/200000)⟩⟩, ⟨.polynomial 76, [24, 27, 92], ⟨489, true, (449929/1000000)⟩⟩, ⟨.polynomial 6, [27, 58, 48], ⟨158, true, (149209/250000)⟩⟩, ⟨.polynomial 77, [37, 59, 34], ⟨568, true, (471777/1000000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (471777/1000000)⟩, ⟨158, true, (149209/250000)⟩, ⟨489, true, (449929/1000000)⟩, ⟨468, true, (76409/200000)⟩, ⟨148, true, (510937/1000000)⟩, ⟨356, true, (62091/125000)⟩, ⟨135, true, (27347/40000)⟩, ⟨346, true, (409151/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 110, [122, 13, 121, 112, 87], ⟨28, true, (102249/1000000)⟩⟩, ⟨.polynomial 10, [15, 105, 113, 106, 88], ⟨138, true, (21607/125000)⟩⟩, ⟨.polynomial 111, [123, 29, 22, 111, 84], ⟨47, true, (125019/1000000)⟩⟩, ⟨.polynomial 79, [113, 30, 112, 7, 85], ⟨147, true, (129883/500000)⟩⟩, ⟨.polynomial 80, [46, 31, 113, 7, 86], ⟨467, true, (4157/31250)⟩⟩, ⟨.polynomial 81, [114, 7, 16, 32, 87], ⟨479, true, (228443/1000000)⟩⟩, ⟨.polynomial 84, [12, 102, 108, 103, 75], ⟨139, true, (173101/1000000)⟩⟩, ⟨.polynomial 18, [8, 103, 104, 61, 76], ⟨189, true, (158651/1000000)⟩⟩]
def state28 : List Endpoint := [⟨189, true, (158651/1000000)⟩, ⟨139, true, (173101/1000000)⟩, ⟨479, true, (228443/1000000)⟩, ⟨467, true, (4157/31250)⟩, ⟨147, true, (129883/500000)⟩, ⟨47, true, (125019/1000000)⟩, ⟨138, true, (21607/125000)⟩, ⟨28, true, (102249/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 85, [32, 103, 17, 109, 20], ⟨379, true, (39677/200000)⟩⟩, ⟨.polynomial 112, [8, 113, 29, 121, 91], ⟨38, true, (96779/1000000)⟩⟩, ⟨.polynomial 19, [122, 105, 18, 111, 22], ⟨389, true, (91637/500000)⟩⟩, ⟨.polynomial 113, [115, 11, 45, 109, 82], ⟨358, true, (113379/1000000)⟩⟩, ⟨.polynomial 25, [114, 30, 108, 128, 5, 126, 102], ⟨369, true, (87719/500000)⟩⟩, ⟨.polynomial 114, [28, 49, 19, 131, 27, 127, 93], ⟨36, true, (212151/1000000)⟩⟩, ⟨.polynomial 28, [117, 27, 115, 125, 2, 123, 101], ⟨578, true, (132977/1000000)⟩⟩, ⟨.polynomial 29, [118, 26, 6, 126, 63, 124, 102], ⟨579, true, (140813/500000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (140813/500000)⟩, ⟨578, true, (132977/1000000)⟩, ⟨36, true, (212151/1000000)⟩, ⟨369, true, (87719/500000)⟩, ⟨358, true, (113379/1000000)⟩, ⟨389, true, (91637/500000)⟩, ⟨38, true, (96779/1000000)⟩, ⟨379, true, (39677/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨579, true, (140813/500000)⟩, ⟨578, true, (132977/1000000)⟩, ⟨36, true, (212151/1000000)⟩, ⟨369, true, (87719/500000)⟩, ⟨358, true, (113379/1000000)⟩, ⟨389, true, (91637/500000)⟩, ⟨38, true, (96779/1000000)⟩, ⟨189, true, (158651/1000000)⟩, ⟨139, true, (173101/1000000)⟩, ⟨479, true, (228443/1000000)⟩, ⟨467, true, (4157/31250)⟩, ⟨147, true, (129883/500000)⟩, ⟨47, true, (125019/1000000)⟩, ⟨138, true, (21607/125000)⟩, ⟨28, true, (102249/1000000)⟩, ⟨568, true, (471777/1000000)⟩, ⟨148, true, (510937/1000000)⟩, ⟨356, true, (62091/125000)⟩, ⟨135, true, (27347/40000)⟩, ⟨346, true, (409151/1000000)⟩, ⟨289, true, (519581/1000000)⟩, ⟨279, true, (218213/500000)⟩, ⟨259, true, (123181/250000)⟩, ⟨249, true, (300167/500000)⟩, ⟨248, true, (429211/1000000)⟩, ⟨123, true, (41651/100000)⟩, ⟨234, true, (213279/500000)⟩, ⟨89, true, (481151/1000000)⟩, ⟨59, true, (41491/100000)⟩, ⟨58, true, (638757/1000000)⟩, ⟨147, false, (73557/200000)⟩, ⟨237, true, (11333/50000)⟩, ⟨27, true, (7493/62500)⟩, ⟨179, true, (59651/500000)⟩, ⟨478, true, (135557/1000000)⟩, ⟨126, true, (52753/500000)⟩, ⟨157, true, (4401/12500)⟩, ⟨16, true, (2103/15625)⟩, ⟨57, true, (314513/1000000)⟩, ⟨246, true, (267221/1000000)⟩, ⟨236, true, (54501/250000)⟩, ⟨569, true, (225843/1000000)⟩, ⟨13, true, (214881/500000)⟩, ⟨39, true, (467521/1000000)⟩, ⟨178, true, (60471/500000)⟩, ⟨278, true, (100327/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (155028201/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 38, 40, 41, 42, 43, 44, 45, 52, 55, 58, 59, 61, 63, 65, 66, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [44, 26, 81, 90, 13, 89, 62], ⟨137, true, (243221/1000000)⟩⟩, ⟨.polynomial 31, [82, 24, 76, 27, 6, 90, 63], ⟨379, true, (26081/125000)⟩⟩, ⟨.polynomial 115, [97, 47, 80, 34, 31, 91, 73], ⟨257, true, (218791/1000000)⟩⟩, ⟨.polynomial 89, [97, 23, 18, 100, 32, 89, 62], ⟨68, true, (21093/100000)⟩⟩, ⟨.polynomial 34, [89, 90, 86, 27, 23, 91, 68], ⟨146, true, (209287/1000000)⟩⟩, ⟨.polynomial 90, [23, 91, 87, 27, 22, 92, 69], ⟨156, true, (867/4000)⟩⟩, ⟨.polynomial 37, [81, 24, 13, 89, 39, 10, 59], ⟨178, true, (121997/1000000)⟩⟩, ⟨.polynomial 38, [107, 89, 101, 32, 105, 25, 80], ⟨256, true, (45429/250000)⟩⟩]
def state30 : List Endpoint := [⟨256, true, (45429/250000)⟩, ⟨178, true, (121997/1000000)⟩, ⟨156, true, (867/4000)⟩, ⟨146, true, (209287/1000000)⟩, ⟨68, true, (21093/100000)⟩, ⟨257, true, (218791/1000000)⟩, ⟨379, true, (26081/125000)⟩, ⟨137, true, (243221/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 116, [106, 16, 94, 50, 105, 90, 73], ⟨69, true, (100213/1000000)⟩⟩, ⟨.polynomial 40, [48, 17, 95, 94, 32, 91, 74], ⟨469, true, (15107/62500)⟩⟩, ⟨.polynomial 92, [90, 91, 26, 93, 88, 9, 58], ⟨347, true, (112371/1000000)⟩⟩, ⟨.polynomial 93, [95, 46, 35, 93, 103, 6, 78], ⟨168, true, (62179/500000)⟩⟩, ⟨.polynomial 44, [108, 87, 40, 93, 55, 13, 65], ⟨78, true, (107477/500000)⟩⟩, ⟨.polynomial 45, [39, 6, 103, 94, 38, 47, 69], ⟨278, true, (109419/500000)⟩⟩, ⟨.polynomial 46, [32, 89, 91, 95, 22, 15, 67], ⟨178, true, (25299/200000)⟩⟩, ⟨.polynomial 117, [32, 90, 56, 96, 18, 16, 68], ⟨678, true, (4809/40000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (4809/40000)⟩, ⟨178, true, (25299/200000)⟩, ⟨278, true, (109419/500000)⟩, ⟨78, true, (107477/500000)⟩, ⟨168, true, (62179/500000)⟩, ⟨347, true, (112371/1000000)⟩, ⟨469, true, (15107/62500)⟩, ⟨69, true, (100213/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [112, 91, 99, 43, 54, 21, 62], ⟨37, true, (121073/500000)⟩⟩, ⟨.polynomial 94, [19, 8, 20], ⟨39, true, (243901/500000)⟩⟩, ⟨.polynomial 50, [30, 5, 52], ⟨48, true, (47553/100000)⟩⟩, ⟨.polynomial 96, [113, 56, 13], ⟨15, true, (222171/500000)⟩⟩, ⟨.polynomial 51, [114, 11, 61], ⟨59, true, (26191/62500)⟩⟩, ⟨.polynomial 118, [59, 8, 22], ⟨58, true, (165611/250000)⟩⟩, ⟨.polynomial 52, [53, 111, 11], ⟨234, true, (432031/1000000)⟩⟩, ⟨.polynomial 53, [54, 20, 106], ⟨235, true, (538451/1000000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (538451/1000000)⟩, ⟨234, true, (432031/1000000)⟩, ⟨58, true, (165611/250000)⟩, ⟨59, true, (26191/62500)⟩, ⟨15, true, (222171/500000)⟩, ⟨48, true, (47553/100000)⟩, ⟨39, true, (243901/500000)⟩, ⟨37, true, (121073/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 54, [64, 110, 27], ⟨239, true, (243221/500000)⟩⟩, ⟨.polynomial 55, [115, 114, 55], ⟨127, true, (102083/250000)⟩⟩, ⟨.polynomial 98, [116, 50, 78], ⟨128, true, (470979/1000000)⟩⟩, ⟨.polynomial 56, [66, 113, 17], ⟨249, true, (601933/1000000)⟩⟩, ⟨.polynomial 99, [117, 14, 62], ⟨248, true, (89479/200000)⟩⟩, ⟨.polynomial 100, [26, 15, 30], ⟨258, true, (285303/500000)⟩⟩, ⟨.polynomial 102, [19, 28, 39], ⟨349, true, (274731/500000)⟩⟩, ⟨.polynomial 119, [114, 30, 67], ⟨135, true, (688301/1000000)⟩⟩]
def state33 : List Endpoint := [⟨135, true, (688301/1000000)⟩, ⟨349, true, (274731/500000)⟩, ⟨258, true, (285303/500000)⟩, ⟨248, true, (89479/200000)⟩, ⟨249, true, (601933/1000000)⟩, ⟨128, true, (470979/1000000)⟩, ⟨127, true, (102083/250000)⟩, ⟨239, true, (243221/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [115, 30, 32], ⟨359, true, (291637/500000)⟩⟩, ⟨.polynomial 60, [44, 67, 18], ⟨148, true, (260909/500000)⟩⟩, ⟨.polynomial 103, [44, 68, 18], ⟨468, true, (194403/500000)⟩⟩, ⟨.polynomial 61, [69, 44, 110], ⟨489, true, (457/1000)⟩⟩, ⟨.polynomial 104, [72, 37, 21], ⟨158, true, (19111/31250)⟩⟩, ⟨.polynomial 120, [6, 92], ⟨469, true, (7837/31250)⟩⟩, ⟨.polynomial 105, [15], ⟨123, true, (432031/1000000)⟩⟩, ⟨.polynomial 106, [19], ⟨13, true, (222171/500000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (222171/500000)⟩, ⟨123, true, (432031/1000000)⟩, ⟨469, true, (7837/31250)⟩, ⟨158, true, (19111/31250)⟩, ⟨489, true, (457/1000)⟩, ⟨468, true, (194403/500000)⟩, ⟨148, true, (260909/500000)⟩, ⟨359, true, (291637/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨13, true, (222171/500000)⟩, ⟨123, true, (432031/1000000)⟩, ⟨469, true, (7837/31250)⟩, ⟨158, true, (19111/31250)⟩, ⟨489, true, (457/1000)⟩, ⟨468, true, (194403/500000)⟩, ⟨148, true, (260909/500000)⟩, ⟨359, true, (291637/500000)⟩, ⟨135, true, (688301/1000000)⟩, ⟨258, true, (285303/500000)⟩, ⟨248, true, (89479/200000)⟩, ⟨249, true, (601933/1000000)⟩, ⟨128, true, (470979/1000000)⟩, ⟨127, true, (102083/250000)⟩, ⟨239, true, (243221/500000)⟩, ⟨235, true, (538451/1000000)⟩, ⟨234, true, (432031/1000000)⟩, ⟨58, true, (165611/250000)⟩, ⟨59, true, (26191/62500)⟩, ⟨48, true, (47553/100000)⟩, ⟨39, true, (243901/500000)⟩, ⟨37, true, (121073/500000)⟩, ⟨178, true, (25299/200000)⟩, ⟨278, true, (109419/500000)⟩, ⟨78, true, (107477/500000)⟩, ⟨168, true, (62179/500000)⟩, ⟨347, true, (112371/1000000)⟩, ⟨69, true, (100213/1000000)⟩, ⟨256, true, (45429/250000)⟩, ⟨156, true, (867/4000)⟩, ⟨68, true, (21093/100000)⟩, ⟨257, true, (218791/1000000)⟩, ⟨379, true, (26081/125000)⟩, ⟨137, true, (243221/1000000)⟩, ⟨579, true, (140813/500000)⟩, ⟨578, true, (132977/1000000)⟩, ⟨36, true, (212151/1000000)⟩, ⟨369, true, (87719/500000)⟩, ⟨389, true, (91637/500000)⟩, ⟨38, true, (96779/1000000)⟩, ⟨189, true, (158651/1000000)⟩, ⟨139, true, (173101/1000000)⟩, ⟨138, true, (21607/125000)⟩, ⟨28, true, (102249/1000000)⟩, ⟨356, true, (62091/125000)⟩, ⟨289, true, (519581/1000000)⟩, ⟨279, true, (218213/500000)⟩, ⟨237, true, (11333/50000)⟩, ⟨27, true, (7493/62500)⟩, ⟨126, true, (52753/500000)⟩, ⟨16, true, (2103/15625)⟩, ⟨57, true, (314513/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51441896359/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨245, true, (6375094527844001/25200400000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 53, 54, 57, 60, 61, 71, 72, 75, 77, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 89, 51, 21, 98, 41, 83], ⟨179, true, (60871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [80, 89, 51, 37, 19, 8, 84], ⟨569, true, (119463/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [78, 31, 52, 101, 109, 17, 3], ⟨236, true, (115807/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 32, 53, 102, 109, 99, 98], ⟨246, true, (66857/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [80, 33, 54, 103, 52, 35, 17], ⟨267, true, (90351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [81, 34, 55, 104, 48, 14, 17], ⟨268, true, (249719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [79, 32, 100, 53, 34, 50, 91], ⟨567, true, (120761/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [79, 96, 38, 54, 17, 97, 91], ⟨478, true, (13677/100000)⟩⟩]
def state35 : List Endpoint := [⟨478, true, (13677/100000)⟩, ⟨567, true, (120761/500000)⟩, ⟨268, true, (249719/1000000)⟩, ⟨267, true, (90351/500000)⟩, ⟨246, true, (66857/250000)⟩, ⟨236, true, (115807/500000)⟩, ⟨569, true, (119463/500000)⟩, ⟨179, true, (60871/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [79, 96, 57, 5, 31, 95, 30], ⟨678, true, (61243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 97, 58, 6, 55, 41, 8], ⟨679, true, (179977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 98, 59, 7, 55, 48, 50], ⟨689, true, (106723/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 48, 102, 8, 115, 11, 109], ⟨16, true, (136393/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [80, 4, 35, 106, 118, 31], ⟨47, true, (128267/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [81, 5, 36, 107, 118, 113, 30], ⟨57, true, (64741/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [82, 6, 37, 108, 83, 78], ⟨127, false, (634159/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [83, 7, 38, 109, 82, 78], ⟨279, false, (163563/250000)⟩⟩]
def state36 : List Endpoint := [⟨279, false, (163563/250000)⟩, ⟨127, false, (634159/1000000)⟩, ⟨57, true, (64741/200000)⟩, ⟨47, true, (128267/1000000)⟩, ⟨16, true, (136393/1000000)⟩, ⟨689, true, (106723/500000)⟩, ⟨679, true, (179977/1000000)⟩, ⟨678, true, (61243/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [84, 8, 39, 110, 111, 22], ⟨147, true, (131589/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [85, 9, 40, 111, 13, 22], ⟨467, true, (134843/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [86, 10, 41, 112, 29, 22], ⟨479, true, (115709/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [87, 11, 42, 113, 112, 105, 22], ⟨157, true, (179373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [87, 22, 111, 16, 115, 112], ⟨126, true, (105531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 23, 112, 17, 118, 111, 59], ⟨368, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [82, 2, 55, 111, 112, 106, 28], ⟨478, true, (138499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [82, 57, 55, 112, 130, 128, 125], ⟨27, true, (121603/1000000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (121603/1000000)⟩, ⟨478, true, (138499/1000000)⟩, ⟨368, true, (120543/1000000)⟩, ⟨126, true, (105531/1000000)⟩, ⟨157, true, (179373/500000)⟩, ⟨479, true, (115709/500000)⟩, ⟨467, true, (134843/1000000)⟩, ⟨147, true, (131589/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨27, true, (121603/1000000)⟩, ⟨478, true, (138499/1000000)⟩, ⟨368, true, (120543/1000000)⟩, ⟨126, true, (105531/1000000)⟩, ⟨157, true, (179373/500000)⟩, ⟨479, true, (115709/500000)⟩, ⟨467, true, (134843/1000000)⟩, ⟨147, true, (131589/500000)⟩, ⟨279, false, (163563/250000)⟩, ⟨127, false, (634159/1000000)⟩, ⟨57, true, (64741/200000)⟩, ⟨47, true, (128267/1000000)⟩, ⟨16, true, (136393/1000000)⟩, ⟨689, true, (106723/500000)⟩, ⟨679, true, (179977/1000000)⟩, ⟨678, true, (61243/500000)⟩, ⟨567, true, (120761/500000)⟩, ⟨268, true, (249719/1000000)⟩, ⟨267, true, (90351/500000)⟩, ⟨246, true, (66857/250000)⟩, ⟨236, true, (115807/500000)⟩, ⟨569, true, (119463/500000)⟩, ⟨13, true, (222171/500000)⟩, ⟨123, true, (432031/1000000)⟩, ⟨469, true, (7837/31250)⟩, ⟨359, true, (291637/500000)⟩, ⟨135, true, (688301/1000000)⟩, ⟨239, true, (243221/500000)⟩, ⟨234, true, (432031/1000000)⟩, ⟨39, true, (243901/500000)⟩, ⟨178, true, (25299/200000)⟩, ⟨278, true, (109419/500000)⟩, ⟨78, true, (107477/500000)⟩, ⟨168, true, (62179/500000)⟩, ⟨347, true, (112371/1000000)⟩, ⟨69, true, (100213/1000000)⟩, ⟨256, true, (45429/250000)⟩, ⟨156, true, (867/4000)⟩, ⟨68, true, (21093/100000)⟩, ⟨257, true, (218791/1000000)⟩, ⟨379, true, (26081/125000)⟩, ⟨579, true, (140813/500000)⟩, ⟨578, true, (132977/1000000)⟩, ⟨369, true, (87719/500000)⟩, ⟨38, true, (96779/1000000)⟩, ⟨139, true, (173101/1000000)⟩, ⟨138, true, (21607/125000)⟩, ⟨356, true, (62091/125000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 31, 32, 38, 40, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 63, 65, 66, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [55, 41, 40, 83, 82, 37, 76], ⟨167, true, (12729/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [53, 76, 6, 2, 29, 90, 28], ⟨237, true, (239137/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 77, 43, 44, 95, 46, 31], ⟨37, true, (250959/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 78, 44, 45, 29, 49, 48], ⟨137, true, (121951/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 79, 45, 46, 51, 6, 47], ⟨367, true, (183171/1000000)⟩⟩, ⟨.polynomial 121, [2, 15, 88], ⟨35, true, (41729/62500)⟩⟩, ⟨.polynomial 107, [17, 38, 7], ⟨48, true, (12043/25000)⟩⟩, ⟨.polynomial 66, [17, 39, 49], ⟨58, true, (167909/250000)⟩⟩]
def state38 : List Endpoint := [⟨58, true, (167909/250000)⟩, ⟨48, true, (12043/25000)⟩, ⟨35, true, (41729/62500)⟩, ⟨367, true, (183171/1000000)⟩, ⟨137, true, (121951/500000)⟩, ⟨37, true, (250959/1000000)⟩, ⟨237, true, (239137/1000000)⟩, ⟨167, true, (12729/100000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 67, [99, 43, 29], ⟨59, true, (432139/1000000)⟩⟩, ⟨.polynomial 108, [47, 44, 22], ⟨89, true, (524589/1000000)⟩⟩, ⟨.polynomial 68, [8, 97, 44], ⟨234, true, (111127/250000)⟩⟩, ⟨.polynomial 109, [9, 50, 94], ⟨235, true, (34433/62500)⟩⟩, ⟨.polynomial 2, [99, 43, 13], ⟨248, true, (450337/1000000)⟩⟩, ⟨.polynomial 2, [75, 100, 14], ⟨278, false, (307903/1000000)⟩⟩, ⟨.polynomial 69, [33, 99, 38], ⟨249, true, (152803/250000)⟩⟩, ⟨.polynomial 70, [51, 100, 36], ⟨259, true, (256821/500000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (256821/500000)⟩, ⟨249, true, (152803/250000)⟩, ⟨278, false, (307903/1000000)⟩, ⟨248, true, (450337/1000000)⟩, ⟨235, true, (34433/62500)⟩, ⟨234, true, (111127/250000)⟩, ⟨89, true, (524589/1000000)⟩, ⟨59, true, (432139/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 122, [19, 34, 15], ⟨127, true, (413523/1000000)⟩⟩, ⟨.polynomial 123, [20, 34, 50], ⟨128, true, (59951/125000)⟩⟩, ⟨.polynomial 71, [36, 103, 32], ⟨279, true, (453679/1000000)⟩⟩, ⟨.polynomial 3, [36, 104, 32], ⟨289, true, (111233/200000)⟩⟩, ⟨.polynomial 124, [54, 16, 27], ⟨134, true, (619451/1000000)⟩⟩, ⟨.polynomial 72, [55, 16, 27], ⟨346, true, (86077/200000)⟩⟩, ⟨.polynomial 73, [105, 18, 26], ⟨135, true, (21739/31250)⟩⟩, ⟨.polynomial 74, [106, 18, 39], ⟨356, true, (517693/1000000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (517693/1000000)⟩, ⟨135, true, (21739/31250)⟩, ⟨346, true, (86077/200000)⟩, ⟨134, true, (619451/1000000)⟩, ⟨289, true, (111233/200000)⟩, ⟨279, true, (453679/1000000)⟩, ⟨128, true, (59951/125000)⟩, ⟨127, true, (413523/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 5, [31, 25, 54], ⟨148, true, (132043/250000)⟩⟩, ⟨.polynomial 75, [31, 26, 40], ⟨468, true, (98957/250000)⟩⟩, ⟨.polynomial 76, [27, 31, 101], ⟨489, true, (462917/1000000)⟩⟩, ⟨.polynomial 6, [31, 69, 57], ⟨158, true, (309109/500000)⟩⟩, ⟨.polynomial 77, [44, 70, 43], ⟨568, true, (99397/200000)⟩⟩, ⟨.polynomial 110, [128, 16, 127, 118, 96], ⟨28, true, (5289/50000)⟩⟩, ⟨.polynomial 125, [128, 108, 122, 17, 101], ⟨245, true, (6533/25000)⟩⟩, ⟨.polynomial 111, [129, 32, 24, 118, 93], ⟨47, true, (129919/1000000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (129919/1000000)⟩, ⟨245, true, (6533/25000)⟩, ⟨28, true, (5289/50000)⟩, ⟨568, true, (99397/200000)⟩, ⟨158, true, (309109/500000)⟩, ⟨489, true, (462917/1000000)⟩, ⟨468, true, (98957/250000)⟩, ⟨148, true, (132043/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨47, true, (129919/1000000)⟩, ⟨245, true, (6533/25000)⟩, ⟨28, true, (5289/50000)⟩, ⟨568, true, (99397/200000)⟩, ⟨158, true, (309109/500000)⟩, ⟨489, true, (462917/1000000)⟩, ⟨468, true, (98957/250000)⟩, ⟨148, true, (132043/250000)⟩, ⟨356, true, (517693/1000000)⟩, ⟨135, true, (21739/31250)⟩, ⟨346, true, (86077/200000)⟩, ⟨134, true, (619451/1000000)⟩, ⟨289, true, (111233/200000)⟩, ⟨279, true, (453679/1000000)⟩, ⟨128, true, (59951/125000)⟩, ⟨127, true, (413523/1000000)⟩, ⟨259, true, (256821/500000)⟩, ⟨249, true, (152803/250000)⟩, ⟨278, false, (307903/1000000)⟩, ⟨248, true, (450337/1000000)⟩, ⟨235, true, (34433/62500)⟩, ⟨234, true, (111127/250000)⟩, ⟨89, true, (524589/1000000)⟩, ⟨59, true, (432139/1000000)⟩, ⟨58, true, (167909/250000)⟩, ⟨48, true, (12043/25000)⟩, ⟨35, true, (41729/62500)⟩, ⟨237, true, (239137/1000000)⟩, ⟨27, true, (121603/1000000)⟩, ⟨478, true, (138499/1000000)⟩, ⟨368, true, (120543/1000000)⟩, ⟨126, true, (105531/1000000)⟩, ⟨157, true, (179373/500000)⟩, ⟨279, false, (163563/250000)⟩, ⟨127, false, (634159/1000000)⟩, ⟨57, true, (64741/200000)⟩, ⟨16, true, (136393/1000000)⟩, ⟨246, true, (66857/250000)⟩, ⟨236, true, (115807/500000)⟩, ⟨569, true, (119463/500000)⟩, ⟨13, true, (222171/500000)⟩, ⟨123, true, (432031/1000000)⟩, ⟨359, true, (291637/500000)⟩, ⟨39, true, (243901/500000)⟩, ⟨178, true, (25299/200000)⟩, ⟨278, true, (109419/500000)⟩, ⟨168, true, (62179/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 36, 40, 41, 42, 44, 51, 52, 53, 54, 55, 57, 61, 62, 63, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [87, 29, 86, 7, 61], ⟨147, true, (266463/1000000)⟩⟩, ⟨.polynomial 80, [38, 30, 87, 7, 62], ⟨467, true, (136911/1000000)⟩⟩, ⟨.polynomial 81, [88, 7, 19, 31, 63], ⟨479, true, (947/4000)⟩⟩, ⟨.polynomial 84, [12, 78, 84, 79, 53], ⟨139, true, (175769/1000000)⟩⟩, ⟨.polynomial 18, [8, 79, 80, 50, 54], ⟨189, true, (165501/1000000)⟩⟩, ⟨.polynomial 85, [32, 79, 18, 85, 23], ⟨379, true, (10463/50000)⟩⟩, ⟨.polynomial 112, [8, 89, 31, 94, 67], ⟨38, true, (25323/250000)⟩⟩, ⟨.polynomial 126, [95, 51, 21, 87, 25], ⟨138, true, (183069/1000000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (183069/1000000)⟩, ⟨38, true, (25323/250000)⟩, ⟨379, true, (10463/50000)⟩, ⟨189, true, (165501/1000000)⟩, ⟨139, true, (175769/1000000)⟩, ⟨479, true, (947/4000)⟩, ⟨467, true, (136911/1000000)⟩, ⟨147, true, (266463/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [96, 82, 20, 88, 26], ⟨389, true, (7843/40000)⟩⟩, ⟨.polynomial 113, [92, 12, 39, 86, 61], ⟨358, true, (119107/1000000)⟩⟩, ⟨.polynomial 25, [91, 33, 85, 36, 6, 100, 79], ⟨369, true, (89871/500000)⟩⟩, ⟨.polynomial 114, [31, 47, 20, 104, 52, 101, 70], ⟨36, true, (55203/250000)⟩⟩, ⟨.polynomial 86, [13, 48, 91, 105, 99, 102, 71], ⟨46, true, (146047/1000000)⟩⟩, ⟨.polynomial 28, [95, 32, 93, 14, 3, 99, 79], ⟨578, true, (6943/50000)⟩⟩, ⟨.polynomial 29, [96, 31, 8, 15, 56, 100, 80], ⟨579, true, (148969/500000)⟩⟩, ⟨.polynomial 30, [59, 36, 95, 102, 7, 101, 76], ⟨137, true, (253583/1000000)⟩⟩]
def state43 : List Endpoint := [⟨137, true, (253583/1000000)⟩, ⟨579, true, (148969/500000)⟩, ⟨578, true, (6943/50000)⟩, ⟨46, true, (146047/1000000)⟩, ⟨36, true, (55203/250000)⟩, ⟨369, true, (89871/500000)⟩, ⟨358, true, (119107/1000000)⟩, ⟨389, true, (7843/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [96, 33, 90, 37, 7, 102, 77], ⟨379, true, (8633/40000)⟩⟩, ⟨.polynomial 115, [108, 62, 94, 45, 41, 103, 87], ⟨257, true, (233457/1000000)⟩⟩, ⟨.polynomial 89, [108, 30, 21, 110, 42, 102, 76], ⟨68, true, (6973/31250)⟩⟩, ⟨.polynomial 34, [30, 103, 100, 36, 29, 104, 82], ⟨146, true, (213909/1000000)⟩⟩, ⟨.polynomial 90, [29, 104, 101, 36, 28, 105, 83], ⟨156, true, (223829/1000000)⟩⟩, ⟨.polynomial 38, [116, 102, 111, 62, 114, 30, 93], ⟨256, true, (18559/100000)⟩⟩, ⟨.polynomial 116, [115, 18, 106, 62, 114, 103, 86], ⟨69, true, (25661/250000)⟩⟩, ⟨.polynomial 92, [102, 103, 30, 105, 100, 7, 72], ⟨347, true, (4623/40000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (4623/40000)⟩, ⟨69, true, (25661/250000)⟩, ⟨256, true, (18559/100000)⟩, ⟨156, true, (223829/1000000)⟩, ⟨146, true, (213909/1000000)⟩, ⟨68, true, (6973/31250)⟩, ⟨257, true, (233457/1000000)⟩, ⟨379, true, (8633/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 93, [107, 55, 43, 105, 112, 4, 90], ⟨168, true, (64333/500000)⟩⟩, ⟨.polynomial 44, [51, 99, 48, 105, 68, 11, 79], ⟨78, true, (22579/100000)⟩⟩, ⟨.polynomial 45, [47, 70, 113, 106, 67, 55, 83], ⟨278, true, (228461/1000000)⟩⟩, ⟨.polynomial 46, [36, 101, 103, 107, 23, 13, 81], ⟨178, true, (64909/500000)⟩⟩, ⟨.polynomial 117, [36, 102, 67, 108, 17, 14, 82], ⟨678, true, (25319/200000)⟩⟩, ⟨.polynomial 48, [55, 103, 111, 51, 64, 20, 76], ⟨37, true, (258229/1000000)⟩⟩, ⟨.polynomial 127, [0, 65, 112], ⟨35, true, (337467/500000)⟩⟩, ⟨.polynomial 94, [19, 8, 20], ⟨39, true, (251599/500000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (251599/500000)⟩, ⟨35, true, (337467/500000)⟩, ⟨37, true, (258229/1000000)⟩, ⟨678, true, (25319/200000)⟩, ⟨178, true, (64909/500000)⟩, ⟨278, true, (228461/1000000)⟩, ⟨78, true, (22579/100000)⟩, ⟨168, true, (64333/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [32, 6, 61], ⟨48, true, (7722/15625)⟩⟩, ⟨.polynomial 96, [123, 69, 12], ⟨15, true, (226611/500000)⟩⟩, ⟨.polynomial 51, [124, 11, 73], ⟨59, true, (43457/100000)⟩⟩, ⟨.polynomial 118, [70, 9, 21], ⟨58, true, (137671/200000)⟩⟩, ⟨.polynomial 52, [63, 122, 12], ⟨234, true, (13991/31250)⟩⟩, ⟨.polynomial 53, [64, 19, 119], ⟨235, true, (282797/500000)⟩⟩, ⟨.polynomial 54, [76, 122, 27], ⟨239, true, (126089/250000)⟩⟩, ⟨.polynomial 98, [126, 58, 92], ⟨128, true, (98421/200000)⟩⟩]
def state46 : List Endpoint := [⟨128, true, (98421/200000)⟩, ⟨239, true, (126089/250000)⟩, ⟨235, true, (282797/500000)⟩, ⟨234, true, (13991/31250)⟩, ⟨58, true, (137671/200000)⟩, ⟨59, true, (43457/100000)⟩, ⟨15, true, (226611/500000)⟩, ⟨48, true, (7722/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨128, true, (98421/200000)⟩, ⟨239, true, (126089/250000)⟩, ⟨235, true, (282797/500000)⟩, ⟨234, true, (13991/31250)⟩, ⟨58, true, (137671/200000)⟩, ⟨59, true, (43457/100000)⟩, ⟨15, true, (226611/500000)⟩, ⟨48, true, (7722/15625)⟩, ⟨39, true, (251599/500000)⟩, ⟨35, true, (337467/500000)⟩, ⟨37, true, (258229/1000000)⟩, ⟨678, true, (25319/200000)⟩, ⟨178, true, (64909/500000)⟩, ⟨278, true, (228461/1000000)⟩, ⟨78, true, (22579/100000)⟩, ⟨168, true, (64333/500000)⟩, ⟨347, true, (4623/40000)⟩, ⟨69, true, (25661/250000)⟩, ⟨256, true, (18559/100000)⟩, ⟨156, true, (223829/1000000)⟩, ⟨68, true, (6973/31250)⟩, ⟨257, true, (233457/1000000)⟩, ⟨379, true, (8633/40000)⟩, ⟨137, true, (253583/1000000)⟩, ⟨579, true, (148969/500000)⟩, ⟨578, true, (6943/50000)⟩, ⟨46, true, (146047/1000000)⟩, ⟨36, true, (55203/250000)⟩, ⟨369, true, (89871/500000)⟩, ⟨389, true, (7843/40000)⟩, ⟨38, true, (25323/250000)⟩, ⟨189, true, (165501/1000000)⟩, ⟨139, true, (175769/1000000)⟩, ⟨479, true, (947/4000)⟩, ⟨467, true, (136911/1000000)⟩, ⟨147, true, (266463/1000000)⟩, ⟨245, true, (6533/25000)⟩, ⟨28, true, (5289/50000)⟩, ⟨356, true, (517693/1000000)⟩, ⟨289, true, (111233/200000)⟩, ⟨279, true, (453679/1000000)⟩, ⟨127, true, (413523/1000000)⟩, ⟨249, true, (152803/250000)⟩, ⟨278, false, (307903/1000000)⟩, ⟨237, true, (239137/1000000)⟩, ⟨27, true, (121603/1000000)⟩, ⟨478, true, (138499/1000000)⟩, ⟨126, true, (105531/1000000)⟩, ⟨157, true, (179373/500000)⟩, ⟨279, false, (163563/250000)⟩, ⟨127, false, (634159/1000000)⟩, ⟨57, true, (64741/200000)⟩, ⟨16, true, (136393/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 36, 37, 38, 39, 41, 42, 48, 52, 53, 55, 57, 58, 67, 68, 69, 71, 72, 73, 74, 75, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 128, [18, 47, 19], ⟨125, true, (10299/20000)⟩⟩, ⟨.polynomial 100, [22, 14, 26], ⟨258, true, (300389/500000)⟩⟩, ⟨.polynomial 129, [52, 45, 14], ⟨128, false, (203061/250000)⟩⟩, ⟨.polynomial 130, [46, 52, 83], ⟨289, false, (173831/200000)⟩⟩, ⟨.polynomial 102, [20, 26, 37], ⟨349, true, (11363/20000)⟩⟩, ⟨.polynomial 59, [93, 27, 29], ⟨359, true, (606763/1000000)⟩⟩, ⟨.polynomial 60, [41, 52, 18], ⟨148, true, (26739/50000)⟩⟩, ⟨.polynomial 103, [41, 53, 18], ⟨468, true, (80401/200000)⟩⟩]
def state47 : List Endpoint := [⟨468, true, (80401/200000)⟩, ⟨148, true, (26739/50000)⟩, ⟨359, true, (606763/1000000)⟩, ⟨349, true, (11363/20000)⟩, ⟨289, false, (173831/200000)⟩, ⟨128, false, (203061/250000)⟩, ⟨258, true, (300389/500000)⟩, ⟨125, true, (10299/20000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 61, [54, 41, 88], ⟨489, true, (468249/1000000)⟩⟩, ⟨.polynomial 104, [57, 34, 21], ⟨158, true, (19607/31250)⟩⟩, ⟨.polynomial 120, [5, 72], ⟨469, true, (129657/500000)⟩⟩, ⟨.polynomial 105, [14], ⟨123, true, (13991/31250)⟩⟩, ⟨.polynomial 106, [18], ⟨13, true, (226611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 101, 64, 23, 108, 45, 95], ⟨179, true, (7723/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [92, 101, 66, 41, 19, 8, 96], ⟨569, true, (49461/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [90, 34, 67, 111, 118, 17, 3], ⟨236, true, (30081/125000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (30081/125000)⟩, ⟨569, true, (49461/200000)⟩, ⟨179, true, (7723/62500)⟩, ⟨13, true, (226611/500000)⟩, ⟨123, true, (13991/31250)⟩, ⟨469, true, (129657/500000)⟩, ⟨158, true, (19607/31250)⟩, ⟨489, true, (468249/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [91, 35, 68, 112, 118, 52, 109], ⟨246, true, (53869/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [92, 36, 69, 113, 62, 38, 58], ⟨267, true, (185853/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [93, 37, 70, 114, 55, 16, 18], ⟨268, true, (262513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [91, 35, 111, 63, 37, 57, 103], ⟨567, true, (246981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 107, 67, 4, 60, 42, 6], ⟨679, true, (46209/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 108, 68, 5, 60, 50, 52], ⟨689, true, (112719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [91, 50, 112, 6, 122, 9, 117], ⟨16, true, (13749/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [90, 69, 36, 115, 125, 30], ⟨47, true, (16509/125000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (16509/125000)⟩, ⟨16, true, (13749/100000)⟩, ⟨689, true, (112719/500000)⟩, ⟨679, true, (46209/250000)⟩, ⟨567, true, (246981/1000000)⟩, ⟨268, true, (262513/1000000)⟩, ⟨267, true, (185853/1000000)⟩, ⟨246, true, (53869/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [91, 70, 37, 116, 125, 121, 28], ⟨57, true, (82623/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [92, 71, 38, 117, 124, 51, 45], ⟨67, true, (8619/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [93, 72, 39, 118, 94, 23], ⟨127, false, (126133/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [94, 73, 40, 119, 93, 23], ⟨279, false, (650177/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [95, 74, 41, 120, 121, 21], ⟨147, true, (267603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [96, 75, 42, 121, 12, 21], ⟨467, true, (138469/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [97, 76, 43, 122, 72, 21], ⟨479, true, (237669/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [98, 77, 44, 123, 30, 116, 21], ⟨157, true, (181247/500000)⟩⟩]
def state50 : List Endpoint := [⟨157, true, (181247/500000)⟩, ⟨479, true, (237669/1000000)⟩, ⟨467, true, (138469/1000000)⟩, ⟨147, true, (267603/1000000)⟩, ⟨279, false, (650177/1000000)⟩, ⟨127, false, (126133/200000)⟩, ⟨67, true, (8619/62500)⟩, ⟨57, true, (82623/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨157, true, (181247/500000)⟩, ⟨479, true, (237669/1000000)⟩, ⟨467, true, (138469/1000000)⟩, ⟨147, true, (267603/1000000)⟩, ⟨279, false, (650177/1000000)⟩, ⟨127, false, (126133/200000)⟩, ⟨67, true, (8619/62500)⟩, ⟨57, true, (82623/250000)⟩, ⟨47, true, (16509/125000)⟩, ⟨16, true, (13749/100000)⟩, ⟨689, true, (112719/500000)⟩, ⟨679, true, (46209/250000)⟩, ⟨567, true, (246981/1000000)⟩, ⟨268, true, (262513/1000000)⟩, ⟨267, true, (185853/1000000)⟩, ⟨246, true, (53869/200000)⟩, ⟨236, true, (30081/125000)⟩, ⟨569, true, (49461/200000)⟩, ⟨123, true, (13991/31250)⟩, ⟨469, true, (129657/500000)⟩, ⟨148, true, (26739/50000)⟩, ⟨359, true, (606763/1000000)⟩, ⟨239, true, (126089/250000)⟩, ⟨234, true, (13991/31250)⟩, ⟨39, true, (251599/500000)⟩, ⟨35, true, (337467/500000)⟩, ⟨678, true, (25319/200000)⟩, ⟨178, true, (64909/500000)⟩, ⟨278, true, (228461/1000000)⟩, ⟨78, true, (22579/100000)⟩, ⟨168, true, (64333/500000)⟩, ⟨347, true, (4623/40000)⟩, ⟨69, true, (25661/250000)⟩, ⟨156, true, (223829/1000000)⟩, ⟨68, true, (6973/31250)⟩, ⟨257, true, (233457/1000000)⟩, ⟨379, true, (8633/40000)⟩, ⟨137, true, (253583/1000000)⟩, ⟨579, true, (148969/500000)⟩, ⟨578, true, (6943/50000)⟩, ⟨369, true, (89871/500000)⟩, ⟨389, true, (7843/40000)⟩, ⟨38, true, (25323/250000)⟩, ⟨356, true, (517693/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 25, 26, 33, 35, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 70, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 19, 81, 15, 84, 82], ⟨126, true, (13221/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 20, 82, 16, 86, 81, 42], ⟨368, true, (62337/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 2, 39, 81, 82, 76, 22], ⟨478, true, (69937/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 41, 39, 82, 97, 95, 92], ⟨27, true, (61261/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [55, 42, 40, 83, 82, 37, 76], ⟨167, true, (65249/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [53, 76, 6, 2, 28, 90, 27], ⟨237, true, (246791/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 77, 44, 45, 31, 48, 30], ⟨37, true, (65741/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 78, 45, 46, 50, 5, 47], ⟨367, true, (95067/500000)⟩⟩]
def state51 : List Endpoint := [⟨367, true, (95067/500000)⟩, ⟨37, true, (65741/250000)⟩, ⟨237, true, (246791/1000000)⟩, ⟨167, true, (65249/500000)⟩, ⟨27, true, (61261/500000)⟩, ⟨478, true, (69937/500000)⟩, ⟨368, true, (62337/500000)⟩, ⟨126, true, (13221/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 131, [1, 16, 39], ⟨34, true, (510611/1000000)⟩⟩, ⟨.polynomial 121, [2, 16, 88], ⟨35, true, (85807/125000)⟩⟩, ⟨.polynomial 107, [18, 39, 7], ⟨48, true, (62217/125000)⟩⟩, ⟨.polynomial 132, [98, 20, 44], ⟨15, true, (454319/1000000)⟩⟩, ⟨.polynomial 66, [19, 41, 51], ⟨58, true, (347571/500000)⟩⟩, ⟨.polynomial 67, [100, 45, 30], ⟨59, true, (442949/1000000)⟩⟩, ⟨.polynomial 133, [23, 20, 9], ⟨17, true, (101473/250000)⟩⟩, ⟨.polynomial 108, [49, 47, 25], ⟨89, true, (275609/500000)⟩⟩]
def state52 : List Endpoint := [⟨89, true, (275609/500000)⟩, ⟨17, true, (101473/250000)⟩, ⟨59, true, (442949/1000000)⟩, ⟨58, true, (347571/500000)⟩, ⟨15, true, (454319/1000000)⟩, ⟨48, true, (62217/125000)⟩, ⟨35, true, (85807/125000)⟩, ⟨34, true, (510611/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 68, [10, 99, 47], ⟨234, true, (227683/500000)⟩⟩, ⟨.polynomial 109, [11, 52, 96], ⟨235, true, (8957/15625)⟩⟩, ⟨.polynomial 2, [101, 46, 15], ⟨248, true, (92267/200000)⟩⟩, ⟨.polynomial 2, [77, 102, 16], ⟨278, false, (9579/31250)⟩⟩, ⟨.polynomial 69, [35, 101, 39], ⟨249, true, (621659/1000000)⟩⟩, ⟨.polynomial 123, [20, 34, 51], ⟨128, true, (496947/1000000)⟩⟩, ⟨.polynomial 71, [36, 103, 33], ⟨279, true, (463689/1000000)⟩⟩, ⟨.polynomial 3, [36, 104, 33], ⟨289, true, (580951/1000000)⟩⟩]
def state53 : List Endpoint := [⟨289, true, (580951/1000000)⟩, ⟨279, true, (463689/1000000)⟩, ⟨128, true, (496947/1000000)⟩, ⟨249, true, (621659/1000000)⟩, ⟨278, false, (9579/31250)⟩, ⟨248, true, (92267/200000)⟩, ⟨235, true, (8957/15625)⟩, ⟨234, true, (227683/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 124, [55, 61, 27], ⟨134, true, (636761/1000000)⟩⟩, ⟨.polynomial 72, [56, 17, 27], ⟨346, true, (222089/500000)⟩⟩, ⟨.polynomial 73, [105, 63, 26], ⟨135, true, (709077/1000000)⟩⟩, ⟨.polynomial 74, [106, 19, 39], ⟨356, true, (106023/200000)⟩⟩, ⟨.polynomial 5, [31, 25, 55], ⟨148, true, (107459/200000)⟩⟩, ⟨.polynomial 75, [31, 26, 55], ⟨468, true, (202469/500000)⟩⟩, ⟨.polynomial 76, [27, 31, 101], ⟨489, true, (470543/1000000)⟩⟩, ⟨.polynomial 6, [31, 70, 58], ⟨158, true, (157793/250000)⟩⟩]
def state54 : List Endpoint := [⟨158, true, (157793/250000)⟩, ⟨489, true, (470543/1000000)⟩, ⟨468, true, (202469/500000)⟩, ⟨148, true, (107459/200000)⟩, ⟨356, true, (106023/200000)⟩, ⟨135, true, (709077/1000000)⟩, ⟨346, true, (222089/500000)⟩, ⟨134, true, (636761/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 77, [44, 71, 58], ⟨568, true, (128109/250000)⟩⟩, ⟨.polynomial 110, [127, 14, 126, 118, 96], ⟨28, true, (107619/1000000)⟩⟩, ⟨.polynomial 125, [127, 108, 122, 15, 101], ⟨245, true, (267029/1000000)⟩⟩, ⟨.polynomial 111, [128, 32, 24, 118, 93], ⟨47, true, (66573/500000)⟩⟩, ⟨.polynomial 134, [27, 110, 124, 116, 103], ⟨345, true, (15679/125000)⟩⟩, ⟨.polynomial 79, [121, 34, 120, 8, 95], ⟨147, true, (134889/500000)⟩⟩, ⟨.polynomial 80, [53, 35, 121, 8, 96], ⟨467, true, (139661/1000000)⟩⟩, ⟨.polynomial 81, [122, 8, 18, 36, 97], ⟨479, true, (60583/250000)⟩⟩]
def state55 : List Endpoint := [⟨479, true, (60583/250000)⟩, ⟨467, true, (139661/1000000)⟩, ⟨147, true, (134889/500000)⟩, ⟨345, true, (15679/125000)⟩, ⟨47, true, (66573/500000)⟩, ⟨245, true, (267029/1000000)⟩, ⟨28, true, (107619/1000000)⟩, ⟨568, true, (128109/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨479, true, (60583/250000)⟩, ⟨467, true, (139661/1000000)⟩, ⟨147, true, (134889/500000)⟩, ⟨345, true, (15679/125000)⟩, ⟨47, true, (66573/500000)⟩, ⟨245, true, (267029/1000000)⟩, ⟨28, true, (107619/1000000)⟩, ⟨568, true, (128109/250000)⟩, ⟨158, true, (157793/250000)⟩, ⟨148, true, (107459/200000)⟩, ⟨356, true, (106023/200000)⟩, ⟨135, true, (709077/1000000)⟩, ⟨346, true, (222089/500000)⟩, ⟨134, true, (636761/1000000)⟩, ⟨289, true, (580951/1000000)⟩, ⟨279, true, (463689/1000000)⟩, ⟨128, true, (496947/1000000)⟩, ⟨249, true, (621659/1000000)⟩, ⟨278, false, (9579/31250)⟩, ⟨248, true, (92267/200000)⟩, ⟨235, true, (8957/15625)⟩, ⟨234, true, (227683/500000)⟩, ⟨89, true, (275609/500000)⟩, ⟨17, true, (101473/250000)⟩, ⟨59, true, (442949/1000000)⟩, ⟨58, true, (347571/500000)⟩, ⟨15, true, (454319/1000000)⟩, ⟨48, true, (62217/125000)⟩, ⟨35, true, (85807/125000)⟩, ⟨367, true, (95067/500000)⟩, ⟨237, true, (246791/1000000)⟩, ⟨167, true, (65249/500000)⟩, ⟨27, true, (61261/500000)⟩, ⟨478, true, (69937/500000)⟩, ⟨368, true, (62337/500000)⟩, ⟨157, true, (181247/500000)⟩, ⟨279, false, (650177/1000000)⟩, ⟨127, false, (126133/200000)⟩, ⟨57, true, (82623/250000)⟩, ⟨16, true, (13749/100000)⟩, ⟨679, true, (46209/250000)⟩, ⟨567, true, (246981/1000000)⟩, ⟨267, true, (185853/1000000)⟩, ⟨236, true, (30081/125000)⟩, ⟨569, true, (49461/200000)⟩, ⟨123, true, (13991/31250)⟩, ⟨359, true, (606763/1000000)⟩, ⟨39, true, (251599/500000)⟩, ⟨178, true, (64909/500000)⟩, ⟨278, true, (228461/1000000)⟩, ⟨168, true, (64333/500000)⟩, ⟨379, true, (8633/40000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 40, 44, 45, 47, 49, 51, 52, 54, 56, 57, 58, 61, 64, 67, 68, 70, 76, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 84, [11, 79, 85, 80, 55], ⟨139, true, (89381/500000)⟩⟩, ⟨.polynomial 18, [9, 80, 81, 51, 56], ⟨189, true, (42337/250000)⟩⟩, ⟨.polynomial 112, [8, 89, 29, 94, 67], ⟨38, true, (104371/1000000)⟩⟩, ⟨.polynomial 126, [95, 51, 19, 87, 21], ⟨138, true, (190159/1000000)⟩⟩, ⟨.polynomial 19, [96, 82, 18, 88, 22], ⟨389, true, (8179/40000)⟩⟩, ⟨.polynomial 113, [92, 12, 39, 86, 62], ⟨358, true, (30721/250000)⟩⟩, ⟨.polynomial 135, [85, 105, 94, 32, 95, 100, 77], ⟨126, true, (10597/100000)⟩⟩, ⟨.polynomial 25, [92, 31, 86, 35, 6, 101, 80], ⟨369, true, (36867/200000)⟩⟩]
def state56 : List Endpoint := [⟨369, true, (36867/200000)⟩, ⟨126, true, (10597/100000)⟩, ⟨358, true, (30721/250000)⟩, ⟨389, true, (8179/40000)⟩, ⟨138, true, (190159/1000000)⟩, ⟨38, true, (104371/1000000)⟩, ⟨189, true, (42337/250000)⟩, ⟨139, true, (89381/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 114, [28, 47, 19, 105, 53, 102, 71], ⟨36, true, (114319/500000)⟩⟩, ⟨.polynomial 86, [14, 48, 92, 106, 100, 103, 72], ⟨46, true, (147361/1000000)⟩⟩, ⟨.polynomial 28, [96, 29, 94, 15, 4, 100, 80], ⟨578, true, (35571/250000)⟩⟩, ⟨.polynomial 29, [97, 28, 62, 16, 57, 101, 81], ⟨579, true, (77227/250000)⟩⟩, ⟨.polynomial 30, [60, 33, 96, 103, 8, 102, 77], ⟨137, true, (260157/1000000)⟩⟩, ⟨.polynomial 31, [97, 30, 91, 34, 8, 103, 78], ⟨379, true, (220947/1000000)⟩⟩, ⟨.polynomial 115, [109, 63, 95, 46, 39, 104, 88], ⟨257, true, (121071/500000)⟩⟩, ⟨.polynomial 89, [109, 29, 22, 111, 40, 103, 77], ⟨68, true, (231323/1000000)⟩⟩]
def state57 : List Endpoint := [⟨68, true, (231323/1000000)⟩, ⟨257, true, (121071/500000)⟩, ⟨379, true, (220947/1000000)⟩, ⟨137, true, (260157/1000000)⟩, ⟨579, true, (77227/250000)⟩, ⟨578, true, (35571/250000)⟩, ⟨46, true, (147361/1000000)⟩, ⟨36, true, (114319/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 34, [29, 104, 101, 33, 28, 105, 83], ⟨146, true, (219321/1000000)⟩⟩, ⟨.polynomial 38, [116, 102, 111, 62, 114, 28, 93], ⟨256, true, (47423/250000)⟩⟩, ⟨.polynomial 92, [101, 102, 27, 104, 99, 5, 72], ⟨347, true, (117397/1000000)⟩⟩, ⟨.polynomial 136, [47, 98, 65, 58, 43, 104, 94], ⟨156, true, (231711/1000000)⟩⟩, ⟨.polynomial 93, [107, 13, 39, 105, 112, 3, 90], ⟨168, true, (65741/500000)⟩⟩, ⟨.polynomial 137, [119, 61, 44, 109, 53, 100, 58], ⟨69, true, (52589/500000)⟩⟩, ⟨.polynomial 44, [50, 100, 46, 106, 69, 11, 81], ⟨78, true, (117287/500000)⟩⟩, ⟨.polynomial 45, [44, 71, 114, 107, 68, 56, 84], ⟨278, true, (235679/1000000)⟩⟩]
def state58 : List Endpoint := [⟨278, true, (235679/1000000)⟩, ⟨78, true, (117287/500000)⟩, ⟨69, true, (52589/500000)⟩, ⟨168, true, (65741/500000)⟩, ⟨156, true, (231711/1000000)⟩, ⟨347, true, (117397/1000000)⟩, ⟨256, true, (47423/250000)⟩, ⟨146, true, (219321/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 46, [35, 102, 104, 108, 23, 13, 83], ⟨178, true, (132841/1000000)⟩⟩, ⟨.polynomial 117, [35, 103, 69, 109, 17, 14, 84], ⟨678, true, (130849/1000000)⟩⟩, ⟨.polynomial 48, [54, 104, 112, 48, 64, 21, 78], ⟨37, true, (33821/125000)⟩⟩, ⟨.polynomial 127, [0, 65, 113], ⟨35, true, (34703/50000)⟩⟩, ⟨.polynomial 94, [19, 6, 20], ⟨39, true, (518151/1000000)⟩⟩, ⟨.polynomial 50, [33, 6, 62], ⟨48, true, (253797/500000)⟩⟩, ⟨.polynomial 96, [124, 69, 10], ⟨15, true, (462201/1000000)⟩⟩, ⟨.polynomial 51, [125, 9, 75], ⟨59, true, (445483/1000000)⟩⟩]
def state59 : List Endpoint := [⟨59, true, (445483/1000000)⟩, ⟨15, true, (462201/1000000)⟩, ⟨48, true, (253797/500000)⟩, ⟨39, true, (518151/1000000)⟩, ⟨35, true, (34703/50000)⟩, ⟨37, true, (33821/125000)⟩, ⟨678, true, (130849/1000000)⟩, ⟨178, true, (132841/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 118, [70, 9, 21], ⟨58, true, (14147/20000)⟩⟩, ⟨.polynomial 52, [63, 123, 14], ⟨234, true, (114297/250000)⟩⟩, ⟨.polynomial 53, [64, 19, 120], ⟨235, true, (581933/1000000)⟩⟩, ⟨.polynomial 54, [78, 123, 27], ⟨239, true, (517983/1000000)⟩⟩, ⟨.polynomial 98, [127, 55, 94], ⟨128, true, (503103/1000000)⟩⟩, ⟨.polynomial 128, [19, 30, 17], ⟨125, true, (527373/1000000)⟩⟩, ⟨.polynomial 100, [23, 14, 27], ⟨258, true, (124021/200000)⟩⟩, ⟨.polynomial 138, [32, 81, 70], ⟨127, true, (422321/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (422321/1000000)⟩, ⟨258, true, (124021/200000)⟩, ⟨125, true, (527373/1000000)⟩, ⟨128, true, (503103/1000000)⟩, ⟨239, true, (517983/1000000)⟩, ⟨235, true, (581933/1000000)⟩, ⟨234, true, (114297/250000)⟩, ⟨58, true, (14147/20000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨127, true, (422321/1000000)⟩, ⟨258, true, (124021/200000)⟩, ⟨125, true, (527373/1000000)⟩, ⟨128, true, (503103/1000000)⟩, ⟨239, true, (517983/1000000)⟩, ⟨235, true, (581933/1000000)⟩, ⟨234, true, (114297/250000)⟩, ⟨58, true, (14147/20000)⟩, ⟨59, true, (445483/1000000)⟩, ⟨15, true, (462201/1000000)⟩, ⟨48, true, (253797/500000)⟩, ⟨39, true, (518151/1000000)⟩, ⟨35, true, (34703/50000)⟩, ⟨37, true, (33821/125000)⟩, ⟨678, true, (130849/1000000)⟩, ⟨178, true, (132841/1000000)⟩, ⟨278, true, (235679/1000000)⟩, ⟨78, true, (117287/500000)⟩, ⟨69, true, (52589/500000)⟩, ⟨168, true, (65741/500000)⟩, ⟨156, true, (231711/1000000)⟩, ⟨347, true, (117397/1000000)⟩, ⟨256, true, (47423/250000)⟩, ⟨68, true, (231323/1000000)⟩, ⟨257, true, (121071/500000)⟩, ⟨379, true, (220947/1000000)⟩, ⟨137, true, (260157/1000000)⟩, ⟨579, true, (77227/250000)⟩, ⟨578, true, (35571/250000)⟩, ⟨46, true, (147361/1000000)⟩, ⟨36, true, (114319/500000)⟩, ⟨369, true, (36867/200000)⟩, ⟨126, true, (10597/100000)⟩, ⟨389, true, (8179/40000)⟩, ⟨38, true, (104371/1000000)⟩, ⟨189, true, (42337/250000)⟩, ⟨139, true, (89381/500000)⟩, ⟨479, true, (60583/250000)⟩, ⟨467, true, (139661/1000000)⟩, ⟨147, true, (134889/500000)⟩, ⟨345, true, (15679/125000)⟩, ⟨245, true, (267029/1000000)⟩, ⟨28, true, (107619/1000000)⟩, ⟨356, true, (106023/200000)⟩, ⟨289, true, (580951/1000000)⟩, ⟨279, true, (463689/1000000)⟩, ⟨249, true, (621659/1000000)⟩, ⟨278, false, (9579/31250)⟩, ⟨367, true, (95067/500000)⟩, ⟨27, true, (61261/500000)⟩, ⟨478, true, (69937/500000)⟩, ⟨157, true, (181247/500000)⟩, ⟨279, false, (650177/1000000)⟩, ⟨127, false, (126133/200000)⟩, ⟨57, true, (82623/250000)⟩, ⟨16, true, (13749/100000)⟩, ⟨567, true, (246981/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 50, 54, 55, 57, 58, 69, 72, 73, 75, 76, 77, 78, 79, 81, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 129, [53, 47, 15], ⟨128, false, (12568/15625)⟩⟩, ⟨.polynomial 130, [48, 53, 84], ⟨289, false, (172741/200000)⟩⟩, ⟨.polynomial 102, [23, 27, 39], ⟨349, true, (145169/250000)⟩⟩, ⟨.polynomial 59, [94, 28, 30], ⟨359, true, (124571/200000)⟩⟩, ⟨.polynomial 60, [43, 54, 19], ⟨148, true, (542493/1000000)⟩⟩, ⟨.polynomial 103, [43, 55, 19], ⟨468, true, (25649/62500)⟩⟩, ⟨.polynomial 61, [56, 43, 89], ⟨489, true, (237603/500000)⟩⟩, ⟨.polynomial 104, [58, 35, 22], ⟨158, true, (637619/1000000)⟩⟩]
def state61 : List Endpoint := [⟨158, true, (637619/1000000)⟩, ⟨489, true, (237603/500000)⟩, ⟨468, true, (25649/62500)⟩, ⟨148, true, (542493/1000000)⟩, ⟨359, true, (124571/200000)⟩, ⟨349, true, (145169/250000)⟩, ⟨289, false, (172741/200000)⟩, ⟨128, false, (12568/15625)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [64, 36, 22], ⟨568, true, (260057/500000)⟩⟩, ⟨.polynomial 63, [37, 36, 92], ⟨589, true, (8503/15625)⟩⟩, ⟨.polynomial 120, [7, 75], ⟨469, true, (265031/1000000)⟩⟩, ⟨.polynomial 105, [17], ⟨123, true, (114297/250000)⟩⟩, ⟨.polynomial 106, [21], ⟨13, true, (462201/1000000)⟩⟩, ⟨.polynomial 139, [53], ⟨135, false, (109321/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [96, 105, 68, 27, 112, 50, 99], ⟨179, true, (125337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [96, 105, 70, 45, 23, 11, 100], ⟨569, true, (253049/1000000)⟩⟩]
def state62 : List Endpoint := [⟨569, true, (253049/1000000)⟩, ⟨179, true, (125337/1000000)⟩, ⟨135, false, (109321/125000)⟩, ⟨13, true, (462201/1000000)⟩, ⟨123, true, (114297/250000)⟩, ⟨469, true, (265031/1000000)⟩, ⟨589, true, (8503/15625)⟩, ⟨568, true, (260057/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [94, 36, 71, 115, 122, 21, 4], ⟨236, true, (246173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [95, 37, 72, 116, 122, 58, 113], ⟨246, true, (54133/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [96, 38, 73, 117, 67, 42, 18], ⟨267, true, (94843/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [97, 39, 74, 118, 61, 20, 22], ⟨268, true, (270109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [93, 110, 52, 3, 65, 45, 5], ⟨679, true, (94183/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [94, 111, 53, 4, 65, 54, 56], ⟨689, true, (232987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [94, 53, 115, 5, 125, 9, 120], ⟨16, true, (138599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [93, 73, 39, 118, 128, 33], ⟨47, true, (26969/200000)⟩⟩]
def state63 : List Endpoint := [⟨47, true, (26969/200000)⟩, ⟨16, true, (138599/1000000)⟩, ⟨689, true, (232987/1000000)⟩, ⟨679, true, (94183/500000)⟩, ⟨268, true, (270109/1000000)⟩, ⟨267, true, (94843/500000)⟩, ⟨246, true, (54133/200000)⟩, ⟨236, true, (246173/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [94, 74, 40, 119, 128, 124, 31], ⟨57, true, (335507/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [95, 75, 41, 120, 127, 54, 48], ⟨67, true, (703/5000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [96, 76, 42, 121, 97, 25], ⟨127, false, (313557/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [97, 77, 43, 122, 96, 25], ⟨279, false, (647003/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [98, 78, 44, 123, 124, 23], ⟨147, true, (135337/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [99, 79, 45, 124, 11, 23], ⟨467, true, (70471/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [100, 80, 46, 125, 76, 23], ⟨479, true, (3799/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [101, 81, 47, 126, 33, 119, 23], ⟨157, true, (368241/1000000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (368241/1000000)⟩, ⟨479, true, (3799/15625)⟩, ⟨467, true, (70471/500000)⟩, ⟨147, true, (135337/500000)⟩, ⟨279, false, (647003/1000000)⟩, ⟨127, false, (313557/500000)⟩, ⟨67, true, (703/5000)⟩, ⟨57, true, (335507/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨157, true, (368241/1000000)⟩, ⟨479, true, (3799/15625)⟩, ⟨467, true, (70471/500000)⟩, ⟨147, true, (135337/500000)⟩, ⟨279, false, (647003/1000000)⟩, ⟨127, false, (313557/500000)⟩, ⟨67, true, (703/5000)⟩, ⟨57, true, (335507/1000000)⟩, ⟨47, true, (26969/200000)⟩, ⟨16, true, (138599/1000000)⟩, ⟨689, true, (232987/1000000)⟩, ⟨679, true, (94183/500000)⟩, ⟨268, true, (270109/1000000)⟩, ⟨267, true, (94843/500000)⟩, ⟨246, true, (54133/200000)⟩, ⟨236, true, (246173/1000000)⟩, ⟨569, true, (253049/1000000)⟩, ⟨135, false, (109321/125000)⟩, ⟨123, true, (114297/250000)⟩, ⟨469, true, (265031/1000000)⟩, ⟨589, true, (8503/15625)⟩, ⟨568, true, (260057/500000)⟩, ⟨148, true, (542493/1000000)⟩, ⟨359, true, (124571/200000)⟩, ⟨239, true, (517983/1000000)⟩, ⟨234, true, (114297/250000)⟩, ⟨39, true, (518151/1000000)⟩, ⟨35, true, (34703/50000)⟩, ⟨678, true, (130849/1000000)⟩, ⟨178, true, (132841/1000000)⟩, ⟨278, true, (235679/1000000)⟩, ⟨78, true, (117287/500000)⟩, ⟨69, true, (52589/500000)⟩, ⟨168, true, (65741/500000)⟩, ⟨156, true, (231711/1000000)⟩, ⟨347, true, (117397/1000000)⟩, ⟨256, true, (47423/250000)⟩, ⟨68, true, (231323/1000000)⟩, ⟨257, true, (121071/500000)⟩, ⟨379, true, (220947/1000000)⟩, ⟨137, true, (260157/1000000)⟩, ⟨579, true, (77227/250000)⟩, ⟨578, true, (35571/250000)⟩, ⟨369, true, (36867/200000)⟩, ⟨126, true, (10597/100000)⟩, ⟨389, true, (8179/40000)⟩, ⟨38, true, (104371/1000000)⟩, ⟨139, true, (89381/500000)⟩, ⟨356, true, (106023/200000)⟩, ⟨367, true, (95067/500000)⟩, ⟨478, true, (69937/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 27, 28, 36, 38, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 68, 75, 80, 82, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [64, 50, 30, 89, 36, 81, 21], ⟨567, true, (250847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 20, 88, 15, 92, 87, 46], ⟨368, true, (127423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [61, 4, 51, 37, 102, 101, 98], ⟨27, true, (15451/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 3, 43, 88, 89, 83, 25], ⟨478, true, (70399/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [62, 45, 43, 89, 88, 38, 82], ⟨167, true, (133701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [60, 82, 6, 1, 30, 96, 29], ⟨237, true, (252193/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 83, 47, 48, 33, 52, 32], ⟨37, true, (136397/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 84, 48, 49, 55, 5, 50], ⟨367, true, (48721/250000)⟩⟩]
def state65 : List Endpoint := [⟨367, true, (48721/250000)⟩, ⟨37, true, (136397/500000)⟩, ⟨237, true, (252193/1000000)⟩, ⟨167, true, (133701/1000000)⟩, ⟨478, true, (70399/500000)⟩, ⟨27, true, (15451/125000)⟩, ⟨368, true, (127423/1000000)⟩, ⟨567, true, (250847/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 131, [1, 16, 43], ⟨34, true, (131259/250000)⟩⟩, ⟨.polynomial 121, [2, 16, 94], ⟨35, true, (701301/1000000)⟩⟩, ⟨.polynomial 107, [18, 41, 6], ⟨48, true, (510217/1000000)⟩⟩, ⟨.polynomial 132, [104, 20, 45], ⟨15, true, (46331/100000)⟩⟩, ⟨.polynomial 66, [19, 43, 54], ⟨58, true, (142473/200000)⟩⟩, ⟨.polynomial 67, [106, 45, 29], ⟨59, true, (451227/1000000)⟩⟩, ⟨.polynomial 133, [23, 20, 9], ⟨17, true, (4129/10000)⟩⟩, ⟨.polynomial 108, [52, 47, 25], ⟨89, true, (35593/62500)⟩⟩]
def state66 : List Endpoint := [⟨89, true, (35593/62500)⟩, ⟨17, true, (4129/10000)⟩, ⟨59, true, (451227/1000000)⟩, ⟨58, true, (142473/200000)⟩, ⟨15, true, (46331/100000)⟩, ⟨48, true, (510217/1000000)⟩, ⟨35, true, (701301/1000000)⟩, ⟨34, true, (131259/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [10, 105, 51], ⟨234, true, (46259/100000)⟩⟩, ⟨.polynomial 109, [11, 55, 102], ⟨235, true, (117467/200000)⟩⟩, ⟨.polynomial 2, [107, 48, 14], ⟨248, true, (469477/1000000)⟩⟩, ⟨.polynomial 2, [83, 108, 15], ⟨278, false, (76401/250000)⟩⟩, ⟨.polynomial 69, [34, 107, 39], ⟨249, true, (78587/125000)⟩⟩, ⟨.polynomial 123, [65, 33, 54], ⟨128, true, (507561/1000000)⟩⟩, ⟨.polynomial 71, [35, 109, 33], ⟨279, true, (117763/250000)⟩⟩, ⟨.polynomial 3, [35, 110, 33], ⟨289, true, (9314/15625)⟩⟩]
def state67 : List Endpoint := [⟨289, true, (9314/15625)⟩, ⟨279, true, (117763/250000)⟩, ⟨128, true, (507561/1000000)⟩, ⟨249, true, (78587/125000)⟩, ⟨278, false, (76401/250000)⟩, ⟨248, true, (469477/1000000)⟩, ⟨235, true, (117467/200000)⟩, ⟨234, true, (46259/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 124, [59, 64, 27], ⟨134, true, (162057/250000)⟩⟩, ⟨.polynomial 72, [60, 17, 27], ⟨346, true, (453223/1000000)⟩⟩, ⟨.polynomial 73, [111, 66, 26], ⟨135, true, (360699/500000)⟩⟩, ⟨.polynomial 74, [112, 19, 26], ⟨356, true, (538731/1000000)⟩⟩, ⟨.polynomial 5, [31, 24, 57], ⟨148, true, (544313/1000000)⟩⟩, ⟨.polynomial 75, [31, 25, 57], ⟨468, true, (412589/1000000)⟩⟩, ⟨.polynomial 76, [26, 31, 107], ⟨489, true, (238467/500000)⟩⟩, ⟨.polynomial 77, [30, 73, 59], ⟨568, true, (26199/50000)⟩⟩]
def state68 : List Endpoint := [⟨568, true, (26199/50000)⟩, ⟨489, true, (238467/500000)⟩, ⟨468, true, (412589/1000000)⟩, ⟨148, true, (544313/1000000)⟩, ⟨356, true, (538731/1000000)⟩, ⟨135, true, (360699/500000)⟩, ⟨346, true, (453223/1000000)⟩, ⟨134, true, (162057/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 110, [132, 13, 131, 123, 101], ⟨28, true, (108979/1000000)⟩⟩, ⟨.polynomial 125, [132, 113, 127, 14, 106], ⟨245, true, (54251/200000)⟩⟩, ⟨.polynomial 111, [133, 30, 23, 123, 98], ⟨47, true, (13561/100000)⟩⟩, ⟨.polynomial 134, [26, 115, 129, 121, 108], ⟨345, true, (31903/250000)⟩⟩, ⟨.polynomial 79, [126, 32, 125, 7, 100], ⟨147, true, (136079/500000)⟩⟩, ⟨.polynomial 80, [51, 33, 126, 7, 101], ⟨467, true, (70893/500000)⟩⟩, ⟨.polynomial 81, [127, 7, 17, 34, 102], ⟨479, true, (49267/200000)⟩⟩, ⟨.polynomial 82, [14, 118, 86, 121, 56], ⟨149, true, (28163/250000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (28163/250000)⟩, ⟨479, true, (49267/200000)⟩, ⟨467, true, (70893/500000)⟩, ⟨147, true, (136079/500000)⟩, ⟨345, true, (31903/250000)⟩, ⟨47, true, (13561/100000)⟩, ⟨245, true, (54251/200000)⟩, ⟨28, true, (108979/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨149, true, (28163/250000)⟩, ⟨479, true, (49267/200000)⟩, ⟨467, true, (70893/500000)⟩, ⟨147, true, (136079/500000)⟩, ⟨345, true, (31903/250000)⟩, ⟨47, true, (13561/100000)⟩, ⟨245, true, (54251/200000)⟩, ⟨28, true, (108979/1000000)⟩, ⟨568, true, (26199/50000)⟩, ⟨148, true, (544313/1000000)⟩, ⟨356, true, (538731/1000000)⟩, ⟨135, true, (360699/500000)⟩, ⟨346, true, (453223/1000000)⟩, ⟨134, true, (162057/250000)⟩, ⟨289, true, (9314/15625)⟩, ⟨279, true, (117763/250000)⟩, ⟨128, true, (507561/1000000)⟩, ⟨249, true, (78587/125000)⟩, ⟨278, false, (76401/250000)⟩, ⟨248, true, (469477/1000000)⟩, ⟨235, true, (117467/200000)⟩, ⟨234, true, (46259/100000)⟩, ⟨89, true, (35593/62500)⟩, ⟨17, true, (4129/10000)⟩, ⟨59, true, (451227/1000000)⟩, ⟨58, true, (142473/200000)⟩, ⟨15, true, (46331/100000)⟩, ⟨48, true, (510217/1000000)⟩, ⟨35, true, (701301/1000000)⟩, ⟨367, true, (48721/250000)⟩, ⟨237, true, (252193/1000000)⟩, ⟨167, true, (133701/1000000)⟩, ⟨478, true, (70399/500000)⟩, ⟨27, true, (15451/125000)⟩, ⟨368, true, (127423/1000000)⟩, ⟨567, true, (250847/1000000)⟩, ⟨157, true, (368241/1000000)⟩, ⟨279, false, (647003/1000000)⟩, ⟨127, false, (313557/500000)⟩, ⟨57, true, (335507/1000000)⟩, ⟨16, true, (138599/1000000)⟩, ⟨689, true, (232987/1000000)⟩, ⟨679, true, (94183/500000)⟩, ⟨267, true, (94843/500000)⟩, ⟨236, true, (246173/1000000)⟩, ⟨569, true, (253049/1000000)⟩, ⟨123, true, (114297/250000)⟩, ⟨469, true, (265031/1000000)⟩, ⟨589, true, (8503/15625)⟩, ⟨359, true, (124571/200000)⟩, ⟨39, true, (518151/1000000)⟩, ⟨178, true, (132841/1000000)⟩, ⟨278, true, (235679/1000000)⟩, ⟨379, true, (220947/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 44, 45, 47, 49, 50, 51, 53, 55, 56, 58, 59, 60, 63, 66, 69, 70, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 84, [11, 81, 87, 82, 57], ⟨139, true, (45377/250000)⟩⟩, ⟨.polynomial 112, [8, 90, 28, 95, 68], ⟨38, true, (106757/1000000)⟩⟩, ⟨.polynomial 126, [96, 53, 18, 88, 20], ⟨138, true, (48721/250000)⟩⟩, ⟨.polynomial 19, [97, 83, 17, 89, 21], ⟨389, true, (104851/500000)⟩⟩, ⟨.polynomial 113, [93, 12, 38, 87, 63], ⟨358, true, (125641/1000000)⟩⟩, ⟨.polynomial 140, [87, 46, 53, 86, 60], ⟨189, true, (173299/1000000)⟩⟩, ⟨.polynomial 135, [87, 107, 96, 32, 97, 102, 79], ⟨126, true, (107237/1000000)⟩⟩, ⟨.polynomial 25, [94, 31, 88, 35, 6, 103, 82], ⟨369, true, (9399/50000)⟩⟩]
def state70 : List Endpoint := [⟨369, true, (9399/50000)⟩, ⟨126, true, (107237/1000000)⟩, ⟨189, true, (173299/1000000)⟩, ⟨358, true, (125641/1000000)⟩, ⟨389, true, (104851/500000)⟩, ⟨138, true, (48721/250000)⟩, ⟨38, true, (106757/1000000)⟩, ⟨139, true, (45377/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 114, [28, 48, 19, 107, 54, 104, 73], ⟨36, true, (234299/1000000)⟩⟩, ⟨.polynomial 86, [15, 49, 94, 108, 102, 105, 74], ⟨46, true, (148443/1000000)⟩⟩, ⟨.polynomial 28, [98, 29, 96, 16, 5, 102, 82], ⟨578, true, (36203/250000)⟩⟩, ⟨.polynomial 29, [99, 28, 64, 17, 60, 103, 83], ⟨579, true, (31691/100000)⟩⟩, ⟨.polynomial 30, [63, 33, 98, 105, 9, 104, 79], ⟨137, true, (265303/1000000)⟩⟩, ⟨.polynomial 31, [99, 30, 93, 34, 9, 105, 80], ⟨379, true, (224307/1000000)⟩⟩, ⟨.polynomial 115, [111, 66, 97, 47, 39, 106, 90], ⟨257, true, (15541/62500)⟩⟩, ⟨.polynomial 89, [111, 29, 23, 113, 40, 105, 79], ⟨68, true, (236981/1000000)⟩⟩]
def state71 : List Endpoint := [⟨68, true, (236981/1000000)⟩, ⟨257, true, (15541/62500)⟩, ⟨379, true, (224307/1000000)⟩, ⟨137, true, (265303/1000000)⟩, ⟨579, true, (31691/100000)⟩, ⟨578, true, (36203/250000)⟩, ⟨46, true, (148443/1000000)⟩, ⟨36, true, (234299/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 34, [29, 106, 103, 33, 28, 107, 85], ⟨146, true, (55727/250000)⟩⟩, ⟨.polynomial 38, [118, 104, 113, 63, 116, 28, 95], ⟨256, true, (48191/250000)⟩⟩, ⟨.polynomial 92, [103, 104, 27, 106, 101, 5, 74], ⟨347, true, (118809/1000000)⟩⟩, ⟨.polynomial 136, [47, 100, 68, 59, 43, 106, 96], ⟨156, true, (9517/40000)⟩⟩, ⟨.polynomial 93, [109, 13, 39, 107, 114, 3, 92], ⟨168, true, (26731/200000)⟩⟩, ⟨.polynomial 137, [121, 63, 44, 111, 54, 102, 59], ⟨69, true, (107497/1000000)⟩⟩, ⟨.polynomial 44, [50, 102, 46, 108, 72, 11, 83], ⟨78, true, (48399/200000)⟩⟩, ⟨.polynomial 45, [44, 74, 116, 109, 69, 55, 86], ⟨278, true, (120437/500000)⟩⟩]
def state72 : List Endpoint := [⟨278, true, (120437/500000)⟩, ⟨78, true, (48399/200000)⟩, ⟨69, true, (107497/1000000)⟩, ⟨168, true, (26731/200000)⟩, ⟨156, true, (9517/40000)⟩, ⟨347, true, (118809/1000000)⟩, ⟨256, true, (48191/250000)⟩, ⟨146, true, (55727/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 46, [35, 104, 106, 110, 23, 13, 85], ⟨178, true, (135491/1000000)⟩⟩, ⟨.polynomial 117, [35, 105, 70, 111, 17, 14, 86], ⟨678, true, (66971/500000)⟩⟩, ⟨.polynomial 48, [54, 106, 114, 48, 65, 22, 80], ⟨37, true, (55849/200000)⟩⟩, ⟨.polynomial 127, [0, 66, 115], ⟨35, true, (88469/125000)⟩⟩, ⟨.polynomial 94, [19, 6, 20], ⟨39, true, (33111/62500)⟩⟩, ⟨.polynomial 95, [19, 7, 76], ⟨49, true, (520971/1000000)⟩⟩, ⟨.polynomial 50, [35, 7, 62], ⟨48, true, (518403/1000000)⟩⟩, ⟨.polynomial 96, [127, 71, 11], ⟨15, true, (117381/250000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (117381/250000)⟩, ⟨48, true, (518403/1000000)⟩, ⟨49, true, (520971/1000000)⟩, ⟨39, true, (33111/62500)⟩, ⟨35, true, (88469/125000)⟩, ⟨37, true, (55849/200000)⟩, ⟨678, true, (66971/500000)⟩, ⟨178, true, (135491/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨15, true, (117381/250000)⟩, ⟨48, true, (518403/1000000)⟩, ⟨49, true, (520971/1000000)⟩, ⟨39, true, (33111/62500)⟩, ⟨35, true, (88469/125000)⟩, ⟨37, true, (55849/200000)⟩, ⟨678, true, (66971/500000)⟩, ⟨178, true, (135491/1000000)⟩, ⟨278, true, (120437/500000)⟩, ⟨78, true, (48399/200000)⟩, ⟨69, true, (107497/1000000)⟩, ⟨168, true, (26731/200000)⟩, ⟨156, true, (9517/40000)⟩, ⟨347, true, (118809/1000000)⟩, ⟨256, true, (48191/250000)⟩, ⟨68, true, (236981/1000000)⟩, ⟨257, true, (15541/62500)⟩, ⟨379, true, (224307/1000000)⟩, ⟨137, true, (265303/1000000)⟩, ⟨579, true, (31691/100000)⟩, ⟨578, true, (36203/250000)⟩, ⟨46, true, (148443/1000000)⟩, ⟨36, true, (234299/1000000)⟩, ⟨369, true, (9399/50000)⟩, ⟨126, true, (107237/1000000)⟩, ⟨189, true, (173299/1000000)⟩, ⟨389, true, (104851/500000)⟩, ⟨38, true, (106757/1000000)⟩, ⟨139, true, (45377/250000)⟩, ⟨149, true, (28163/250000)⟩, ⟨479, true, (49267/200000)⟩, ⟨467, true, (70893/500000)⟩, ⟨147, true, (136079/500000)⟩, ⟨345, true, (31903/250000)⟩, ⟨245, true, (54251/200000)⟩, ⟨28, true, (108979/1000000)⟩, ⟨356, true, (538731/1000000)⟩, ⟨289, true, (9314/15625)⟩, ⟨279, true, (117763/250000)⟩, ⟨249, true, (78587/125000)⟩, ⟨278, false, (76401/250000)⟩, ⟨248, true, (469477/1000000)⟩, ⟨367, true, (48721/250000)⟩, ⟨237, true, (252193/1000000)⟩, ⟨167, true, (133701/1000000)⟩, ⟨478, true, (70399/500000)⟩, ⟨27, true, (15451/125000)⟩, ⟨567, true, (250847/1000000)⟩, ⟨157, true, (368241/1000000)⟩, ⟨279, false, (647003/1000000)⟩, ⟨127, false, (313557/500000)⟩, ⟨57, true, (335507/1000000)⟩, ⟨16, true, (138599/1000000)⟩, ⟨267, true, (94843/500000)⟩, ⟨236, true, (246173/1000000)⟩, ⟨569, true, (253049/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨148, false, (8048935321327/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 42, 46, 47, 49, 50, 51, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 75, 76, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 51, [97, 10, 55], ⟨59, true, (226773/500000)⟩⟩, ⟨.polynomial 118, [52, 10, 21], ⟨58, true, (361157/500000)⟩⟩, ⟨.polynomial 52, [45, 95, 15], ⟨234, true, (232001/500000)⟩⟩, ⟨.polynomial 53, [46, 19, 92], ⟨235, true, (593849/1000000)⟩⟩, ⟨.polynomial 54, [58, 95, 27], ⟨239, true, (527153/1000000)⟩⟩, ⟨.polynomial 98, [99, 46, 67], ⟨128, true, (102249/200000)⟩⟩, ⟨.polynomial 128, [20, 30, 18], ⟨125, true, (268963/500000)⟩⟩, ⟨.polynomial 100, [23, 15, 27], ⟨258, true, (317171/500000)⟩⟩]
def state74 : List Endpoint := [⟨258, true, (317171/500000)⟩, ⟨125, true, (268963/500000)⟩, ⟨128, true, (102249/200000)⟩, ⟨239, true, (527153/1000000)⟩, ⟨235, true, (593849/1000000)⟩, ⟨234, true, (232001/500000)⟩, ⟨58, true, (361157/500000)⟩, ⟨59, true, (226773/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 138, [32, 61, 52], ⟨127, true, (13457/31250)⟩⟩, ⟨.polynomial 129, [59, 49, 16], ⟨128, false, (797227/1000000)⟩⟩, ⟨.polynomial 130, [50, 59, 91], ⟨289, false, (859607/1000000)⟩⟩, ⟨.polynomial 102, [24, 28, 41], ⟨349, true, (589451/1000000)⟩⟩, ⟨.polynomial 59, [101, 29, 31], ⟨359, true, (634217/1000000)⟩⟩, ⟨.polynomial 60, [45, 58, 20], ⟨148, true, (548447/1000000)⟩⟩, ⟨.polynomial 103, [45, 59, 20], ⟨468, true, (208263/500000)⟩⟩, ⟨.polynomial 61, [60, 45, 96], ⟨489, true, (480133/1000000)⟩⟩]
def state75 : List Endpoint := [⟨489, true, (480133/1000000)⟩, ⟨468, true, (208263/500000)⟩, ⟨148, true, (548447/1000000)⟩, ⟨359, true, (634217/1000000)⟩, ⟨349, true, (589451/1000000)⟩, ⟨289, false, (859607/1000000)⟩, ⟨128, false, (797227/1000000)⟩, ⟨127, true, (13457/31250)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 104, [64, 36, 23], ⟨158, true, (20267/31250)⟩⟩, ⟨.polynomial 62, [64, 37, 23], ⟨568, true, (529601/1000000)⟩⟩, ⟨.polynomial 63, [38, 37, 99], ⟨589, true, (277361/500000)⟩⟩, ⟨.polynomial 105, [16], ⟨123, true, (232001/500000)⟩⟩, ⟨.polynomial 106, [20], ⟨13, true, (117381/250000)⟩⟩, ⟨.polynomial 139, [54], ⟨135, false, (218097/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [102, 111, 73, 27, 118, 50, 105], ⟨179, true, (126879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [102, 111, 75, 45, 25, 11, 52], ⟨469, true, (270317/1000000)⟩⟩]
def state76 : List Endpoint := [⟨469, true, (270317/1000000)⟩, ⟨179, true, (126879/1000000)⟩, ⟨135, false, (218097/250000)⟩, ⟨13, true, (117381/250000)⟩, ⟨123, true, (232001/500000)⟩, ⟨589, true, (277361/500000)⟩, ⟨568, true, (529601/1000000)⟩, ⟨158, true, (20267/31250)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [103, 112, 76, 46, 23, 11, 107], ⟨569, true, (257461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [101, 37, 77, 122, 128, 21, 5], ⟨236, true, (250457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [102, 38, 78, 123, 128, 60, 120], ⟨246, true, (135847/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [103, 39, 79, 124, 73, 43, 18], ⟨267, true, (19313/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [104, 40, 80, 125, 63, 20, 22], ⟨268, true, (27599/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [100, 117, 53, 3, 67, 46, 6], ⟨679, true, (191207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [101, 118, 54, 4, 67, 56, 55], ⟨689, true, (23879/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [101, 54, 122, 5, 131, 10, 127], ⟨16, true, (139503/1000000)⟩⟩]
def state77 : List Endpoint := [⟨16, true, (139503/1000000)⟩, ⟨689, true, (23879/100000)⟩, ⟨679, true, (191207/1000000)⟩, ⟨268, true, (27599/100000)⟩, ⟨267, true, (19313/100000)⟩, ⟨246, true, (135847/500000)⟩, ⟨236, true, (250457/1000000)⟩, ⟨569, true, (257461/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨16, true, (139503/1000000)⟩, ⟨689, true, (23879/100000)⟩, ⟨679, true, (191207/1000000)⟩, ⟨268, true, (27599/100000)⟩, ⟨267, true, (19313/100000)⟩, ⟨246, true, (135847/500000)⟩, ⟨236, true, (250457/1000000)⟩, ⟨569, true, (257461/1000000)⟩, ⟨469, true, (270317/1000000)⟩, ⟨135, false, (218097/250000)⟩, ⟨123, true, (232001/500000)⟩, ⟨589, true, (277361/500000)⟩, ⟨568, true, (529601/1000000)⟩, ⟨158, true, (20267/31250)⟩, ⟨489, true, (480133/1000000)⟩, ⟨468, true, (208263/500000)⟩, ⟨148, true, (548447/1000000)⟩, ⟨359, true, (634217/1000000)⟩, ⟨289, false, (859607/1000000)⟩, ⟨128, false, (797227/1000000)⟩, ⟨258, true, (317171/500000)⟩, ⟨125, true, (268963/500000)⟩, ⟨239, true, (527153/1000000)⟩, ⟨234, true, (232001/500000)⟩, ⟨58, true, (361157/500000)⟩, ⟨48, true, (518403/1000000)⟩, ⟨39, true, (33111/62500)⟩, ⟨35, true, (88469/125000)⟩, ⟨678, true, (66971/500000)⟩, ⟨178, true, (135491/1000000)⟩, ⟨278, true, (120437/500000)⟩, ⟨78, true, (48399/200000)⟩, ⟨69, true, (107497/1000000)⟩, ⟨168, true, (26731/200000)⟩, ⟨156, true, (9517/40000)⟩, ⟨347, true, (118809/1000000)⟩, ⟨256, true, (48191/250000)⟩, ⟨68, true, (236981/1000000)⟩, ⟨257, true, (15541/62500)⟩, ⟨379, true, (224307/1000000)⟩, ⟨137, true, (265303/1000000)⟩, ⟨579, true, (31691/100000)⟩, ⟨578, true, (36203/250000)⟩, ⟨46, true, (148443/1000000)⟩, ⟨369, true, (9399/50000)⟩, ⟨126, true, (107237/1000000)⟩, ⟨389, true, (104851/500000)⟩, ⟨38, true, (106757/1000000)⟩, ⟨139, true, (45377/250000)⟩, ⟨356, true, (538731/1000000)⟩, ⟨249, true, (78587/125000)⟩, ⟨367, true, (48721/250000)⟩, ⟨478, true, (70399/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (1854214230378077/3150050000000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 29, 30, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 68, 71, 74, 77, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [64, 52, 30, 89, 98, 25], ⟨47, true, (68511/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [65, 53, 31, 90, 98, 95, 25], ⟨57, true, (339339/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [66, 54, 32, 91, 97, 45, 39], ⟨67, true, (71291/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [67, 55, 33, 92, 68, 22], ⟨127, false, (624413/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [68, 56, 34, 93, 67, 22], ⟨279, false, (128959/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [69, 57, 35, 94, 95, 21], ⟨147, true, (272871/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [70, 58, 36, 95, 11, 21], ⟨467, true, (142733/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [71, 59, 37, 96, 57, 21], ⟨479, true, (246887/1000000)⟩⟩]
def state78 : List Endpoint := [⟨479, true, (246887/1000000)⟩, ⟨467, true, (142733/1000000)⟩, ⟨147, true, (272871/1000000)⟩, ⟨279, false, (128959/200000)⟩, ⟨127, false, (624413/1000000)⟩, ⟨67, true, (71291/500000)⟩, ⟨57, true, (339339/1000000)⟩, ⟨47, true, (68511/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [72, 60, 38, 97, 29, 90, 21], ⟨157, true, (46677/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [73, 61, 39, 98, 45, 90, 21], ⟨567, true, (126873/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 18, 97, 15, 101, 96, 56], ⟨368, true, (5167/40000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [71, 4, 62, 46, 110, 109, 106], ⟨27, true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 3, 52, 97, 98, 92, 28], ⟨478, true, (8847/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [72, 54, 52, 98, 97, 47, 91], ⟨167, true, (136171/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [71, 91, 6, 1, 37, 105, 36], ⟨237, true, (256019/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 92, 56, 57, 42, 62, 41], ⟨37, true, (70067/250000)⟩⟩]
def state79 : List Endpoint := [⟨37, true, (70067/250000)⟩, ⟨237, true, (256019/1000000)⟩, ⟨167, true, (136171/1000000)⟩, ⟨478, true, (8847/62500)⟩, ⟨27, true, (124373/1000000)⟩, ⟨368, true, (5167/40000)⟩, ⟨567, true, (126873/500000)⟩, ⟨157, true, (46677/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 93, 57, 58, 65, 5, 60], ⟨367, true, (991/5000)⟩⟩, ⟨.polynomial 131, [1, 16, 52], ⟨34, true, (536099/1000000)⟩⟩, ⟨.polynomial 121, [2, 16, 103], ⟨35, true, (712607/1000000)⟩⟩, ⟨.polynomial 107, [18, 50, 6], ⟨48, true, (520569/1000000)⟩⟩, ⟨.polynomial 132, [113, 20, 54], ⟨15, true, (117607/250000)⟩⟩, ⟨.polynomial 66, [19, 52, 63], ⟨58, true, (363073/500000)⟩⟩, ⟨.polynomial 67, [115, 54, 29], ⟨59, true, (228979/500000)⟩⟩, ⟨.polynomial 133, [23, 20, 9], ⟨17, true, (26141/62500)⟩⟩]
def state80 : List Endpoint := [⟨17, true, (26141/62500)⟩, ⟨59, true, (228979/500000)⟩, ⟨58, true, (363073/500000)⟩, ⟨15, true, (117607/250000)⟩, ⟨48, true, (520569/1000000)⟩, ⟨35, true, (712607/1000000)⟩, ⟨34, true, (536099/1000000)⟩, ⟨367, true, (991/5000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 108, [61, 56, 25], ⟨89, true, (145817/250000)⟩⟩, ⟨.polynomial 68, [10, 114, 60], ⟨234, true, (116957/250000)⟩⟩, ⟨.polynomial 109, [11, 64, 111], ⟨235, true, (23907/40000)⟩⟩, ⟨.polynomial 2, [116, 57, 14], ⟨248, true, (237713/500000)⟩⟩, ⟨.polynomial 2, [92, 117, 15], ⟨278, false, (6097/20000)⟩⟩, ⟨.polynomial 69, [34, 116, 37], ⟨249, true, (635011/1000000)⟩⟩, ⟨.polynomial 123, [75, 33, 63], ⟨128, true, (258441/500000)⟩⟩, ⟨.polynomial 71, [35, 118, 33], ⟨279, true, (477337/1000000)⟩⟩]
def state81 : List Endpoint := [⟨279, true, (477337/1000000)⟩, ⟨128, true, (258441/500000)⟩, ⟨249, true, (635011/1000000)⟩, ⟨278, false, (6097/20000)⟩, ⟨248, true, (237713/500000)⟩, ⟨235, true, (23907/40000)⟩, ⟨234, true, (116957/250000)⟩, ⟨89, true, (145817/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨279, true, (477337/1000000)⟩, ⟨128, true, (258441/500000)⟩, ⟨249, true, (635011/1000000)⟩, ⟨278, false, (6097/20000)⟩, ⟨248, true, (237713/500000)⟩, ⟨235, true, (23907/40000)⟩, ⟨234, true, (116957/250000)⟩, ⟨89, true, (145817/250000)⟩, ⟨17, true, (26141/62500)⟩, ⟨59, true, (228979/500000)⟩, ⟨58, true, (363073/500000)⟩, ⟨15, true, (117607/250000)⟩, ⟨48, true, (520569/1000000)⟩, ⟨35, true, (712607/1000000)⟩, ⟨34, true, (536099/1000000)⟩, ⟨367, true, (991/5000)⟩, ⟨237, true, (256019/1000000)⟩, ⟨167, true, (136171/1000000)⟩, ⟨478, true, (8847/62500)⟩, ⟨27, true, (124373/1000000)⟩, ⟨368, true, (5167/40000)⟩, ⟨567, true, (126873/500000)⟩, ⟨157, true, (46677/125000)⟩, ⟨467, true, (142733/1000000)⟩, ⟨147, true, (272871/1000000)⟩, ⟨279, false, (128959/200000)⟩, ⟨127, false, (624413/1000000)⟩, ⟨57, true, (339339/1000000)⟩, ⟨16, true, (139503/1000000)⟩, ⟨689, true, (23879/100000)⟩, ⟨679, true, (191207/1000000)⟩, ⟨268, true, (27599/100000)⟩, ⟨267, true, (19313/100000)⟩, ⟨246, true, (135847/500000)⟩, ⟨236, true, (250457/1000000)⟩, ⟨569, true, (257461/1000000)⟩, ⟨469, true, (270317/1000000)⟩, ⟨135, false, (218097/250000)⟩, ⟨123, true, (232001/500000)⟩, ⟨589, true, (277361/500000)⟩, ⟨359, true, (634217/1000000)⟩, ⟨258, true, (317171/500000)⟩, ⟨39, true, (33111/62500)⟩, ⟨678, true, (66971/500000)⟩, ⟨178, true, (135491/1000000)⟩, ⟨278, true, (120437/500000)⟩, ⟨347, true, (118809/1000000)⟩, ⟨379, true, (224307/1000000)⟩, ⟨137, true, (265303/1000000)⟩, ⟨578, true, (36203/250000)⟩, ⟨139, true, (45377/250000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 49, 52, 58, 60, 61, 62, 67, 71, 72, 74, 80, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 3, [31, 84, 29], ⟨289, true, (30389/50000)⟩⟩, ⟨.polynomial 124, [47, 49, 25], ⟨134, true, (656983/1000000)⟩⟩, ⟨.polynomial 72, [48, 17, 25], ⟨346, true, (229871/500000)⟩⟩, ⟨.polynomial 73, [85, 51, 25], ⟨135, true, (731719/1000000)⟩⟩, ⟨.polynomial 74, [86, 19, 25], ⟨356, true, (272473/500000)⟩⟩, ⟨.polynomial 5, [29, 23, 49], ⟨148, true, (274957/500000)⟩⟩, ⟨.polynomial 75, [29, 24, 49], ⟨468, true, (418227/1000000)⟩⟩, ⟨.polynomial 6, [29, 56, 51], ⟨158, true, (653719/1000000)⟩⟩]
def state82 : List Endpoint := [⟨158, true, (653719/1000000)⟩, ⟨468, true, (418227/1000000)⟩, ⟨148, true, (274957/500000)⟩, ⟨356, true, (272473/500000)⟩, ⟨135, true, (731719/1000000)⟩, ⟨346, true, (229871/500000)⟩, ⟨134, true, (656983/1000000)⟩, ⟨289, true, (30389/50000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 77, [29, 57, 51], ⟨568, true, (213/400)⟩⟩, ⟨.polynomial 110, [105, 13, 104, 97, 75], ⟨28, true, (54987/500000)⟩⟩, ⟨.polynomial 125, [105, 87, 101, 14, 80], ⟨245, true, (137171/500000)⟩⟩, ⟨.polynomial 111, [106, 29, 23, 97, 72], ⟨47, true, (2753/20000)⟩⟩, ⟨.polynomial 134, [26, 89, 103, 95, 82], ⟨345, true, (32321/250000)⟩⟩, ⟨.polynomial 79, [100, 31, 99, 7, 74], ⟨147, true, (137039/500000)⟩⟩, ⟨.polynomial 80, [47, 32, 100, 7, 75], ⟨467, true, (71703/500000)⟩⟩, ⟨.polynomial 82, [13, 91, 65, 94, 52], ⟨149, true, (5727/50000)⟩⟩]
def state83 : List Endpoint := [⟨149, true, (5727/50000)⟩, ⟨467, true, (71703/500000)⟩, ⟨147, true, (137039/500000)⟩, ⟨345, true, (32321/250000)⟩, ⟨47, true, (2753/20000)⟩, ⟨245, true, (137171/500000)⟩, ⟨28, true, (54987/500000)⟩, ⟨568, true, (213/400)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 84, [12, 91, 97, 92, 70], ⟨139, true, (183809/1000000)⟩⟩, ⟨.polynomial 141, [103, 91, 17, 35, 20], ⟨479, true, (125007/500000)⟩⟩, ⟨.polynomial 112, [8, 101, 30, 106, 79], ⟨38, true, (108713/1000000)⟩⟩, ⟨.polynomial 126, [107, 63, 20, 99, 22], ⟨138, true, (99509/500000)⟩⟩, ⟨.polynomial 19, [108, 94, 19, 100, 23], ⟨389, true, (42757/200000)⟩⟩, ⟨.polynomial 113, [104, 12, 41, 98, 76], ⟨358, true, (63811/500000)⟩⟩, ⟨.polynomial 140, [98, 51, 61, 97, 74], ⟨189, true, (176941/1000000)⟩⟩, ⟨.polynomial 135, [98, 117, 107, 34, 108, 113, 90], ⟨126, true, (1353/12500)⟩⟩]
def state84 : List Endpoint := [⟨126, true, (1353/12500)⟩, ⟨189, true, (176941/1000000)⟩, ⟨358, true, (63811/500000)⟩, ⟨389, true, (42757/200000)⟩, ⟨138, true, (99509/500000)⟩, ⟨38, true, (108713/1000000)⟩, ⟨479, true, (125007/500000)⟩, ⟨139, true, (183809/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 25, [105, 33, 99, 37, 7, 114, 93], ⟨369, true, (95423/500000)⟩⟩, ⟨.polynomial 114, [30, 53, 21, 117, 63, 115, 84], ⟨36, true, (9547/40000)⟩⟩, ⟨.polynomial 86, [15, 54, 105, 118, 113, 116, 85], ⟨46, true, (18659/125000)⟩⟩, ⟨.polynomial 142, [19, 119, 28, 117, 68, 55, 86], ⟨68, true, (242083/1000000)⟩⟩, ⟨.polynomial 28, [110, 32, 108, 17, 6, 114, 94], ⟨578, true, (146653/1000000)⟩⟩, ⟨.polynomial 29, [111, 31, 76, 18, 69, 115, 95], ⟨579, true, (80687/250000)⟩⟩, ⟨.polynomial 30, [74, 36, 110, 117, 10, 116, 91], ⟨137, true, (67401/250000)⟩⟩, ⟨.polynomial 31, [111, 33, 105, 37, 10, 117, 92], ⟨379, true, (227003/1000000)⟩⟩]
def state85 : List Endpoint := [⟨379, true, (227003/1000000)⟩, ⟨137, true, (67401/250000)⟩, ⟨579, true, (80687/250000)⟩, ⟨578, true, (146653/1000000)⟩, ⟨68, true, (242083/1000000)⟩, ⟨46, true, (18659/125000)⟩, ⟨36, true, (9547/40000)⟩, ⟨369, true, (95423/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 115, [123, 77, 109, 51, 42, 118, 102], ⟨257, true, (5071/20000)⟩⟩, ⟨.polynomial 34, [31, 117, 114, 35, 30, 118, 96], ⟨146, true, (225707/1000000)⟩⟩, ⟨.polynomial 38, [128, 115, 124, 72, 126, 30, 106], ⟨256, true, (97589/500000)⟩⟩, ⟨.polynomial 92, [114, 115, 29, 117, 112, 4, 88], ⟨347, true, (59979/500000)⟩⟩, ⟨.polynomial 136, [49, 111, 76, 64, 45, 117, 107], ⟨156, true, (60657/250000)⟩⟩, ⟨.polynomial 93, [120, 13, 41, 118, 125, 3, 103], ⟨168, true, (33821/250000)⟩⟩, ⟨.polynomial 137, [131, 68, 46, 122, 57, 113, 64], ⟨69, true, (109297/1000000)⟩⟩, ⟨.polynomial 44, [52, 113, 48, 119, 81, 10, 95], ⟨78, true, (247753/1000000)⟩⟩]
def state86 : List Endpoint := [⟨78, true, (247753/1000000)⟩, ⟨69, true, (109297/1000000)⟩, ⟨168, true, (33821/250000)⟩, ⟨156, true, (60657/250000)⟩, ⟨347, true, (59979/500000)⟩, ⟨256, true, (97589/500000)⟩, ⟨146, true, (225707/1000000)⟩, ⟨257, true, (5071/20000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨78, true, (247753/1000000)⟩, ⟨69, true, (109297/1000000)⟩, ⟨168, true, (33821/250000)⟩, ⟨156, true, (60657/250000)⟩, ⟨347, true, (59979/500000)⟩, ⟨256, true, (97589/500000)⟩, ⟨257, true, (5071/20000)⟩, ⟨379, true, (227003/1000000)⟩, ⟨137, true, (67401/250000)⟩, ⟨579, true, (80687/250000)⟩, ⟨578, true, (146653/1000000)⟩, ⟨68, true, (242083/1000000)⟩, ⟨46, true, (18659/125000)⟩, ⟨36, true, (9547/40000)⟩, ⟨369, true, (95423/500000)⟩, ⟨126, true, (1353/12500)⟩, ⟨189, true, (176941/1000000)⟩, ⟨389, true, (42757/200000)⟩, ⟨38, true, (108713/1000000)⟩, ⟨479, true, (125007/500000)⟩, ⟨139, true, (183809/1000000)⟩, ⟨149, true, (5727/50000)⟩, ⟨467, true, (71703/500000)⟩, ⟨147, true, (137039/500000)⟩, ⟨345, true, (32321/250000)⟩, ⟨47, true, (2753/20000)⟩, ⟨245, true, (137171/500000)⟩, ⟨28, true, (54987/500000)⟩, ⟨356, true, (272473/500000)⟩, ⟨135, true, (731719/1000000)⟩, ⟨289, true, (30389/50000)⟩, ⟨279, true, (477337/1000000)⟩, ⟨278, false, (6097/20000)⟩, ⟨234, true, (116957/250000)⟩, ⟨89, true, (145817/250000)⟩, ⟨35, true, (712607/1000000)⟩, ⟨367, true, (991/5000)⟩, ⟨237, true, (256019/1000000)⟩, ⟨167, true, (136171/1000000)⟩, ⟨478, true, (8847/62500)⟩, ⟨27, true, (124373/1000000)⟩, ⟨567, true, (126873/500000)⟩, ⟨157, true, (46677/125000)⟩, ⟨279, false, (128959/200000)⟩, ⟨127, false, (624413/1000000)⟩, ⟨57, true, (339339/1000000)⟩, ⟨16, true, (139503/1000000)⟩, ⟨268, true, (27599/100000)⟩, ⟨267, true, (19313/100000)⟩, ⟨236, true, (250457/1000000)⟩, ⟨569, true, (257461/1000000)⟩, ⟨469, true, (270317/1000000)⟩, ⟨123, true, (232001/500000)⟩, ⟨178, true, (135491/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 39, 40, 43, 46, 47, 53, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 68, 71, 72, 74, 75, 76, 78, 84, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 45, [33, 53, 89, 82, 52, 39, 60], ⟨278, true, (122501/500000)⟩⟩, ⟨.polynomial 46, [30, 77, 79, 83, 21, 11, 59], ⟨178, true, (68829/500000)⟩⟩, ⟨.polynomial 117, [30, 78, 52, 84, 16, 12, 60], ⟨678, true, (136273/1000000)⟩⟩, ⟨.polynomial 48, [38, 79, 87, 37, 48, 20, 57], ⟨37, true, (285943/1000000)⟩⟩, ⟨.polynomial 127, [0, 49, 88], ⟨35, true, (359141/500000)⟩⟩, ⟨.polynomial 94, [18, 6, 19], ⟨39, true, (269409/500000)⟩⟩, ⟨.polynomial 95, [18, 7, 57], ⟨49, true, (264443/500000)⟩⟩, ⟨.polynomial 50, [32, 7, 46], ⟨48, true, (105391/200000)⟩⟩]
def state87 : List Endpoint := [⟨48, true, (105391/200000)⟩, ⟨49, true, (264443/500000)⟩, ⟨39, true, (269409/500000)⟩, ⟨35, true, (359141/500000)⟩, ⟨37, true, (285943/1000000)⟩, ⟨678, true, (136273/1000000)⟩, ⟨178, true, (68829/500000)⟩, ⟨278, true, (122501/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 96, [100, 54, 11], ⟨15, true, (475131/1000000)⟩⟩, ⟨.polynomial 51, [101, 10, 59], ⟨59, true, (229879/500000)⟩⟩, ⟨.polynomial 118, [55, 10, 20], ⟨58, true, (146749/200000)⟩⟩, ⟨.polynomial 52, [48, 99, 15], ⟨234, true, (468977/1000000)⟩⟩, ⟨.polynomial 53, [49, 18, 96], ⟨235, true, (602569/1000000)⟩⟩, ⟨.polynomial 54, [62, 99, 27], ⟨239, true, (534303/1000000)⟩⟩, ⟨.polynomial 128, [19, 29, 17], ⟨125, true, (273023/500000)⟩⟩, ⟨.polynomial 100, [21, 14, 25], ⟨258, true, (129041/200000)⟩⟩]
def state88 : List Endpoint := [⟨258, true, (129041/200000)⟩, ⟨125, true, (273023/500000)⟩, ⟨239, true, (534303/1000000)⟩, ⟨235, true, (602569/1000000)⟩, ⟨234, true, (468977/1000000)⟩, ⟨58, true, (146749/200000)⟩, ⟨59, true, (229879/500000)⟩, ⟨15, true, (475131/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 138, [31, 64, 54], ⟨127, true, (437541/1000000)⟩⟩, ⟨.polynomial 143, [32, 64, 19], ⟨128, true, (259757/500000)⟩⟩, ⟨.polynomial 129, [62, 50, 16], ⟨128, false, (158321/200000)⟩⟩, ⟨.polynomial 130, [51, 62, 95], ⟨289, false, (171329/200000)⟩⟩, ⟨.polynomial 102, [24, 27, 39], ⟨349, true, (23879/40000)⟩⟩, ⟨.polynomial 59, [105, 28, 30], ⟨359, true, (642751/1000000)⟩⟩, ⟨.polynomial 60, [45, 61, 20], ⟨148, true, (69161/125000)⟩⟩, ⟨.polynomial 103, [45, 62, 20], ⟨468, true, (421231/1000000)⟩⟩]
def state89 : List Endpoint := [⟨468, true, (421231/1000000)⟩, ⟨148, true, (69161/125000)⟩, ⟨359, true, (642751/1000000)⟩, ⟨349, true, (23879/40000)⟩, ⟨289, false, (171329/200000)⟩, ⟨128, false, (158321/200000)⟩, ⟨128, true, (259757/500000)⟩, ⟨127, true, (437541/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 104, [66, 34, 22], ⟨158, true, (657727/1000000)⟩⟩, ⟨.polynomial 62, [66, 35, 22], ⟨568, true, (16771/31250)⟩⟩, ⟨.polynomial 63, [36, 35, 102], ⟨589, true, (562401/1000000)⟩⟩, ⟨.polynomial 105, [15], ⟨123, true, (468977/1000000)⟩⟩, ⟨.polynomial 106, [19], ⟨13, true, (475131/1000000)⟩⟩, ⟨.polynomial 139, [53], ⟨135, false, (217679/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [105, 114, 75, 26, 121, 50, 108], ⟨179, true, (128157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [105, 114, 77, 44, 24, 10, 52], ⟨469, true, (274899/1000000)⟩⟩]
def state90 : List Endpoint := [⟨469, true, (274899/1000000)⟩, ⟨179, true, (128157/1000000)⟩, ⟨135, false, (217679/250000)⟩, ⟨13, true, (475131/1000000)⟩, ⟨123, true, (468977/1000000)⟩, ⟨589, true, (562401/1000000)⟩, ⟨568, true, (16771/31250)⟩, ⟨158, true, (657727/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [106, 115, 78, 45, 22, 10, 110], ⟨569, true, (130441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [104, 36, 79, 125, 131, 20, 5], ⟨236, true, (253687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [105, 37, 80, 126, 131, 60, 123], ⟨246, true, (68117/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [106, 38, 81, 127, 75, 41, 18], ⟨267, true, (97903/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [107, 39, 82, 128, 63, 20, 18], ⟨268, true, (56163/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [103, 120, 52, 3, 68, 44, 6], ⟨679, true, (193571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [104, 121, 53, 4, 68, 55, 54], ⟨689, true, (243693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [104, 53, 125, 5, 134, 10, 130], ⟨16, true, (35049/250000)⟩⟩]
def state91 : List Endpoint := [⟨16, true, (35049/250000)⟩, ⟨689, true, (243693/1000000)⟩, ⟨679, true, (193571/1000000)⟩, ⟨268, true, (56163/200000)⟩, ⟨267, true, (97903/500000)⟩, ⟨246, true, (68117/250000)⟩, ⟨236, true, (253687/1000000)⟩, ⟨569, true, (130441/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨16, true, (35049/250000)⟩, ⟨689, true, (243693/1000000)⟩, ⟨679, true, (193571/1000000)⟩, ⟨268, true, (56163/200000)⟩, ⟨267, true, (97903/500000)⟩, ⟨246, true, (68117/250000)⟩, ⟨236, true, (253687/1000000)⟩, ⟨569, true, (130441/500000)⟩, ⟨469, true, (274899/1000000)⟩, ⟨135, false, (217679/250000)⟩, ⟨123, true, (468977/1000000)⟩, ⟨589, true, (562401/1000000)⟩, ⟨568, true, (16771/31250)⟩, ⟨158, true, (657727/1000000)⟩, ⟨468, true, (421231/1000000)⟩, ⟨148, true, (69161/125000)⟩, ⟨359, true, (642751/1000000)⟩, ⟨289, false, (171329/200000)⟩, ⟨128, false, (158321/200000)⟩, ⟨258, true, (129041/200000)⟩, ⟨125, true, (273023/500000)⟩, ⟨239, true, (534303/1000000)⟩, ⟨235, true, (602569/1000000)⟩, ⟨58, true, (146749/200000)⟩, ⟨48, true, (105391/200000)⟩, ⟨39, true, (269409/500000)⟩, ⟨35, true, (359141/500000)⟩, ⟨678, true, (136273/1000000)⟩, ⟨178, true, (68829/500000)⟩, ⟨278, true, (122501/500000)⟩, ⟨78, true, (247753/1000000)⟩, ⟨69, true, (109297/1000000)⟩, ⟨168, true, (33821/250000)⟩, ⟨156, true, (60657/250000)⟩, ⟨347, true, (59979/500000)⟩, ⟨256, true, (97589/500000)⟩, ⟨257, true, (5071/20000)⟩, ⟨379, true, (227003/1000000)⟩, ⟨137, true, (67401/250000)⟩, ⟨579, true, (80687/250000)⟩, ⟨578, true, (146653/1000000)⟩, ⟨68, true, (242083/1000000)⟩, ⟨46, true, (18659/125000)⟩, ⟨369, true, (95423/500000)⟩, ⟨126, true, (1353/12500)⟩, ⟨389, true, (42757/200000)⟩, ⟨38, true, (108713/1000000)⟩, ⟨139, true, (183809/1000000)⟩, ⟨356, true, (272473/500000)⟩, ⟨367, true, (991/5000)⟩, ⟨478, true, (8847/62500)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 29, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 60, 68, 76, 79, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [60, 50, 29, 85, 94, 24], ⟨47, true, (138751/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [61, 51, 30, 86, 94, 91, 24], ⟨57, true, (68461/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [62, 52, 31, 87, 93, 44, 43], ⟨67, true, (144263/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [63, 53, 32, 88, 64, 21], ⟨127, false, (311121/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [64, 54, 33, 89, 63, 21], ⟨279, false, (643059/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [65, 55, 34, 90, 91, 20], ⟨147, true, (13733/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [66, 56, 35, 91, 11, 20], ⟨467, true, (144127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [67, 57, 36, 92, 27, 85, 20], ⟨157, true, (377583/1000000)⟩⟩]
def state92 : List Endpoint := [⟨157, true, (377583/1000000)⟩, ⟨467, true, (144127/1000000)⟩, ⟨147, true, (13733/50000)⟩, ⟨279, false, (643059/1000000)⟩, ⟨127, false, (311121/500000)⟩, ⟨67, true, (144263/1000000)⟩, ⟨57, true, (68461/200000)⟩, ⟨47, true, (138751/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [68, 58, 37, 93, 43, 85, 20], ⟨567, true, (63979/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 17, 92, 14, 96, 91, 54], ⟨368, true, (130547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [66, 3, 59, 44, 105, 104, 101], ⟨27, true, (124907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 3, 49, 92, 93, 87, 26], ⟨478, true, (71081/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [67, 51, 49, 93, 92, 45, 86], ⟨167, true, (34527/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [64, 86, 52, 53, 39, 59, 38], ⟨37, true, (143049/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [65, 87, 53, 54, 36, 101, 35], ⟨237, true, (259043/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 88, 54, 55, 63, 5, 58], ⟨367, true, (50181/250000)⟩⟩]
def state93 : List Endpoint := [⟨367, true, (50181/250000)⟩, ⟨237, true, (259043/1000000)⟩, ⟨37, true, (143049/500000)⟩, ⟨167, true, (34527/250000)⟩, ⟨478, true, (71081/500000)⟩, ⟨27, true, (124907/1000000)⟩, ⟨368, true, (130547/1000000)⟩, ⟨567, true, (63979/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 131, [2, 15, 50], ⟨34, true, (544807/1000000)⟩⟩, ⟨.polynomial 121, [3, 15, 98], ⟨35, true, (721403/1000000)⟩⟩, ⟨.polynomial 107, [17, 48, 6], ⟨48, true, (264333/500000)⟩⟩, ⟨.polynomial 132, [108, 19, 52], ⟨15, true, (29739/62500)⟩⟩, ⟨.polynomial 66, [18, 50, 60], ⟨58, true, (736711/1000000)⟩⟩, ⟨.polynomial 67, [110, 52, 28], ⟨59, true, (463179/1000000)⟩⟩, ⟨.polynomial 133, [22, 19, 9], ⟨17, true, (422567/1000000)⟩⟩, ⟨.polynomial 108, [64, 54, 24], ⟨89, true, (595073/1000000)⟩⟩]
def state94 : List Endpoint := [⟨89, true, (595073/1000000)⟩, ⟨17, true, (422567/1000000)⟩, ⟨59, true, (463179/1000000)⟩, ⟨58, true, (736711/1000000)⟩, ⟨15, true, (29739/62500)⟩, ⟨48, true, (264333/500000)⟩, ⟨35, true, (721403/1000000)⟩, ⟨34, true, (544807/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 68, [9, 109, 58], ⟨234, true, (472001/1000000)⟩⟩, ⟨.polynomial 109, [10, 61, 106], ⟨235, true, (605593/1000000)⟩⟩, ⟨.polynomial 1, [32, 109, 69], ⟨239, true, (537533/1000000)⟩⟩, ⟨.polynomial 2, [112, 56, 15], ⟨248, true, (120041/250000)⟩⟩, ⟨.polynomial 2, [88, 113, 16], ⟨278, false, (3803/12500)⟩⟩, ⟨.polynomial 69, [34, 112, 37], ⟨249, true, (640367/1000000)⟩⟩, ⟨.polynomial 70, [65, 113, 37], ⟨259, true, (27453/50000)⟩⟩, ⟨.polynomial 123, [75, 34, 63], ⟨128, true, (524339/1000000)⟩⟩]
def state95 : List Endpoint := [⟨128, true, (524339/1000000)⟩, ⟨259, true, (27453/50000)⟩, ⟨249, true, (640367/1000000)⟩, ⟨278, false, (3803/12500)⟩, ⟨248, true, (120041/250000)⟩, ⟨239, true, (537533/1000000)⟩, ⟨235, true, (605593/1000000)⟩, ⟨234, true, (472001/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 71, [36, 115, 34], ⟨279, true, (482377/1000000)⟩⟩, ⟨.polynomial 3, [36, 116, 34], ⟨289, true, (154377/250000)⟩⟩, ⟨.polynomial 124, [68, 72, 28], ⟨134, true, (332111/500000)⟩⟩, ⟨.polynomial 72, [69, 19, 28], ⟨346, true, (464809/1000000)⟩⟩, ⟨.polynomial 73, [117, 74, 28], ⟨135, true, (740187/1000000)⟩⟩, ⟨.polynomial 74, [118, 21, 28], ⟨356, true, (13741/25000)⟩⟩, ⟨.polynomial 5, [32, 26, 66], ⟨148, true, (6931/12500)⟩⟩, ⟨.polynomial 75, [32, 27, 66], ⟨468, true, (211281/500000)⟩⟩]
def state96 : List Endpoint := [⟨468, true, (211281/500000)⟩, ⟨148, true, (6931/12500)⟩, ⟨356, true, (13741/25000)⟩, ⟨135, true, (740187/1000000)⟩, ⟨346, true, (464809/1000000)⟩, ⟨134, true, (332111/500000)⟩, ⟨289, true, (154377/250000)⟩, ⟨279, true, (482377/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨468, true, (211281/500000)⟩, ⟨148, true, (6931/12500)⟩, ⟨356, true, (13741/25000)⟩, ⟨135, true, (740187/1000000)⟩, ⟨346, true, (464809/1000000)⟩, ⟨134, true, (332111/500000)⟩, ⟨289, true, (154377/250000)⟩, ⟨279, true, (482377/1000000)⟩, ⟨128, true, (524339/1000000)⟩, ⟨259, true, (27453/50000)⟩, ⟨249, true, (640367/1000000)⟩, ⟨278, false, (3803/12500)⟩, ⟨248, true, (120041/250000)⟩, ⟨239, true, (537533/1000000)⟩, ⟨235, true, (605593/1000000)⟩, ⟨234, true, (472001/1000000)⟩, ⟨89, true, (595073/1000000)⟩, ⟨17, true, (422567/1000000)⟩, ⟨59, true, (463179/1000000)⟩, ⟨58, true, (736711/1000000)⟩, ⟨15, true, (29739/62500)⟩, ⟨48, true, (264333/500000)⟩, ⟨35, true, (721403/1000000)⟩, ⟨34, true, (544807/1000000)⟩, ⟨367, true, (50181/250000)⟩, ⟨237, true, (259043/1000000)⟩, ⟨167, true, (34527/250000)⟩, ⟨478, true, (71081/500000)⟩, ⟨27, true, (124907/1000000)⟩, ⟨368, true, (130547/1000000)⟩, ⟨567, true, (63979/250000)⟩, ⟨157, true, (377583/1000000)⟩, ⟨279, false, (643059/1000000)⟩, ⟨127, false, (311121/500000)⟩, ⟨57, true, (68461/200000)⟩, ⟨16, true, (35049/250000)⟩, ⟨689, true, (243693/1000000)⟩, ⟨679, true, (193571/1000000)⟩, ⟨268, true, (56163/200000)⟩, ⟨267, true, (97903/500000)⟩, ⟨246, true, (68117/250000)⟩, ⟨236, true, (253687/1000000)⟩, ⟨569, true, (130441/500000)⟩, ⟨469, true, (274899/1000000)⟩, ⟨135, false, (217679/250000)⟩, ⟨123, true, (468977/1000000)⟩, ⟨589, true, (562401/1000000)⟩, ⟨359, true, (642751/1000000)⟩, ⟨258, true, (129041/200000)⟩, ⟨39, true, (269409/500000)⟩, ⟨678, true, (136273/1000000)⟩, ⟨178, true, (68829/500000)⟩, ⟨278, true, (122501/500000)⟩, ⟨379, true, (227003/1000000)⟩, ⟨578, true, (146653/1000000)⟩, ⟨369, true, (95423/500000)⟩, ⟨139, true, (183809/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 56, 59, 65, 67, 68, 69, 77, 80, 83, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 6, [31, 54, 51], ⟨158, true, (330947/500000)⟩⟩, ⟨.polynomial 77, [31, 55, 51], ⟨568, true, (269421/500000)⟩⟩, ⟨.polynomial 110, [103, 14, 102, 95, 73], ⟨28, true, (55383/500000)⟩⟩, ⟨.polynomial 125, [103, 85, 99, 15, 78], ⟨245, true, (276801/1000000)⟩⟩, ⟨.polynomial 111, [104, 31, 25, 95, 70], ⟨47, true, (139253/1000000)⟩⟩, ⟨.polynomial 134, [28, 87, 101, 93, 80], ⟨345, true, (653/5000)⟩⟩, ⟨.polynomial 79, [98, 33, 97, 7, 72], ⟨147, true, (137819/500000)⟩⟩, ⟨.polynomial 80, [47, 34, 98, 7, 73], ⟨467, true, (28933/200000)⟩⟩]
def state97 : List Endpoint := [⟨467, true, (28933/200000)⟩, ⟨147, true, (137819/500000)⟩, ⟨345, true, (653/5000)⟩, ⟨47, true, (139253/1000000)⟩, ⟨245, true, (276801/1000000)⟩, ⟨28, true, (55383/500000)⟩, ⟨568, true, (269421/500000)⟩, ⟨158, true, (330947/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 82, [13, 89, 64, 92, 52], ⟨149, true, (58049/500000)⟩⟩, ⟨.polynomial 141, [100, 88, 16, 36, 20], ⟨479, true, (63457/250000)⟩⟩, ⟨.polynomial 126, [103, 61, 18, 95, 21], ⟨138, true, (202359/1000000)⟩⟩, ⟨.polynomial 19, [104, 90, 17, 96, 22], ⟨389, true, (217187/1000000)⟩⟩, ⟨.polynomial 113, [100, 10, 41, 94, 72], ⟨358, true, (12911/100000)⟩⟩, ⟨.polynomial 144, [60, 93, 68, 94, 71], ⟨139, true, (185879/1000000)⟩⟩, ⟨.polynomial 140, [95, 50, 60, 94, 72], ⟨189, true, (89873/500000)⟩⟩, ⟨.polynomial 135, [95, 114, 104, 35, 105, 110, 87], ⟨126, true, (109/1000)⟩⟩]
def state98 : List Endpoint := [⟨126, true, (109/1000)⟩, ⟨189, true, (89873/500000)⟩, ⟨139, true, (185879/1000000)⟩, ⟨358, true, (12911/100000)⟩, ⟨389, true, (217187/1000000)⟩, ⟨138, true, (202359/1000000)⟩, ⟨479, true, (63457/250000)⟩, ⟨149, true, (58049/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 25, [102, 34, 96, 38, 2, 111, 90], ⟨369, true, (193113/1000000)⟩⟩, ⟨.polynomial 114, [31, 52, 20, 114, 62, 112, 81], ⟨36, true, (121039/500000)⟩⟩, ⟨.polynomial 142, [17, 115, 26, 113, 66, 53, 82], ⟨68, true, (123137/500000)⟩⟩, ⟨.polynomial 145, [13, 54, 103, 1, 24, 114, 63], ⟨46, true, (151441/1000000)⟩⟩, ⟨.polynomial 28, [107, 32, 105, 16, 7, 111, 91], ⟨578, true, (29621/200000)⟩⟩, ⟨.polynomial 29, [108, 31, 74, 17, 68, 112, 92], ⟨579, true, (163701/500000)⟩⟩, ⟨.polynomial 30, [73, 37, 107, 114, 11, 113, 88], ⟨137, true, (68281/250000)⟩⟩, ⟨.polynomial 31, [108, 33, 102, 38, 11, 114, 89], ⟨379, true, (14327/62500)⟩⟩]
def state99 : List Endpoint := [⟨379, true, (14327/62500)⟩, ⟨137, true, (68281/250000)⟩, ⟨579, true, (163701/500000)⟩, ⟨578, true, (29621/200000)⟩, ⟨46, true, (151441/1000000)⟩, ⟨68, true, (123137/500000)⟩, ⟨36, true, (121039/500000)⟩, ⟨369, true, (193113/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 115, [120, 76, 106, 52, 43, 115, 99], ⟨257, true, (25737/100000)⟩⟩, ⟨.polynomial 34, [30, 114, 111, 35, 29, 115, 93], ⟨146, true, (227991/1000000)⟩⟩, ⟨.polynomial 38, [125, 112, 121, 71, 123, 29, 103], ⟨256, true, (197073/1000000)⟩⟩, ⟨.polynomial 92, [111, 112, 28, 114, 109, 4, 86], ⟨347, true, (120897/1000000)⟩⟩, ⟨.polynomial 136, [50, 108, 75, 63, 46, 114, 104], ⟨156, true, (246243/1000000)⟩⟩, ⟨.polynomial 93, [117, 13, 41, 115, 122, 3, 100], ⟨168, true, (27317/200000)⟩⟩, ⟨.polynomial 137, [128, 67, 47, 119, 58, 110, 63], ⟨69, true, (27689/250000)⟩⟩, ⟨.polynomial 44, [53, 110, 49, 116, 80, 10, 92], ⟨78, true, (50457/200000)⟩⟩]
def state100 : List Endpoint := [⟨78, true, (50457/200000)⟩, ⟨69, true, (27689/250000)⟩, ⟨168, true, (27317/200000)⟩, ⟨156, true, (246243/1000000)⟩, ⟨347, true, (120897/1000000)⟩, ⟨256, true, (197073/1000000)⟩, ⟨146, true, (227991/1000000)⟩, ⟨257, true, (25737/100000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨78, true, (50457/200000)⟩, ⟨69, true, (27689/250000)⟩, ⟨168, true, (27317/200000)⟩, ⟨156, true, (246243/1000000)⟩, ⟨347, true, (120897/1000000)⟩, ⟨256, true, (197073/1000000)⟩, ⟨257, true, (25737/100000)⟩, ⟨379, true, (14327/62500)⟩, ⟨137, true, (68281/250000)⟩, ⟨579, true, (163701/500000)⟩, ⟨578, true, (29621/200000)⟩, ⟨46, true, (151441/1000000)⟩, ⟨68, true, (123137/500000)⟩, ⟨36, true, (121039/500000)⟩, ⟨369, true, (193113/1000000)⟩, ⟨126, true, (109/1000)⟩, ⟨189, true, (89873/500000)⟩, ⟨139, true, (185879/1000000)⟩, ⟨389, true, (217187/1000000)⟩, ⟨479, true, (63457/250000)⟩, ⟨149, true, (58049/500000)⟩, ⟨467, true, (28933/200000)⟩, ⟨147, true, (137819/500000)⟩, ⟨345, true, (653/5000)⟩, ⟨47, true, (139253/1000000)⟩, ⟨245, true, (276801/1000000)⟩, ⟨28, true, (55383/500000)⟩, ⟨356, true, (13741/25000)⟩, ⟨135, true, (740187/1000000)⟩, ⟨289, true, (154377/250000)⟩, ⟨279, true, (482377/1000000)⟩, ⟨259, true, (27453/50000)⟩, ⟨278, false, (3803/12500)⟩, ⟨239, true, (537533/1000000)⟩, ⟨235, true, (605593/1000000)⟩, ⟨89, true, (595073/1000000)⟩, ⟨17, true, (422567/1000000)⟩, ⟨35, true, (721403/1000000)⟩, ⟨367, true, (50181/250000)⟩, ⟨237, true, (259043/1000000)⟩, ⟨167, true, (34527/250000)⟩, ⟨478, true, (71081/500000)⟩, ⟨27, true, (124907/1000000)⟩, ⟨567, true, (63979/250000)⟩, ⟨157, true, (377583/1000000)⟩, ⟨279, false, (643059/1000000)⟩, ⟨127, false, (311121/500000)⟩, ⟨57, true, (68461/200000)⟩, ⟨16, true, (35049/250000)⟩, ⟨268, true, (56163/200000)⟩, ⟨267, true, (97903/500000)⟩, ⟨236, true, (253687/1000000)⟩, ⟨569, true, (130441/500000)⟩, ⟨469, true, (274899/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 38, 39, 41, 43, 45, 46, 48, 49, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71, 73, 74, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 146, [34, 76, 31, 82, 33, 10, 58], ⟨278, true, (15521/62500)⟩⟩, ⟨.polynomial 46, [29, 77, 79, 83, 18, 11, 59], ⟨178, true, (27893/200000)⟩⟩, ⟨.polynomial 117, [29, 78, 54, 84, 16, 12, 60], ⟨678, true, (138089/1000000)⟩⟩, ⟨.polynomial 48, [40, 79, 87, 38, 50, 21, 57], ⟨37, true, (58289/200000)⟩⟩, ⟨.polynomial 94, [17, 5, 18], ⟨39, true, (545947/1000000)⟩⟩, ⟨.polynomial 95, [16, 6, 58], ⟨49, true, (67137/125000)⟩⟩, ⟨.polynomial 50, [30, 6, 47], ⟨48, true, (5337/10000)⟩⟩, ⟨.polynomial 51, [99, 8, 59], ⟨59, true, (232319/500000)⟩⟩]
def state101 : List Endpoint := [⟨59, true, (232319/500000)⟩, ⟨48, true, (5337/10000)⟩, ⟨49, true, (67137/125000)⟩, ⟨39, true, (545947/1000000)⟩, ⟨37, true, (58289/200000)⟩, ⟨678, true, (138089/1000000)⟩, ⟨178, true, (27893/200000)⟩, ⟨278, true, (15521/62500)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 118, [55, 8, 18], ⟨58, true, (148539/200000)⟩⟩, ⟨.polynomial 52, [48, 97, 13], ⟨234, true, (23647/50000)⟩⟩, ⟨.polynomial 53, [49, 16, 94], ⟨235, true, (609413/1000000)⟩⟩, ⟨.polynomial 54, [62, 97, 25], ⟨239, true, (2699/5000)⟩⟩, ⟨.polynomial 128, [17, 27, 15], ⟨125, true, (138079/250000)⟩⟩, ⟨.polynomial 100, [19, 12, 23], ⟨258, true, (653811/1000000)⟩⟩, ⟨.polynomial 138, [29, 64, 54], ⟨127, true, (221457/500000)⟩⟩, ⟨.polynomial 143, [30, 64, 17], ⟨128, true, (329/625)⟩⟩]
def state102 : List Endpoint := [⟨128, true, (329/625)⟩, ⟨127, true, (221457/500000)⟩, ⟨258, true, (653811/1000000)⟩, ⟨125, true, (138079/250000)⟩, ⟨239, true, (2699/5000)⟩, ⟨235, true, (609413/1000000)⟩, ⟨234, true, (23647/50000)⟩, ⟨58, true, (148539/200000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 129, [62, 48, 14], ⟨128, false, (787017/1000000)⟩⟩, ⟨.polynomial 130, [49, 62, 93], ⟨289, false, (854299/1000000)⟩⟩, ⟨.polynomial 102, [22, 25, 37], ⟨349, true, (603957/1000000)⟩⟩, ⟨.polynomial 59, [103, 26, 28], ⟨359, true, (324817/500000)⟩⟩, ⟨.polynomial 60, [42, 61, 18], ⟨148, true, (111453/200000)⟩⟩, ⟨.polynomial 103, [42, 62, 18], ⟨468, true, (106229/250000)⟩⟩, ⟨.polynomial 104, [66, 32, 20], ⟨158, true, (665153/1000000)⟩⟩, ⟨.polynomial 62, [66, 33, 20], ⟨568, true, (54211/100000)⟩⟩]
def state103 : List Endpoint := [⟨568, true, (54211/100000)⟩, ⟨158, true, (665153/1000000)⟩, ⟨468, true, (106229/250000)⟩, ⟨148, true, (111453/200000)⟩, ⟨359, true, (324817/500000)⟩, ⟨349, true, (603957/1000000)⟩, ⟨289, false, (854299/1000000)⟩, ⟨128, false, (787017/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 63, [34, 33, 100], ⟨589, true, (568507/1000000)⟩⟩, ⟨.polynomial 105, [15], ⟨123, true, (23647/50000)⟩⟩, ⟨.polynomial 139, [49], ⟨135, false, (4347/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [102, 111, 74, 23, 118, 44, 105], ⟨179, true, (16159/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [102, 111, 76, 41, 22, 9, 48], ⟨469, true, (279053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [103, 112, 77, 42, 21, 9, 107], ⟨569, true, (263609/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [101, 33, 78, 122, 128, 19, 4], ⟨236, true, (51247/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [102, 34, 79, 123, 128, 56, 120], ⟨246, true, (273087/1000000)⟩⟩]
def state104 : List Endpoint := [⟨246, true, (273087/1000000)⟩, ⟨236, true, (51247/200000)⟩, ⟨569, true, (263609/1000000)⟩, ⟨469, true, (279053/1000000)⟩, ⟨179, true, (16159/125000)⟩, ⟨135, false, (4347/5000)⟩, ⟨123, true, (23647/50000)⟩, ⟨589, true, (568507/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [103, 35, 80, 124, 74, 38, 17], ⟨267, true, (39571/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [104, 36, 81, 125, 59, 19, 17], ⟨268, true, (17793/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [100, 117, 49, 3, 64, 41, 6], ⟨679, true, (195537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [101, 118, 50, 4, 64, 53, 51], ⟨689, true, (49523/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [99, 77, 35, 124, 133, 29], ⟨47, true, (140121/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [100, 78, 36, 125, 133, 130, 28], ⟨57, true, (86163/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [101, 79, 37, 126, 132, 49, 50], ⟨67, true, (36583/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [102, 80, 38, 127, 103, 22], ⟨127, false, (620479/1000000)⟩⟩]
def state105 : List Endpoint := [⟨127, false, (620479/1000000)⟩, ⟨67, true, (36583/250000)⟩, ⟨57, true, (86163/250000)⟩, ⟨47, true, (140121/1000000)⟩, ⟨689, true, (49523/200000)⟩, ⟨679, true, (195537/1000000)⟩, ⟨268, true, (17793/62500)⟩, ⟨267, true, (39571/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨127, false, (620479/1000000)⟩, ⟨67, true, (36583/250000)⟩, ⟨57, true, (86163/250000)⟩, ⟨47, true, (140121/1000000)⟩, ⟨689, true, (49523/200000)⟩, ⟨679, true, (195537/1000000)⟩, ⟨268, true, (17793/62500)⟩, ⟨267, true, (39571/200000)⟩, ⟨246, true, (273087/1000000)⟩, ⟨236, true, (51247/200000)⟩, ⟨569, true, (263609/1000000)⟩, ⟨469, true, (279053/1000000)⟩, ⟨135, false, (4347/5000)⟩, ⟨123, true, (23647/50000)⟩, ⟨589, true, (568507/1000000)⟩, ⟨568, true, (54211/100000)⟩, ⟨158, true, (665153/1000000)⟩, ⟨468, true, (106229/250000)⟩, ⟨148, true, (111453/200000)⟩, ⟨359, true, (324817/500000)⟩, ⟨289, false, (854299/1000000)⟩, ⟨258, true, (653811/1000000)⟩, ⟨125, true, (138079/250000)⟩, ⟨239, true, (2699/5000)⟩, ⟨235, true, (609413/1000000)⟩, ⟨39, true, (545947/1000000)⟩, ⟨37, true, (58289/200000)⟩, ⟨678, true, (138089/1000000)⟩, ⟨178, true, (27893/200000)⟩, ⟨278, true, (15521/62500)⟩, ⟨78, true, (50457/200000)⟩, ⟨69, true, (27689/250000)⟩, ⟨168, true, (27317/200000)⟩, ⟨156, true, (246243/1000000)⟩, ⟨347, true, (120897/1000000)⟩, ⟨256, true, (197073/1000000)⟩, ⟨257, true, (25737/100000)⟩, ⟨379, true, (14327/62500)⟩, ⟨137, true, (68281/250000)⟩, ⟨579, true, (163701/500000)⟩, ⟨578, true, (29621/200000)⟩, ⟨68, true, (123137/500000)⟩, ⟨369, true, (193113/1000000)⟩, ⟨126, true, (109/1000)⟩, ⟨139, true, (185879/1000000)⟩, ⟨389, true, (217187/1000000)⟩, ⟨356, true, (13741/25000)⟩, ⟨17, true, (422567/1000000)⟩, ⟨367, true, (50181/250000)⟩, ⟨478, true, (71081/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 57, 58, 67, 76, 78, 81, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [59, 49, 29, 84, 58, 20], ⟨279, false, (10026/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [60, 50, 30, 85, 86, 19], ⟨147, true, (138059/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [61, 51, 31, 86, 10, 19], ⟨467, true, (72617/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [62, 52, 32, 87, 25, 80, 19], ⟨157, true, (380891/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [63, 53, 33, 88, 39, 80, 19], ⟨567, true, (10303/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 16, 87, 13, 91, 86, 50], ⟨368, true, (32923/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [5, 11, 88, 13, 97, 53, 93], ⟨16, true, (70383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [62, 4, 55, 41, 101, 100, 97], ⟨27, true, (125313/1000000)⟩⟩]
def state106 : List Endpoint := [⟨27, true, (125313/1000000)⟩, ⟨16, true, (70383/500000)⟩, ⟨368, true, (32923/250000)⟩, ⟨567, true, (10303/40000)⟩, ⟨157, true, (380891/1000000)⟩, ⟨467, true, (72617/500000)⟩, ⟨147, true, (138059/500000)⟩, ⟨279, false, (10026/15625)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 4, 46, 88, 89, 83, 26], ⟨478, true, (71331/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [63, 48, 46, 89, 88, 42, 82], ⟨167, true, (139651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [60, 82, 49, 50, 34, 96, 33], ⟨237, true, (13107/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 83, 50, 51, 57, 5, 53], ⟨367, true, (101367/500000)⟩⟩, ⟨.polynomial 131, [38, 15, 46], ⟨34, true, (552463/1000000)⟩⟩, ⟨.polynomial 121, [39, 15, 93], ⟨35, true, (729097/1000000)⟩⟩, ⟨.polynomial 107, [17, 44, 5], ⟨48, true, (133767/250000)⟩⟩, ⟨.polynomial 132, [103, 8, 48], ⟨15, true, (480009/1000000)⟩⟩]
def state107 : List Endpoint := [⟨15, true, (480009/1000000)⟩, ⟨48, true, (133767/250000)⟩, ⟨35, true, (729097/1000000)⟩, ⟨34, true, (552463/1000000)⟩, ⟨367, true, (101367/500000)⟩, ⟨237, true, (13107/50000)⟩, ⟨167, true, (139651/1000000)⟩, ⟨478, true, (71331/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 66, [18, 46, 56], ⟨58, true, (372521/500000)⟩⟩, ⟨.polynomial 67, [105, 48, 27], ⟨59, true, (93473/200000)⟩⟩, ⟨.polynomial 133, [11, 19, 8], ⟨17, true, (426749/1000000)⟩⟩, ⟨.polynomial 108, [60, 50, 23], ⟨89, true, (120929/200000)⟩⟩, ⟨.polynomial 68, [9, 104, 54], ⟨234, true, (476037/1000000)⟩⟩, ⟨.polynomial 109, [10, 57, 101], ⟨235, true, (61251/100000)⟩⟩, ⟨.polynomial 1, [31, 104, 64], ⟨239, true, (135587/250000)⟩⟩, ⟨.polynomial 2, [107, 52, 14], ⟨248, true, (241999/500000)⟩⟩]
def state108 : List Endpoint := [⟨248, true, (241999/500000)⟩, ⟨239, true, (135587/250000)⟩, ⟨235, true, (61251/100000)⟩, ⟨234, true, (476037/1000000)⟩, ⟨89, true, (120929/200000)⟩, ⟨17, true, (426749/1000000)⟩, ⟨59, true, (93473/200000)⟩, ⟨58, true, (372521/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 2, [83, 108, 15], ⟨278, false, (15187/50000)⟩⟩, ⟨.polynomial 69, [33, 107, 36], ⟨249, true, (32257/50000)⟩⟩, ⟨.polynomial 70, [61, 108, 36], ⟨259, true, (276841/500000)⟩⟩, ⟨.polynomial 123, [70, 33, 59], ⟨128, true, (530273/1000000)⟩⟩, ⟨.polynomial 71, [35, 110, 33], ⟨279, true, (60799/125000)⟩⟩, ⟨.polynomial 3, [35, 111, 33], ⟨289, true, (625303/1000000)⟩⟩, ⟨.polynomial 124, [64, 68, 28], ⟨134, true, (670139/1000000)⟩⟩, ⟨.polynomial 72, [65, 19, 28], ⟨346, true, (93773/200000)⟩⟩]
def state109 : List Endpoint := [⟨346, true, (93773/200000)⟩, ⟨134, true, (670139/1000000)⟩, ⟨289, true, (625303/1000000)⟩, ⟨279, true, (60799/125000)⟩, ⟨128, true, (530273/1000000)⟩, ⟨259, true, (276841/500000)⟩, ⟨249, true, (32257/50000)⟩, ⟨278, false, (15187/50000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 73, [112, 70, 28], ⟨135, true, (149403/200000)⟩⟩, ⟨.polynomial 74, [113, 21, 28], ⟨356, true, (553309/1000000)⟩⟩, ⟨.polynomial 5, [32, 25, 62], ⟨148, true, (111649/200000)⟩⟩, ⟨.polynomial 75, [32, 26, 62], ⟨468, true, (85197/200000)⟩⟩, ⟨.polynomial 6, [32, 76, 64], ⟨158, true, (668461/1000000)⟩⟩, ⟨.polynomial 77, [32, 77, 64], ⟨568, true, (543769/1000000)⟩⟩, ⟨.polynomial 110, [132, 14, 131, 124, 102], ⟨28, true, (111407/1000000)⟩⟩, ⟨.polynomial 125, [132, 114, 128, 15, 107], ⟨245, true, (278791/1000000)⟩⟩]
def state110 : List Endpoint := [⟨245, true, (278791/1000000)⟩, ⟨28, true, (111407/1000000)⟩, ⟨568, true, (543769/1000000)⟩, ⟨158, true, (668461/1000000)⟩, ⟨468, true, (85197/200000)⟩, ⟨148, true, (111649/200000)⟩, ⟨356, true, (553309/1000000)⟩, ⟨135, true, (149403/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 111, [133, 31, 25, 124, 99], ⟨47, true, (70263/500000)⟩⟩, ⟨.polynomial 134, [28, 116, 130, 122, 109], ⟨345, true, (131757/1000000)⟩⟩, ⟨.polynomial 79, [127, 33, 126, 7, 101], ⟨147, true, (276921/1000000)⟩⟩, ⟨.polynomial 80, [51, 34, 127, 7, 102], ⟨467, true, (145671/1000000)⟩⟩, ⟨.polynomial 82, [13, 118, 88, 121, 56], ⟨149, true, (14677/125000)⟩⟩, ⟨.polynomial 141, [129, 117, 16, 36, 20], ⟨479, true, (10277/40000)⟩⟩, ⟨.polynomial 126, [132, 74, 18, 124, 21], ⟨138, true, (102531/500000)⟩⟩, ⟨.polynomial 19, [133, 119, 17, 125, 22], ⟨389, true, (54983/250000)⟩⟩]
def state111 : List Endpoint := [⟨389, true, (54983/250000)⟩, ⟨138, true, (102531/500000)⟩, ⟨479, true, (10277/40000)⟩, ⟨149, true, (14677/125000)⟩, ⟨467, true, (145671/1000000)⟩, ⟨147, true, (276921/1000000)⟩, ⟨345, true, (131757/1000000)⟩, ⟨47, true, (70263/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨389, true, (54983/250000)⟩, ⟨138, true, (102531/500000)⟩, ⟨479, true, (10277/40000)⟩, ⟨149, true, (14677/125000)⟩, ⟨467, true, (145671/1000000)⟩, ⟨147, true, (276921/1000000)⟩, ⟨345, true, (131757/1000000)⟩, ⟨47, true, (70263/500000)⟩, ⟨245, true, (278791/1000000)⟩, ⟨28, true, (111407/1000000)⟩, ⟨568, true, (543769/1000000)⟩, ⟨158, true, (668461/1000000)⟩, ⟨148, true, (111649/200000)⟩, ⟨356, true, (553309/1000000)⟩, ⟨135, true, (149403/200000)⟩, ⟨346, true, (93773/200000)⟩, ⟨134, true, (670139/1000000)⟩, ⟨289, true, (625303/1000000)⟩, ⟨128, true, (530273/1000000)⟩, ⟨259, true, (276841/500000)⟩, ⟨249, true, (32257/50000)⟩, ⟨278, false, (15187/50000)⟩, ⟨248, true, (241999/500000)⟩, ⟨239, true, (135587/250000)⟩, ⟨235, true, (61251/100000)⟩, ⟨234, true, (476037/1000000)⟩, ⟨89, true, (120929/200000)⟩, ⟨17, true, (426749/1000000)⟩, ⟨59, true, (93473/200000)⟩, ⟨58, true, (372521/500000)⟩, ⟨15, true, (480009/1000000)⟩, ⟨35, true, (729097/1000000)⟩, ⟨367, true, (101367/500000)⟩, ⟨237, true, (13107/50000)⟩, ⟨167, true, (139651/1000000)⟩, ⟨478, true, (71331/500000)⟩, ⟨27, true, (125313/1000000)⟩, ⟨16, true, (70383/500000)⟩, ⟨368, true, (32923/250000)⟩, ⟨567, true, (10303/40000)⟩, ⟨157, true, (380891/1000000)⟩, ⟨279, false, (10026/15625)⟩, ⟨127, false, (620479/1000000)⟩, ⟨67, true, (36583/250000)⟩, ⟨57, true, (86163/250000)⟩, ⟨689, true, (49523/200000)⟩, ⟨679, true, (195537/1000000)⟩, ⟨268, true, (17793/62500)⟩, ⟨267, true, (39571/200000)⟩, ⟨236, true, (51247/200000)⟩, ⟨569, true, (263609/1000000)⟩, ⟨469, true, (279053/1000000)⟩, ⟨135, false, (4347/5000)⟩, ⟨123, true, (23647/50000)⟩, ⟨589, true, (568507/1000000)⟩, ⟨359, true, (324817/500000)⟩, ⟨258, true, (653811/1000000)⟩, ⟨39, true, (545947/1000000)⟩, ⟨178, true, (27893/200000)⟩, ⟨278, true, (15521/62500)⟩, ⟨379, true, (14327/62500)⟩, ⟨369, true, (193113/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 67, 69, 73, 76, 77, 85, 90, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 113, [93, 10, 38, 87, 65], ⟨358, true, (130281/1000000)⟩⟩, ⟨.polynomial 144, [56, 86, 62, 87, 64], ⟨139, true, (187919/1000000)⟩⟩, ⟨.polynomial 140, [88, 47, 56, 87, 65], ⟨189, true, (90991/500000)⟩⟩, ⟨.polynomial 135, [88, 107, 97, 33, 98, 103, 80], ⟨126, true, (10959/100000)⟩⟩, ⟨.polynomial 25, [95, 32, 89, 35, 2, 104, 83], ⟨369, true, (97537/500000)⟩⟩, ⟨.polynomial 114, [29, 42, 19, 107, 58, 105, 74], ⟨36, true, (244927/1000000)⟩⟩, ⟨.polynomial 142, [17, 108, 24, 106, 62, 43, 75], ⟨68, true, (249637/1000000)⟩⟩, ⟨.polynomial 145, [13, 44, 96, 1, 23, 107, 59], ⟨46, true, (153277/1000000)⟩⟩]
def state112 : List Endpoint := [⟨46, true, (153277/1000000)⟩, ⟨68, true, (249637/1000000)⟩, ⟨36, true, (244927/1000000)⟩, ⟨369, true, (97537/500000)⟩, ⟨126, true, (10959/100000)⟩, ⟨189, true, (90991/500000)⟩, ⟨139, true, (187919/1000000)⟩, ⟨358, true, (130281/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 28, [100, 30, 98, 16, 7, 104, 84], ⟨578, true, (74637/500000)⟩⟩, ⟨.polynomial 29, [101, 29, 69, 17, 64, 105, 85], ⟨579, true, (331279/1000000)⟩⟩, ⟨.polynomial 30, [68, 35, 100, 107, 11, 106, 81], ⟨137, true, (55243/200000)⟩⟩, ⟨.polynomial 31, [101, 31, 95, 36, 11, 107, 82], ⟨379, true, (28903/125000)⟩⟩, ⟨.polynomial 115, [113, 71, 99, 48, 41, 108, 92], ⟨257, true, (260421/1000000)⟩⟩, ⟨.polynomial 34, [29, 107, 104, 33, 28, 108, 86], ⟨146, true, (45979/200000)⟩⟩, ⟨.polynomial 38, [118, 105, 114, 67, 116, 28, 96], ⟨256, true, (198593/1000000)⟩⟩, ⟨.polynomial 92, [104, 105, 27, 107, 102, 4, 79], ⟨347, true, (121693/1000000)⟩⟩]
def state113 : List Endpoint := [⟨347, true, (121693/1000000)⟩, ⟨256, true, (198593/1000000)⟩, ⟨146, true, (45979/200000)⟩, ⟨257, true, (260421/1000000)⟩, ⟨379, true, (28903/125000)⟩, ⟨137, true, (55243/200000)⟩, ⟨579, true, (331279/1000000)⟩, ⟨578, true, (74637/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 136, [47, 101, 71, 53, 44, 107, 97], ⟨156, true, (249243/1000000)⟩⟩, ⟨.polynomial 93, [110, 13, 39, 108, 115, 3, 93], ⟨168, true, (137643/1000000)⟩⟩, ⟨.polynomial 137, [121, 64, 45, 112, 54, 103, 60], ⟨69, true, (112053/1000000)⟩⟩, ⟨.polynomial 44, [50, 103, 47, 109, 76, 10, 85], ⟨78, true, (128001/500000)⟩⟩, ⟨.polynomial 146, [44, 104, 39, 110, 43, 11, 86], ⟨278, true, (5031/20000)⟩⟩, ⟨.polynomial 46, [35, 105, 107, 111, 19, 12, 87], ⟨178, true, (141001/1000000)⟩⟩, ⟨.polynomial 117, [35, 106, 72, 112, 17, 13, 88], ⟨678, true, (139567/1000000)⟩⟩, ⟨.polynomial 48, [54, 107, 115, 49, 67, 23, 85], ⟨37, true, (295979/1000000)⟩⟩]
def state114 : List Endpoint := [⟨37, true, (295979/1000000)⟩, ⟨678, true, (139567/1000000)⟩, ⟨178, true, (141001/1000000)⟩, ⟨278, true, (5031/20000)⟩, ⟨78, true, (128001/500000)⟩, ⟨69, true, (112053/1000000)⟩, ⟨168, true, (137643/1000000)⟩, ⟨156, true, (249243/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨37, true, (295979/1000000)⟩, ⟨678, true, (139567/1000000)⟩, ⟨178, true, (141001/1000000)⟩, ⟨278, true, (5031/20000)⟩, ⟨78, true, (128001/500000)⟩, ⟨69, true, (112053/1000000)⟩, ⟨168, true, (137643/1000000)⟩, ⟨156, true, (249243/1000000)⟩, ⟨347, true, (121693/1000000)⟩, ⟨256, true, (198593/1000000)⟩, ⟨257, true, (260421/1000000)⟩, ⟨379, true, (28903/125000)⟩, ⟨137, true, (55243/200000)⟩, ⟨579, true, (331279/1000000)⟩, ⟨578, true, (74637/500000)⟩, ⟨46, true, (153277/1000000)⟩, ⟨68, true, (249637/1000000)⟩, ⟨36, true, (244927/1000000)⟩, ⟨369, true, (97537/500000)⟩, ⟨126, true, (10959/100000)⟩, ⟨189, true, (90991/500000)⟩, ⟨139, true, (187919/1000000)⟩, ⟨389, true, (54983/250000)⟩, ⟨479, true, (10277/40000)⟩, ⟨149, true, (14677/125000)⟩, ⟨467, true, (145671/1000000)⟩, ⟨147, true, (276921/1000000)⟩, ⟨345, true, (131757/1000000)⟩, ⟨47, true, (70263/500000)⟩, ⟨245, true, (278791/1000000)⟩, ⟨28, true, (111407/1000000)⟩, ⟨356, true, (553309/1000000)⟩, ⟨289, true, (625303/1000000)⟩, ⟨278, false, (15187/50000)⟩, ⟨17, true, (426749/1000000)⟩, ⟨367, true, (101367/500000)⟩, ⟨237, true, (13107/50000)⟩, ⟨167, true, (139651/1000000)⟩, ⟨478, true, (71331/500000)⟩, ⟨27, true, (125313/1000000)⟩, ⟨16, true, (70383/500000)⟩, ⟨567, true, (10303/40000)⟩, ⟨157, true, (380891/1000000)⟩, ⟨279, false, (10026/15625)⟩, ⟨127, false, (620479/1000000)⟩, ⟨67, true, (36583/250000)⟩, ⟨57, true, (86163/250000)⟩, ⟨679, true, (195537/1000000)⟩, ⟨268, true, (17793/62500)⟩, ⟨267, true, (39571/200000)⟩, ⟨236, true, (51247/200000)⟩, ⟨569, true, (263609/1000000)⟩, ⟨469, true, (279053/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 37, 41, 45, 51, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.polynomial 94, [17, 5, 18], ⟨39, true, (276027/500000)⟩⟩, ⟨.polynomial 95, [16, 6, 53], ⟨49, true, (544383/1000000)⟩⟩, ⟨.polynomial 50, [30, 6, 40], ⟨48, true, (53919/100000)⟩⟩, ⟨.polynomial 51, [92, 8, 54], ⟨59, true, (234331/500000)⟩⟩, ⟨.polynomial 118, [50, 8, 18], ⟨58, true, (93741/125000)⟩⟩, ⟨.polynomial 97, [50, 10, 52], ⟨79, true, (226961/500000)⟩⟩, ⟨.polynomial 52, [42, 91, 14], ⟨234, true, (476833/1000000)⟩⟩, ⟨.polynomial 53, [43, 17, 88], ⟨235, true, (615561/1000000)⟩⟩]
def state115 : List Endpoint := [⟨235, true, (615561/1000000)⟩, ⟨234, true, (476833/1000000)⟩, ⟨79, true, (226961/500000)⟩, ⟨58, true, (93741/125000)⟩, ⟨59, true, (234331/500000)⟩, ⟨48, true, (53919/100000)⟩, ⟨49, true, (544383/1000000)⟩, ⟨39, true, (276027/500000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 54, [58, 91, 26], ⟨239, true, (544309/1000000)⟩⟩, ⟨.polynomial 128, [18, 28, 16], ⟨125, true, (278713/500000)⟩⟩, ⟨.polynomial 57, [19, 93, 61], ⟨259, true, (277601/500000)⟩⟩, ⟨.polynomial 100, [21, 14, 25], ⟨258, true, (132249/200000)⟩⟩, ⟨.polynomial 138, [31, 61, 49], ⟨127, true, (55887/125000)⟩⟩, ⟨.polynomial 143, [32, 61, 19], ⟨128, true, (531921/1000000)⟩⟩, ⟨.polynomial 129, [58, 47, 16], ⟨128, false, (391609/500000)⟩⟩, ⟨.polynomial 130, [48, 58, 88], ⟨289, false, (213101/250000)⟩⟩]
def state116 : List Endpoint := [⟨289, false, (213101/250000)⟩, ⟨128, false, (391609/500000)⟩, ⟨128, true, (531921/1000000)⟩, ⟨127, true, (55887/125000)⟩, ⟨258, true, (132249/200000)⟩, ⟨259, true, (277601/500000)⟩, ⟨125, true, (278713/500000)⟩, ⟨239, true, (544309/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 147, [24, 28, 42], ⟨134, true, (674829/1000000)⟩⟩, ⟨.polynomial 102, [25, 28, 40], ⟨349, true, (304921/500000)⟩⟩, ⟨.polynomial 119, [99, 30, 60], ⟨135, true, (375053/500000)⟩⟩, ⟨.polynomial 59, [100, 30, 32], ⟨359, true, (655503/1000000)⟩⟩, ⟨.polynomial 60, [46, 58, 22], ⟨148, true, (70073/125000)⟩⟩, ⟨.polynomial 103, [46, 59, 22], ⟨468, true, (4279/10000)⟩⟩, ⟨.polynomial 104, [64, 36, 24], ⟨158, true, (335583/500000)⟩⟩, ⟨.polynomial 62, [64, 37, 24], ⟨568, true, (34151/62500)⟩⟩]
def state117 : List Endpoint := [⟨568, true, (34151/62500)⟩, ⟨158, true, (335583/500000)⟩, ⟨468, true, (4279/10000)⟩, ⟨148, true, (70073/125000)⟩, ⟨359, true, (655503/1000000)⟩, ⟨135, true, (375053/500000)⟩, ⟨349, true, (304921/500000)⟩, ⟨134, true, (674829/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 105, [17], ⟨123, true, (476833/1000000)⟩⟩, ⟨.polynomial 148, [8], ⟨145, false, (325171/1000000)⟩⟩, ⟨.polynomial 139, [53], ⟨135, false, (868243/1000000)⟩⟩, ⟨.polynomial 139, [8], ⟨345, false, (124947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [100, 109, 74, 28, 116, 49, 103], ⟨179, true, (130323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [100, 109, 69, 46, 27, 11, 53], ⟨469, true, (282607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [101, 110, 70, 47, 26, 10, 105], ⟨569, true, (66477/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [102, 111, 71, 48, 25, 42, 2], ⟨679, true, (98721/500000)⟩⟩]
def state118 : List Endpoint := [⟨679, true, (98721/500000)⟩, ⟨569, true, (66477/250000)⟩, ⟨469, true, (282607/1000000)⟩, ⟨179, true, (130323/1000000)⟩, ⟨345, false, (124947/500000)⟩, ⟨135, false, (868243/1000000)⟩, ⟨145, false, (325171/1000000)⟩, ⟨123, true, (476833/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [100, 39, 72, 121, 127, 24, 7], ⟨236, true, (12927/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [101, 40, 73, 122, 127, 62, 119], ⟨246, true, (273593/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [102, 41, 74, 123, 73, 44, 21], ⟨267, true, (12467/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [103, 42, 75, 124, 65, 23, 21], ⟨268, true, (143967/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [99, 116, 55, 3, 68, 58, 56], ⟨689, true, (3918/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [98, 75, 40, 122, 131, 34], ⟨47, true, (35309/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [99, 76, 41, 123, 131, 128, 33], ⟨57, true, (173337/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [100, 77, 42, 124, 130, 54, 55], ⟨67, true, (37029/250000)⟩⟩]
def state119 : List Endpoint := [⟨67, true, (37029/250000)⟩, ⟨57, true, (173337/500000)⟩, ⟨47, true, (35309/250000)⟩, ⟨689, true, (3918/15625)⟩, ⟨268, true, (143967/500000)⟩, ⟨267, true, (12467/62500)⟩, ⟨246, true, (273593/1000000)⟩, ⟨236, true, (12927/50000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨67, true, (37029/250000)⟩, ⟨57, true, (173337/500000)⟩, ⟨47, true, (35309/250000)⟩, ⟨689, true, (3918/15625)⟩, ⟨268, true, (143967/500000)⟩, ⟨267, true, (12467/62500)⟩, ⟨246, true, (273593/1000000)⟩, ⟨236, true, (12927/50000)⟩, ⟨679, true, (98721/500000)⟩, ⟨569, true, (66477/250000)⟩, ⟨469, true, (282607/1000000)⟩, ⟨345, false, (124947/500000)⟩, ⟨135, false, (868243/1000000)⟩, ⟨145, false, (325171/1000000)⟩, ⟨123, true, (476833/1000000)⟩, ⟨568, true, (34151/62500)⟩, ⟨158, true, (335583/500000)⟩, ⟨468, true, (4279/10000)⟩, ⟨148, true, (70073/125000)⟩, ⟨359, true, (655503/1000000)⟩, ⟨289, false, (213101/250000)⟩, ⟨128, false, (391609/500000)⟩, ⟨259, true, (277601/500000)⟩, ⟨125, true, (278713/500000)⟩, ⟨239, true, (544309/1000000)⟩, ⟨235, true, (615561/1000000)⟩, ⟨39, true, (276027/500000)⟩, ⟨37, true, (295979/1000000)⟩, ⟨678, true, (139567/1000000)⟩, ⟨178, true, (141001/1000000)⟩, ⟨278, true, (5031/20000)⟩, ⟨78, true, (128001/500000)⟩, ⟨69, true, (112053/1000000)⟩, ⟨168, true, (137643/1000000)⟩, ⟨156, true, (249243/1000000)⟩, ⟨347, true, (121693/1000000)⟩, ⟨256, true, (198593/1000000)⟩, ⟨257, true, (260421/1000000)⟩, ⟨379, true, (28903/125000)⟩, ⟨137, true, (55243/200000)⟩, ⟨579, true, (331279/1000000)⟩, ⟨578, true, (74637/500000)⟩, ⟨68, true, (249637/1000000)⟩, ⟨369, true, (97537/500000)⟩, ⟨126, true, (10959/100000)⟩, ⟨389, true, (54983/250000)⟩, ⟨28, true, (111407/1000000)⟩, ⟨356, true, (553309/1000000)⟩, ⟨17, true, (426749/1000000)⟩, ⟨367, true, (101367/500000)⟩, ⟨478, true, (71331/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (2802705704997633/5040080000000000)⟩, ⟨134, false, (39462338393619/50200000000000)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨124, false, (21659797527/25200400000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (200871624214257/1008016000000000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 29, 30, 31, 32, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 62, 70, 71, 74, 75, 78, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,8, true⟩, [59, 50, 30, 82, 46, 66], ⟨78, false, (12683/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,1, false⟩, [60, 51, 31, 83, 61, 22], ⟨127, false, (154757/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [61, 52, 32, 84, 60, 22], ⟨279, false, (160131/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [62, 53, 33, 85, 86, 21], ⟨147, true, (69331/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [63, 54, 34, 86, 10, 21], ⟨467, true, (29227/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [64, 55, 35, 87, 28, 80, 21], ⟨157, true, (383593/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [65, 56, 36, 88, 42, 80, 21], ⟨567, true, (258879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 17, 87, 13, 91, 86, 52], ⟨368, true, (132621/1000000)⟩⟩]
def state120 : List Endpoint := [⟨368, true, (132621/1000000)⟩, ⟨567, true, (258879/1000000)⟩, ⟨157, true, (383593/1000000)⟩, ⟨467, true, (29227/200000)⟩, ⟨147, true, (69331/250000)⟩, ⟨279, false, (160131/250000)⟩, ⟨127, false, (154757/250000)⟩, ⟨78, false, (12683/40000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [5, 16, 88, 13, 97, 56, 93], ⟨16, true, (70729/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [65, 5, 48, 44, 20, 22], ⟨457, false, (184359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [65, 5, 59, 45, 102, 101, 98], ⟨27, true, (31409/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 5, 50, 89, 90, 84, 29], ⟨478, true, (35771/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,5, false⟩, [66, 52, 50, 90, 73, 34], ⟨257, false, (360193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [67, 53, 51, 91, 90, 47, 84], ⟨167, true, (70489/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [65, 84, 54, 55, 39, 98, 38], ⟨237, true, (132379/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 85, 55, 56, 62, 7, 58], ⟨367, true, (327/1600)⟩⟩]
def state121 : List Endpoint := [⟨367, true, (327/1600)⟩, ⟨237, true, (132379/500000)⟩, ⟨167, true, (70489/500000)⟩, ⟨257, false, (360193/1000000)⟩, ⟨478, true, (35771/250000)⟩, ⟨27, true, (31409/250000)⟩, ⟨457, false, (184359/1000000)⟩, ⟨16, true, (70729/500000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 131, [43, 18, 51], ⟨34, true, (139727/250000)⟩⟩, ⟨.polynomial 121, [44, 18, 95], ⟨35, true, (735653/1000000)⟩⟩, ⟨.polynomial 107, [20, 49, 6], ⟨48, true, (270161/500000)⟩⟩, ⟨.polynomial 132, [105, 10, 53], ⟨15, true, (483701/1000000)⟩⟩, ⟨.polynomial 66, [21, 51, 61], ⟨58, true, (15039/20000)⟩⟩, ⟨.polynomial 67, [107, 53, 30], ⟨59, true, (470961/1000000)⟩⟩, ⟨.polynomial 133, [13, 22, 8], ⟨17, true, (53819/125000)⟩⟩, ⟨.polynomial 108, [65, 55, 26], ⟨89, true, (306221/500000)⟩⟩]
def state122 : List Endpoint := [⟨89, true, (306221/500000)⟩, ⟨17, true, (53819/125000)⟩, ⟨59, true, (470961/1000000)⟩, ⟨58, true, (15039/20000)⟩, ⟨15, true, (483701/1000000)⟩, ⟨48, true, (270161/500000)⟩, ⟨35, true, (735653/1000000)⟩, ⟨34, true, (139727/250000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 68, [9, 106, 59], ⟨234, true, (479451/1000000)⟩⟩, ⟨.polynomial 109, [10, 62, 103], ⟨235, true, (618179/1000000)⟩⟩, ⟨.polynomial 1, [33, 106, 69], ⟨239, true, (273307/500000)⟩⟩, ⟨.polynomial 2, [109, 57, 15], ⟨248, true, (243817/500000)⟩⟩, ⟨.polynomial 2, [87, 110, 16], ⟨278, false, (151659/500000)⟩⟩, ⟨.polynomial 69, [35, 109, 39], ⟨249, true, (1623/2500)⟩⟩, ⟨.polynomial 70, [66, 110, 39], ⟨259, true, (557501/1000000)⟩⟩, ⟨.polynomial 123, [75, 35, 64], ⟨128, true, (535167/1000000)⟩⟩]
def state123 : List Endpoint := [⟨128, true, (535167/1000000)⟩, ⟨259, true, (557501/1000000)⟩, ⟨249, true, (1623/2500)⟩, ⟨278, false, (151659/500000)⟩, ⟨248, true, (243817/500000)⟩, ⟨239, true, (273307/500000)⟩, ⟨235, true, (618179/1000000)⟩, ⟨234, true, (479451/1000000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def kept124 : List Endpoint := [⟨128, true, (535167/1000000)⟩, ⟨259, true, (557501/1000000)⟩, ⟨249, true, (1623/2500)⟩, ⟨278, false, (151659/500000)⟩, ⟨248, true, (243817/500000)⟩, ⟨239, true, (273307/500000)⟩, ⟨235, true, (618179/1000000)⟩, ⟨234, true, (479451/1000000)⟩, ⟨89, true, (306221/500000)⟩, ⟨17, true, (53819/125000)⟩, ⟨59, true, (470961/1000000)⟩, ⟨58, true, (15039/20000)⟩, ⟨15, true, (483701/1000000)⟩, ⟨48, true, (270161/500000)⟩, ⟨35, true, (735653/1000000)⟩, ⟨34, true, (139727/250000)⟩, ⟨367, true, (327/1600)⟩, ⟨237, true, (132379/500000)⟩, ⟨167, true, (70489/500000)⟩, ⟨257, false, (360193/1000000)⟩, ⟨478, true, (35771/250000)⟩, ⟨27, true, (31409/250000)⟩, ⟨457, false, (184359/1000000)⟩, ⟨16, true, (70729/500000)⟩, ⟨368, true, (132621/1000000)⟩, ⟨567, true, (258879/1000000)⟩, ⟨157, true, (383593/1000000)⟩, ⟨467, true, (29227/200000)⟩, ⟨147, true, (69331/250000)⟩, ⟨279, false, (160131/250000)⟩, ⟨127, false, (154757/250000)⟩, ⟨78, false, (12683/40000)⟩, ⟨67, true, (37029/250000)⟩, ⟨57, true, (173337/500000)⟩, ⟨689, true, (3918/15625)⟩, ⟨268, true, (143967/500000)⟩, ⟨267, true, (12467/62500)⟩, ⟨246, true, (273593/1000000)⟩, ⟨236, true, (12927/50000)⟩, ⟨679, true, (98721/500000)⟩, ⟨569, true, (66477/250000)⟩, ⟨123, true, (476833/1000000)⟩, ⟨359, true, (655503/1000000)⟩, ⟨39, true, (276027/500000)⟩, ⟨37, true, (295979/1000000)⟩, ⟨678, true, (139567/1000000)⟩, ⟨178, true, (141001/1000000)⟩, ⟨278, true, (5031/20000)⟩, ⟨137, true, (55243/200000)⟩, ⟨578, true, (74637/500000)⟩, ⟨369, true, (97537/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨468, false, (9681963776883/20080000000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (61787017/100400000)⟩, ⟨39, false, (51240679699/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (20123500401/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked124 : references state123 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 46, 51, 58, 59, 60, 61, 62, 71, 73, 75, 83, 84, 85, 86, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept124 := by decide +kernel

def steps124 : List Step := [⟨.polynomial 71, [36, 75, 39], ⟨279, true, (244957/500000)⟩⟩, ⟨.polynomial 3, [36, 76, 35], ⟨289, true, (315843/500000)⟩⟩, ⟨.polynomial 73, [75, 50, 28], ⟨135, true, (94101/125000)⟩⟩, ⟨.polynomial 74, [76, 19, 28], ⟨356, true, (278127/500000)⟩⟩, ⟨.polynomial 5, [32, 24, 50], ⟨148, true, (561409/1000000)⟩⟩, ⟨.polynomial 75, [32, 25, 50], ⟨468, true, (214393/500000)⟩⟩, ⟨.polynomial 77, [31, 55, 51], ⟨568, true, (13693/25000)⟩⟩, ⟨.polynomial 125, [93, 76, 89, 11, 69], ⟨245, true, (280679/1000000)⟩⟩]
def state124 : List Endpoint := [⟨245, true, (280679/1000000)⟩, ⟨568, true, (13693/25000)⟩, ⟨468, true, (214393/500000)⟩, ⟨148, true, (561409/1000000)⟩, ⟨356, true, (278127/500000)⟩, ⟨135, true, (94101/125000)⟩, ⟨289, true, (315843/500000)⟩, ⟨279, true, (244957/500000)⟩] ++ kept124
theorem checked124 : replayWithCorners facts clauses kept124 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 111, [94, 28, 21, 85, 65], ⟨47, true, (70787/500000)⟩⟩, ⟨.polynomial 134, [24, 78, 91, 83, 71], ⟨345, true, (132731/1000000)⟩⟩, ⟨.polynomial 79, [88, 30, 87, 5, 67], ⟨147, true, (139/500)⟩⟩, ⟨.polynomial 80, [48, 31, 88, 5, 68], ⟨467, true, (73251/500000)⟩⟩, ⟨.polynomial 85, [29, 78, 11, 83, 15], ⟨379, true, (231389/1000000)⟩⟩, ⟨.polynomial 141, [90, 79, 12, 33, 16], ⟨479, true, (259621/1000000)⟩⟩, ⟨.polynomial 126, [93, 60, 14, 85, 17], ⟨138, true, (207319/1000000)⟩⟩, ⟨.polynomial 19, [94, 81, 13, 86, 18], ⟨389, true, (44439/200000)⟩⟩]
def state125 : List Endpoint := [⟨389, true, (44439/200000)⟩, ⟨138, true, (207319/1000000)⟩, ⟨479, true, (259621/1000000)⟩, ⟨379, true, (231389/1000000)⟩, ⟨467, true, (73251/500000)⟩, ⟨147, true, (139/500)⟩, ⟨345, true, (132731/1000000)⟩, ⟨47, true, (70787/500000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.polynomial 113, [90, 9, 40, 85, 69], ⟨358, true, (65611/500000)⟩⟩, ⟨.polynomial 144, [59, 84, 67, 85, 69], ⟨139, true, (37933/200000)⟩⟩, ⟨.polynomial 135, [85, 103, 93, 30, 94, 99, 77], ⟨126, true, (11011/100000)⟩⟩, ⟨.polynomial 25, [91, 29, 86, 33, 1, 100, 80], ⟨369, true, (196751/1000000)⟩⟩, ⟨.polynomial 114, [26, 43, 17, 103, 61, 101, 75], ⟨36, true, (49507/200000)⟩⟩, ⟨.polynomial 28, [94, 25, 92, 13, 4, 98, 79], ⟨578, true, (30071/200000)⟩⟩, ⟨.polynomial 29, [95, 24, 9, 14, 64, 99, 80], ⟨579, true, (83701/250000)⟩⟩, ⟨.polynomial 30, [69, 30, 94, 101, 8, 100, 80], ⟨137, true, (69713/250000)⟩⟩]
def state126 : List Endpoint := [⟨137, true, (69713/250000)⟩, ⟨579, true, (83701/250000)⟩, ⟨578, true, (30071/200000)⟩, ⟨36, true, (49507/200000)⟩, ⟨369, true, (196751/1000000)⟩, ⟨126, true, (11011/100000)⟩, ⟨139, true, (37933/200000)⟩, ⟨358, true, (65611/500000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def steps127 : List Step := [⟨.polynomial 31, [95, 26, 90, 31, 8, 101, 81], ⟨379, true, (232903/1000000)⟩⟩, ⟨.polynomial 115, [107, 72, 94, 46, 36, 102, 87], ⟨257, true, (131591/500000)⟩⟩, ⟨.polynomial 149, [108, 97, 95, 70, 39, 99, 86], ⟨347, true, (61313/500000)⟩⟩, ⟨.polynomial 136, [41, 94, 69, 50, 37, 99, 90], ⟨156, true, (251977/1000000)⟩⟩, ⟨.polynomial 137, [112, 67, 37, 103, 49, 95, 58], ⟨69, true, (56611/500000)⟩⟩, ⟨.polynomial 150, [114, 74, 110, 76, 112, 7, 60], ⟨256, true, (6289/31250)⟩⟩, ⟨.polynomial 44, [44, 96, 40, 101, 73, 8, 84], ⟨78, true, (259259/1000000)⟩⟩, ⟨.polynomial 146, [37, 97, 32, 102, 36, 9, 85], ⟨278, true, (15897/62500)⟩⟩]
def state127 : List Endpoint := [⟨278, true, (15897/62500)⟩, ⟨78, true, (259259/1000000)⟩, ⟨256, true, (6289/31250)⟩, ⟨69, true, (56611/500000)⟩, ⟨156, true, (251977/1000000)⟩, ⟨347, true, (61313/500000)⟩, ⟨257, true, (131591/500000)⟩, ⟨379, true, (232903/1000000)⟩] ++ state126
theorem checked127 : replayWithCorners facts clauses state126 steps127 = some state127 := by
  decide +kernel

def kept128 : List Endpoint := [⟨278, true, (15897/62500)⟩, ⟨78, true, (259259/1000000)⟩, ⟨256, true, (6289/31250)⟩, ⟨69, true, (56611/500000)⟩, ⟨156, true, (251977/1000000)⟩, ⟨347, true, (61313/500000)⟩, ⟨257, true, (131591/500000)⟩, ⟨379, true, (232903/1000000)⟩, ⟨137, true, (69713/250000)⟩, ⟨579, true, (83701/250000)⟩, ⟨578, true, (30071/200000)⟩, ⟨36, true, (49507/200000)⟩, ⟨369, true, (196751/1000000)⟩, ⟨126, true, (11011/100000)⟩, ⟨139, true, (37933/200000)⟩, ⟨389, true, (44439/200000)⟩, ⟨479, true, (259621/1000000)⟩, ⟨467, true, (73251/500000)⟩, ⟨147, true, (139/500)⟩, ⟨345, true, (132731/1000000)⟩, ⟨47, true, (70787/500000)⟩, ⟨245, true, (280679/1000000)⟩, ⟨356, true, (278127/500000)⟩, ⟨135, true, (94101/125000)⟩, ⟨278, false, (151659/500000)⟩, ⟨89, true, (306221/500000)⟩, ⟨35, true, (735653/1000000)⟩, ⟨237, true, (132379/500000)⟩, ⟨167, true, (70489/500000)⟩, ⟨257, false, (360193/1000000)⟩, ⟨478, true, (35771/250000)⟩, ⟨27, true, (31409/250000)⟩, ⟨457, false, (184359/1000000)⟩, ⟨16, true, (70729/500000)⟩, ⟨157, true, (383593/1000000)⟩, ⟨279, false, (160131/250000)⟩, ⟨67, true, (37029/250000)⟩, ⟨57, true, (173337/500000)⟩, ⟨267, true, (12467/62500)⟩, ⟨236, true, (12927/50000)⟩, ⟨679, true, (98721/500000)⟩, ⟨569, true, (66477/250000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2299797527/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked128 : references state127 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 24, 28, 29, 35, 40, 46, 49, 50, 51, 52, 53, 54, 55, 58, 61, 64, 65, 68, 70, 71, 72, 83, 86, 88, 89, 90, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 116, 118, 119] = some kept128 := by decide +kernel

def steps128 : List Step := [⟨.polynomial 46, [23, 50, 51, 54, 14, 10, 43], ⟨178, true, (28467/200000)⟩⟩, ⟨.polynomial 117, [23, 51, 42, 55, 13, 11, 44], ⟨678, true, (14083/100000)⟩⟩, ⟨.polynomial 48, [28, 52, 58, 27, 39, 17, 44], ⟨37, true, (299777/1000000)⟩⟩, ⟨.polynomial 151, [0, 23, 8], ⟨34, true, (563977/1000000)⟩⟩, ⟨.polynomial 127, [1, 41, 60], ⟨35, true, (739451/1000000)⟩⟩, ⟨.polynomial 50, [25, 6, 35], ⟨48, true, (543917/1000000)⟩⟩, ⟨.polynomial 51, [69, 9, 47], ⟨59, true, (47213/100000)⟩⟩, ⟨.polynomial 118, [44, 8, 17], ⟨58, true, (11817/15625)⟩⟩]
def state128 : List Endpoint := [⟨58, true, (11817/15625)⟩, ⟨59, true, (47213/100000)⟩, ⟨48, true, (543917/1000000)⟩, ⟨35, true, (739451/1000000)⟩, ⟨34, true, (563977/1000000)⟩, ⟨37, true, (299777/1000000)⟩, ⟨678, true, (14083/100000)⟩, ⟨178, true, (28467/200000)⟩] ++ kept128
theorem checked128 : replayWithCorners facts clauses kept128 steps128 = some state128 := by
  decide +kernel

def steps129 : List Step := [⟨.polynomial 97, [44, 11, 48], ⟨79, true, (22939/50000)⟩⟩, ⟨.polynomial 52, [36, 68, 14], ⟨234, true, (7506/15625)⟩⟩, ⟨.polynomial 53, [37, 16, 66], ⟨235, true, (31047/50000)⟩⟩, ⟨.polynomial 54, [50, 69, 23], ⟨239, true, (548291/1000000)⟩⟩, ⟨.polynomial 152, [71, 41, 44], ⟨245, false, (14111/31250)⟩⟩, ⟨.polynomial 99, [72, 13, 43], ⟨248, true, (122609/250000)⟩⟩, ⟨.polynomial 99, [73, 59, 14], ⟨478, false, (3841/20000)⟩⟩, ⟨.polynomial 128, [17, 28, 19], ⟨125, true, (112667/200000)⟩⟩]
def state129 : List Endpoint := [⟨125, true, (112667/200000)⟩, ⟨478, false, (3841/20000)⟩, ⟨248, true, (122609/250000)⟩, ⟨245, false, (14111/31250)⟩, ⟨239, true, (548291/1000000)⟩, ⟨235, true, (31047/50000)⟩, ⟨234, true, (7506/15625)⟩, ⟨79, true, (22939/50000)⟩] ++ state128
theorem checked129 : replayWithCorners facts clauses state128 steps129 = some state129 := by
  decide +kernel

def steps130 : List Step := [⟨.polynomial 57, [18, 74, 57], ⟨259, true, (140039/250000)⟩⟩, ⟨.polynomial 138, [30, 55, 45], ⟨127, true, (1408/3125)⟩⟩, ⟨.polynomial 130, [42, 53, 68], ⟨289, false, (425421/500000)⟩⟩, ⟨.polynomial 102, [24, 26, 35], ⟨349, true, (12303/20000)⟩⟩, ⟨.polynomial 119, [76, 28, 54], ⟨135, true, (151089/200000)⟩⟩, ⟨.polynomial 59, [77, 28, 30], ⟨359, true, (660707/1000000)⟩⟩, ⟨.polynomial 60, [40, 52, 21], ⟨148, true, (563419/1000000)⟩⟩, ⟨.polynomial 103, [40, 53, 21], ⟨468, true, (26901/62500)⟩⟩]
def state130 : List Endpoint := [⟨468, true, (26901/62500)⟩, ⟨148, true, (563419/1000000)⟩, ⟨359, true, (660707/1000000)⟩, ⟨135, true, (151089/200000)⟩, ⟨349, true, (12303/20000)⟩, ⟨289, false, (425421/500000)⟩, ⟨127, true, (1408/3125)⟩, ⟨259, true, (140039/250000)⟩] ++ state129
theorem checked130 : replayWithCorners facts clauses state129 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.polynomial 104, [58, 34, 23], ⟨158, true, (676283/1000000)⟩⟩, ⟨.polynomial 139, [44], ⟨135, false, (867269/1000000)⟩⟩, ⟨.polynomial 139, [5], ⟨345, false, (48911/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 83, 64, 24, 89, 41, 78], ⟨179, true, (131233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 83, 61, 39, 19, 35, 0], ⟨679, true, (199179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 33, 62, 92, 94, 50, 89], ⟨246, true, (274099/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [77, 34, 63, 93, 61, 36, 12], ⟨267, true, (100451/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,4, true⟩, [76, 61, 31, 90, 96, 25], ⟨47, true, (71097/500000)⟩⟩]
def state131 : List Endpoint := [⟨47, true, (71097/500000)⟩, ⟨267, true, (100451/500000)⟩, ⟨246, true, (274099/1000000)⟩, ⟨679, true, (199179/1000000)⟩, ⟨179, true, (131233/1000000)⟩, ⟨345, false, (48911/200000)⟩, ⟨135, false, (867269/1000000)⟩, ⟨158, true, (676283/1000000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def kept132 : List Endpoint := [⟨47, true, (71097/500000)⟩, ⟨267, true, (100451/500000)⟩, ⟨246, true, (274099/1000000)⟩, ⟨679, true, (199179/1000000)⟩, ⟨345, false, (48911/200000)⟩, ⟨135, false, (867269/1000000)⟩, ⟨158, true, (676283/1000000)⟩, ⟨468, true, (26901/62500)⟩, ⟨148, true, (563419/1000000)⟩, ⟨359, true, (660707/1000000)⟩, ⟨349, true, (12303/20000)⟩, ⟨289, false, (425421/500000)⟩, ⟨259, true, (140039/250000)⟩, ⟨125, true, (112667/200000)⟩, ⟨478, false, (3841/20000)⟩, ⟨248, true, (122609/250000)⟩, ⟨245, false, (14111/31250)⟩, ⟨239, true, (548291/1000000)⟩, ⟨235, true, (31047/50000)⟩, ⟨234, true, (7506/15625)⟩, ⟨58, true, (11817/15625)⟩, ⟨59, true, (47213/100000)⟩, ⟨48, true, (543917/1000000)⟩, ⟨35, true, (739451/1000000)⟩, ⟨34, true, (563977/1000000)⟩, ⟨678, true, (14083/100000)⟩, ⟨178, true, (28467/200000)⟩, ⟨278, true, (15897/62500)⟩, ⟨78, true, (259259/1000000)⟩, ⟨347, true, (61313/500000)⟩, ⟨379, true, (232903/1000000)⟩, ⟨137, true, (69713/250000)⟩, ⟨579, true, (83701/250000)⟩, ⟨578, true, (30071/200000)⟩, ⟨369, true, (196751/1000000)⟩, ⟨389, true, (44439/200000)⟩, ⟨356, true, (278127/500000)⟩, ⟨478, true, (35771/250000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (679657187/1260020000)⟩, ⟨234, false, (14021346213/25200400000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (10737661606381/50200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (170779425573/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked132 : references state131 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 37, 39, 40, 41, 42, 44, 47, 54, 62, 74, 76, 77, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98] = some kept132 := by decide +kernel

def steps132 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 2,9, false⟩, [40, 37, 27, 51, 39, 11], ⟨279, false, (639569/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 3,4, true⟩, [41, 38, 28, 52, 42, 50], ⟨347, false, (91033/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [42, 39, 29, 53, 54, 10], ⟨147, true, (278347/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [43, 40, 30, 54, 5, 10], ⟨467, true, (73459/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [44, 41, 31, 55, 17, 49, 10], ⟨157, true, (48289/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [4, 8, 55, 6, 58, 51, 40], ⟨368, true, (66791/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [11, 1, 37, 54, 55, 50, 14], ⟨478, true, (35861/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [45, 49, 39, 40, 25, 60, 24], ⟨237, true, (66777/250000)⟩⟩]
def state132 : List Endpoint := [⟨237, true, (66777/250000)⟩, ⟨478, true, (35861/250000)⟩, ⟨368, true, (66791/500000)⟩, ⟨157, true, (48289/125000)⟩, ⟨467, true, (73459/500000)⟩, ⟨147, true, (278347/1000000)⟩, ⟨347, false, (91033/500000)⟩, ⟨279, false, (639569/1000000)⟩] ++ kept132
theorem checked132 : replayWithCorners facts clauses kept132 steps132 = some state132 := by
  decide +kernel

def steps133 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 50, 40, 41, 44, 2, 42], ⟨367, true, (51467/250000)⟩⟩]
def state133 : List Endpoint := [⟨367, true, (51467/250000)⟩] ++ state132
theorem checked133 : replayWithCorners facts clauses state132 steps133 = some state133 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-563977/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-739451/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-543917/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-11817/15625),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-47213/100000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-7506/15625),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-122609/250000),[])]
def factor7 : Polynomial := [((-17139/31250),[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-140039/250000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((-151089/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor11 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-12303/20000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-660707/1000000),[])]
def factor13 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-26901/62500),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-66777/250000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-35861/250000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((3841/20000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((91033/500000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-48289/125000),[])]
def factor22 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-278347/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-259259/1000000),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-14083/100000),[])]
def factor25 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-73459/500000),[])]
def factor26 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-71097/500000),[])]
def factor28 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-61313/500000),[])]
def factor44 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-51467/250000),[])]
def factor45 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-232903/1000000),[])]
def factor48 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-28467/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state133, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (563977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((563977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (739451/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((739451/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (543917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((543917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (11817/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((11817/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (47213/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((47213/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (7506/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((7506/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (122609/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((122609/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, false, (14111/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,5)) ≤ (((14111/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (140039/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((140039/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (48911/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((48911/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (12303/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((12303/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (660707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((660707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (26901/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((26901/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (66777/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((66777/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (35861/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((35861/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (3841/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((3841/20000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (91033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((91033/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (48289/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((48289/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (278347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((278347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (259259/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((259259/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (14083/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((14083/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (73459/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((73459/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (71097/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((71097/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (61313/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((61313/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (51467/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((51467/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (232903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((232903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (28467/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((28467/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((128699/1000000),(14597/62500)), ((125187/1000000),(196271/1000000)), ((399617/500000),(102729/125000)), ((174027/250000),(74187017/100400000)), ((806313/1000000),(423859/500000)), ((747033/1000000),(162551/200000)), ((218187/1000000),(14609/50000)), ((460933/1000000),(539007/1000000)), ((366421/500000),(93059/125000)), ((26147/62500),(433501/1000000)), ((120933/125000),1), ((64357/500000),(371/2500)), ((125187/1000000),(37287/250000)), ((446571/500000),1)]

def box0 : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((344813/500000),(220/251)), ((333711/500000),(74187017/100400000)), ((662163/1000000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((281391/500000),(156699/200000)), ((83293/250000),(110777/200000)), ((430097/500000),1), ((31/251),(97499/500000)), ((31/251),(337837/1000000)), ((175409/200000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(151469/250000)⟩, ⟨1,2,true,(344813/500000)⟩, ⟨2,3,true,(333711/500000)⟩, ⟨2,10,true,(424313/500000)⟩, ⟨2,11,false,(97499/500000)⟩, ⟨3,10,true,(430097/500000)⟩, ⟨4,4,true,(662163/1000000)⟩, ⟨4,12,false,(337837/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(266629/1000000)), ((31/251),(203073/1000000)), ((773627/1000000),(220/251)), ((85381/125000),(74187017/100400000)), ((683661/1000000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((281391/500000),(156699/200000)), ((83293/250000),(110777/200000)), ((233433/250000),1), ((31/251),(44843/250000)), ((31/251),(337837/1000000)), ((175409/200000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(226373/1000000)⟩, ⟨5,2,true,(773627/1000000)⟩, ⟨6,1,false,(203073/1000000)⟩, ⟨6,3,true,(85381/125000)⟩, ⟨6,10,true,(233433/250000)⟩, ⟨6,11,false,(44843/250000)⟩, ⟨7,4,true,(670481/1000000)⟩, ⟨8,4,true,(683661/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(266629/1000000)), ((31/251),(203073/1000000)), ((773627/1000000),(848881/1000000)), ((85381/125000),(74187017/100400000)), ((775147/1000000),(54717/62500)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((281391/500000),(156699/200000)), ((83293/250000),(110777/200000)), ((234331/250000),1), ((31/251),(44843/250000)), ((31/251),(53947/250000)), ((175409/200000),1)]
def cutGroup2 : List Cut := [⟨8,12,false,(316339/1000000)⟩, ⟨9,2,false,(848881/1000000)⟩, ⟨9,10,true,(234331/250000)⟩, ⟨10,4,true,(89011/125000)⟩, ⟨11,12,false,(247481/1000000)⟩, ⟨12,4,true,(775147/1000000)⟩, ⟨12,12,false,(53947/250000)⟩, ⟨13,4,false,(54717/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(266629/1000000)), ((31/251),(203073/1000000)), ((773627/1000000),(848881/1000000)), ((85381/125000),(74187017/100400000)), ((775147/1000000),(54717/62500)), ((372957/500000),(35053/40000)), ((43301/200000),(150301/500000)), ((89223/200000),(108653/200000)), ((72441/125000),(766913/1000000)), ((184117/500000),(110777/200000)), ((234331/250000),1), ((31/251),(44843/250000)), ((31/251),(53947/250000)), ((877213/1000000),1)]
def cutGroup3 : List Cut := [⟨14,5,false,(35053/40000)⟩, ⟨14,13,true,(877213/1000000)⟩, ⟨15,6,false,(150301/500000)⟩, ⟨16,5,true,(372957/500000)⟩, ⟨16,7,false,(108653/200000)⟩, ⟨17,9,true,(184117/500000)⟩, ⟨18,8,false,(766913/1000000)⟩, ⟨19,8,true,(72441/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(126037/500000)), ((31/251),(203073/1000000)), ((773627/1000000),(848881/1000000)), ((85381/125000),(74187017/100400000)), ((775147/1000000),(54717/62500)), ((372957/500000),(35053/40000)), ((43301/200000),(150301/500000)), ((111623/250000),(108653/200000)), ((157279/250000),(766913/1000000)), ((395149/1000000),(246597/500000)), ((234331/250000),1), ((31/251),(44843/250000)), ((31/251),(53947/250000)), ((877213/1000000),1)]
def cutGroup4 : List Cut := [⟨20,8,true,(157279/250000)⟩, ⟨21,9,false,(543403/1000000)⟩, ⟨22,9,false,(511531/1000000)⟩, ⟨23,9,true,(95691/250000)⟩, ⟨24,9,true,(395149/1000000)⟩, ⟨25,9,false,(246597/500000)⟩, ⟨26,0,false,(126037/500000)⟩, ⟨26,7,true,(111623/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(126037/500000)), ((31/251),(203073/1000000)), ((775147/1000000),(848881/1000000)), ((85381/125000),(74187017/100400000)), ((775147/1000000),(848881/1000000)), ((372957/500000),(35053/40000)), ((43301/200000),(150301/500000)), ((111623/250000),(108653/200000)), ((361481/500000),(766913/1000000)), ((197803/500000),(43631/100000)), ((234331/250000),1), ((31/251),(174991/1000000)), ((31/251),(53947/250000)), ((877213/1000000),1)]
def cutGroup5 : List Cut := [⟨27,9,false,(96649/200000)⟩, ⟨28,8,true,(89761/125000)⟩, ⟨28,9,false,(43631/100000)⟩, ⟨29,8,true,(361481/500000)⟩, ⟨29,9,true,(197803/500000)⟩, ⟨29,11,false,(174991/1000000)⟩, ⟨30,2,true,(775147/1000000)⟩, ⟨30,4,false,(848881/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128699/1000000),(126037/500000)), ((7819/62500),(203073/1000000)), ((775147/1000000),(423859/500000)), ((85381/125000),(74187017/100400000)), ((775147/1000000),(423859/500000)), ((372957/500000),(174317/200000)), ((43301/200000),(150301/500000)), ((111623/250000),(108653/200000)), ((361481/500000),(766913/1000000)), ((197803/500000),(43631/100000)), ((234331/250000),1), ((128209/1000000),(174991/1000000)), ((7819/62500),(53947/250000)), ((877213/1000000),1)]
def cutGroup6 : List Cut := [⟨31,0,true,(128209/1000000)⟩, ⟨32,11,true,(128209/1000000)⟩, ⟨33,2,false,(423859/500000)⟩, ⟨34,4,false,(423859/500000)⟩, ⟨35,5,false,(174317/200000)⟩, ⟨36,12,true,(7819/62500)⟩, ⟨37,1,true,(7819/62500)⟩, ⟨38,0,true,(128699/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128699/1000000),(126037/500000)), ((125187/1000000),(196271/1000000)), ((193827/250000),(423859/500000)), ((172333/250000),(74187017/100400000)), ((775147/1000000),(423859/500000)), ((372957/500000),(174317/200000)), ((43301/200000),(150301/500000)), ((111623/250000),(108653/200000)), ((361481/500000),(766913/1000000)), ((197803/500000),(43631/100000)), ((470649/500000),1), ((64357/500000),(174991/1000000)), ((125187/1000000),(53947/250000)), ((877213/1000000),1)]
def cutGroup7 : List Cut := [⟨39,1,true,(125187/1000000)⟩, ⟨40,12,true,(125187/1000000)⟩, ⟨41,11,true,(64357/500000)⟩, ⟨5,1,false,(197597/1000000)⟩, ⟨5,2,true,(193827/250000)⟩, ⟨6,1,false,(196271/1000000)⟩, ⟨6,3,true,(172333/250000)⟩, ⟨6,10,true,(470649/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128699/1000000),(126037/500000)), ((125187/1000000),(196271/1000000)), ((193827/250000),(105949/125000)), ((172333/250000),(74187017/100400000)), ((777257/1000000),(423859/500000)), ((747033/1000000),(435643/500000)), ((43301/200000),(36829/125000)), ((111623/250000),(539007/1000000)), ((361481/500000),(766913/1000000)), ((197803/500000),(43631/100000)), ((470649/500000),1), ((64357/500000),(174991/1000000)), ((125187/1000000),(187011/1000000)), ((446571/500000),1)]
def cutGroup8 : List Cut := [⟨9,2,false,(105949/125000)⟩, ⟨12,4,true,(777257/1000000)⟩, ⟨12,12,false,(187011/1000000)⟩, ⟨14,5,false,(435643/500000)⟩, ⟨14,13,true,(446571/500000)⟩, ⟨15,6,false,(36829/125000)⟩, ⟨16,5,true,(747033/1000000)⟩, ⟨16,7,false,(539007/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128699/1000000),(14597/62500)), ((125187/1000000),(196271/1000000)), ((193827/250000),(829631/1000000)), ((172333/250000),(74187017/100400000)), ((777257/1000000),(423859/500000)), ((747033/1000000),(435643/500000)), ((43301/200000),(14609/50000)), ((460933/1000000),(539007/1000000)), ((361481/500000),(191069/250000)), ((402229/1000000),(43631/100000)), ((120933/125000),1), ((64357/500000),(174991/1000000)), ((125187/1000000),(187011/1000000)), ((446571/500000),1)]
def cutGroup9 : List Cut := [⟨42,2,false,(829631/1000000)⟩, ⟨42,10,true,(120933/125000)⟩, ⟨18,8,false,(191231/250000)⟩, ⟨43,8,false,(191069/250000)⟩, ⟨44,6,false,(14609/50000)⟩, ⟨24,9,true,(402229/1000000)⟩, ⟨26,0,false,(14597/62500)⟩, ⟨26,7,true,(460933/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128699/1000000),(14597/62500)), ((125187/1000000),(196271/1000000)), ((399617/500000),(102729/125000)), ((174027/250000),(74187017/100400000)), ((806313/1000000),(423859/500000)), ((747033/1000000),(435643/500000)), ((218187/1000000),(14609/50000)), ((460933/1000000),(539007/1000000)), ((181813/250000),(93059/125000)), ((402229/1000000),(433501/1000000)), ((120933/125000),1), ((64357/500000),(174991/1000000)), ((125187/1000000),(187011/1000000)), ((446571/500000),1)]
def cutGroup10 : List Cut := [⟨28,3,true,(174027/250000)⟩, ⟨28,8,true,(181813/250000)⟩, ⟨28,9,false,(433501/1000000)⟩, ⟨45,6,true,(218187/1000000)⟩, ⟨46,2,true,(399617/500000)⟩, ⟨46,4,true,(806313/1000000)⟩, ⟨46,8,false,(93059/125000)⟩, ⟨47,2,false,(102729/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨47,8,true,(366421/500000)⟩, ⟨47,9,true,(418091/1000000)⟩, ⟨47,12,false,(37287/250000)⟩, ⟨48,5,false,(162551/200000)⟩, ⟨48,9,true,(26147/62500)⟩, ⟨48,11,false,(371/2500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state133, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state133, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor29.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor29 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hkept124 := retain_endpoints hstate123 retainChecked124
  have hstate124 := replayWithCorners_sound hs hx hr hkept124 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hstate127 := replayWithCorners_sound hs hx hr hstate126 checked127
  have hkept128 := retain_endpoints hstate127 retainChecked128
  have hstate128 := replayWithCorners_sound hs hx hr hkept128 checked128
  have hstate129 := replayWithCorners_sound hs hx hr hstate128 checked129
  have hstate130 := replayWithCorners_sound hs hx hr hstate129 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  have hkept132 := retain_endpoints hstate131 retainChecked132
  have hstate132 := replayWithCorners_sound hs hx hr hkept132 checked132
  have hstate133 := replayWithCorners_sound hs hx hr hstate132 checked133
  exact coordinate_false p hbox hs hstate133


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(74187017/100400000),true⟩)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmpmmpppmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmml
