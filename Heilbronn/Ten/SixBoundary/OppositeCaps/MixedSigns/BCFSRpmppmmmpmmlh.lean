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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmmpmml

/-! The scalar contradiction of the BC/FS route Rpmppmmmpmmlh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmmlh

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

def splitBox : Box := [((126531353/502000000),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(64385513/251000000)), ((101431/125000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-261911581103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((4575258108719/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-83076816813/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-10235177373709/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-92320921/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-195017831601/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-151167829831/25100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5987055861/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-79386644091303/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1053309369859/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14139572433/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((184485781377/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (2,7,5) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (5380890389/7875125000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (136035731/251000000)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (21605027/50200000)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨17, false, (34725116308719/100400000000000)⟩, ⟨16, false, (34725116308719/100400000000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (2575304582477/12550000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨478, true, (2376318147/20000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (122204678656353/246097656250000)⟩, ⟨278, true, (279/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (195017831601/1000000000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨249, true, (374633457/630010000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨69, true, (1999599148437/10040000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (4980806984373/50200000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (24662218653/200000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (6813403543911531/25200400000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (11024724209777/20080000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨27, true, (15480616115225957/126002000000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5380890389/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5380890389/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (8507342571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((8507342571/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((20936853/50200000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (136035731/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((136035731/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((21605027/50200000))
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
    cap_seed hs (3,4,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((1051548539/2520040000))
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
    cap_seed hs (2,7,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50474640249/63001000000))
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
    cap_seed hs (0,8,9) true (98397514664489089/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((98397514664489089/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (60505217091281/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((60505217091281/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (20182839646510911/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((20182839646510911/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (313468647/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((313468647/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (34725116308719/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((34725116308719/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (34725116308719/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((34725116308719/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (70963574283/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((70963574283/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (108439528057/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((108439528057/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (3448155117/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((3448155117/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10992581309/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10992581309/15750250000))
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
    cap_seed hs (0,4,1) true (313468647/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((313468647/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (90749888413489089/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((90749888413489089/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (3448155117/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((3448155117/6300100000))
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
    cap_seed hs (0,3,4) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51361471943/63001000000))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (2376318147/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-2376318147/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (63697892280909/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-63697892280909/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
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
    floor_seed hs (2,8,9) true (122204678656353/246097656250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-122204678656353/246097656250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-3404047353557/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (195017831601/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-195017831601/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (374633457/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-374633457/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,7) true (4980806984373/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-4980806984373/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (6813403543911531/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-6813403543911531/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (2731499730692627/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-2731499730692627/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (11024724209777/20080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11024724209777/20080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5860485023303/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5860485023303/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (15480616115225957/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-15480616115225957/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (12922328817587/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-12922328817587/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (16252939258672721/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-16252939258672721/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (4757668691/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-4757668691/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,3) true (29528748380963/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 3 false
              [(1,[0, 1]), (-1,[0, 2])] ((-29528748380963/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (-1,[127, 45]), (1,[247, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 4 1 6 7
def clause : Clause := [[(-1,[146, 57]), (-1,[167, 45]), (1,[467, 15]), (-1,[147, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (-1,[356, 28]), (-1,[256, 38]), (1,[236, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(1,[36, 248]), (-1,[368, 24]), (-1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (1,[689, 234]), (-1,[389, 246]), (-1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 5 1 6 8
def clause : Clause := [[(-1,[156, 789]), (-1,[168, 579]), (-1,[568, 179]), (1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (1,[69, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 0 3 1 6
def clause : Clause := [[(1,[13, 678]), (-1,[136, 78]), (-1,[16, 378]), (-1,[36, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,3,4,6,9⟩
def clause : Clause := [[(-1,[348, 689]), (-1,[368, 489]), (1,[389, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 6 0 4 1 8
def clause : Clause := [[(-1,[14, 368]), (-1,[148, 36]), (1,[18, 346]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 7 0 4 5 9
def clause : Clause := [[(-1,[45, 179]), (-1,[459, 17]), (-1,[59, 147]), (1,[49, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (-1,[457, 18]), (-1,[57, 148]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (-1,[14, 246]), (1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (1,[157, 489]), (-1,[147, 589]), (-1,[457, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨4,0,2,6,8⟩
def clause : Clause := [[(-1,[24, 468]), (1,[46, 248]), (-1,[48, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨8,3,4,1,6⟩
def clause : Clause := [[(-1,[348, 168]), (1,[138, 468]), (-1,[368, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨9,0,3,1,7⟩
def clause : Clause := [[(-1,[39, 179]), (-1,[19, 379]), (1,[79, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [[(-1,[17, 368]), (-1,[178, 36]), (-1,[78, 136]), (1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨4,0,2,3,6⟩
def clause : Clause := [[(-1,[24, 346]), (-1,[34, 246]), (1,[46, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨4,0,5,7,8⟩
def clause : Clause := [[(1,[45, 478]), (-1,[47, 458]), (-1,[48, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 1 0 3 7 9
def clause : Clause := [[(-1,[37, 129]), (-1,[379, 12]), (-1,[79, 123]), (1,[39, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 7 9 3 4 6 8
def clause : Clause := [[(-1,[346, 789]), (1,[468, 379]), (-1,[368, 479]), (-1,[348, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 8 9 0 3 1 7
def clause : Clause := [[(-1,[13, 789]), (1,[137, 89]), (-1,[17, 389]), (-1,[37, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨0,1,7,8,9⟩
def clause : Clause := [[(1,[17, 89]), (-1,[18, 79]), (-1,[19, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨4,2,5,7,8⟩
def clause : Clause := [[(1,[245, 478]), (-1,[247, 458]), (-1,[248, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨1,0,2,3,8⟩
def clause : Clause := [[(-1,[12, 138]), (1,[13, 128]), (-1,[18, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 4 8 0 3 1 6
def clause : Clause := [[(1,[13, 468]), (-1,[136, 48]), (-1,[16, 348]), (-1,[36, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(-1,[45, 78]), (1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(-1,[26, 146]), (1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (-1,[467, 28]), (1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 6 8 0 2 3 1
def clause : Clause := [[(-1,[23, 168]), (-1,[123, 68]), (1,[13, 268]), (-1,[12, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 8 9 0 3 1 6
def clause : Clause := [[(1,[13, 689]), (-1,[136, 89]), (-1,[16, 389]), (-1,[36, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (1,[46]), (1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 83, 62], ⟨37, true, (285219/1000000)⟩⟩, ⟨.polynomial 1, [93, 82, 61], ⟨39, true, (385163/1000000)⟩⟩, ⟨.polynomial 2, [90, 84, 47], ⟨58, true, (142143/250000)⟩⟩, ⟨.polynomial 3, [88, 85, 45], ⟨18, true, (309311/1000000)⟩⟩, ⟨.polynomial 4, [87, 86, 42], ⟨78, true, (285219/1000000)⟩⟩, ⟨.polynomial 5, [87, 86, 42], ⟨89, true, (385163/1000000)⟩⟩, ⟨.polynomial 6, [85, 79, 69], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 7, [58, 56, 47], ⟨148, true, (60963/200000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (60963/200000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨89, true, (385163/1000000)⟩, ⟨78, true, (285219/1000000)⟩, ⟨18, true, (309311/1000000)⟩, ⟨58, true, (142143/250000)⟩, ⟨39, true, (385163/1000000)⟩, ⟨37, true, (285219/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [101, 90, 99, 96, 35], ⟨36, true, (1377/12500)⟩⟩, ⟨.polynomial 9, [103, 72, 0, 76, 42], ⟨346, true, (225531/1000000)⟩⟩, ⟨.polynomial 10, [103, 73, 1, 74, 18], ⟨13, true, (40347/125000)⟩⟩, ⟨.polynomial 10, [104, 74, 2, 75, 44], ⟨356, true, (63453/250000)⟩⟩, ⟨.polynomial 11, [79, 73, 78, 75, 22], ⟨138, true, (167159/1000000)⟩⟩, ⟨.polynomial 12, [79, 73, 78, 74, 23], ⟨389, true, (16731/125000)⟩⟩, ⟨.polynomial 13, [113, 64, 98, 90, 45], ⟨129, true, (55851/500000)⟩⟩, ⟨.polynomial 14, [4, 61, 99, 79, 43], ⟨139, true, (21011/125000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (21011/125000)⟩, ⟨129, true, (55851/500000)⟩, ⟨389, true, (16731/125000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨356, true, (63453/250000)⟩, ⟨13, true, (40347/125000)⟩, ⟨346, true, (225531/1000000)⟩, ⟨36, true, (1377/12500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [92, 62, 1, 73, 30], ⟨149, true, (18697/200000)⟩⟩, ⟨.polynomial 16, [89, 53, 87, 56, 29], ⟨178, true, (102429/1000000)⟩⟩, ⟨.polynomial 17, [3, 54, 87, 57, 30], ⟨189, true, (1643/12500)⟩⟩, ⟨.polynomial 18, [96, 10, 75, 121, 94, 112, 54], ⟨256, true, (125003/1000000)⟩⟩, ⟨.polynomial 19, [96, 107, 71, 120, 92, 110, 48], ⟨247, true, (44261/200000)⟩⟩, ⟨.polynomial 20, [84, 18, 82, 110, 8, 109, 55], ⟨168, true, (70747/500000)⟩⟩, ⟨.polynomial 21, [61, 115, 80, 111, 6, 109, 48], ⟨137, true, (190129/1000000)⟩⟩, ⟨.polynomial 22, [75, 110, 66, 113, 74, 111, 51], ⟨467, true, (8367/62500)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (8367/62500)⟩, ⟨137, true, (190129/1000000)⟩, ⟨168, true, (70747/500000)⟩, ⟨247, true, (44261/200000)⟩, ⟨256, true, (125003/1000000)⟩, ⟨189, true, (1643/12500)⟩, ⟨178, true, (102429/1000000)⟩, ⟨149, true, (18697/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 21, 6, 114, 16, 111, 52], ⟨478, true, (182981/1000000)⟩⟩, ⟨.polynomial 24, [76, 111, 64, 115, 8, 112, 53], ⟨479, true, (18937/200000)⟩⟩, ⟨.polynomial 25, [62, 115, 7, 113, 65, 23, 52], ⟨178, true, (161663/1000000)⟩⟩, ⟨.polynomial 26, [107, 109, 15, 123, 7, 118, 54], ⟨236, true, (121267/1000000)⟩⟩, ⟨.polynomial 27, [105, 110, 84, 124, 103, 25, 58], ⟨256, true, (62683/500000)⟩⟩, ⟨.polynomial 28, [105, 111, 81, 125, 104, 25, 59], ⟨126, true, (6309/31250)⟩⟩, ⟨.polynomial 28, [106, 112, 82, 126, 105, 26, 43], ⟨48, true, (91079/250000)⟩⟩, ⟨.polynomial 29, [95, 113, 79, 122, 94, 28, 39], ⟨18, true, (180233/500000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (180233/500000)⟩, ⟨48, true, (91079/250000)⟩, ⟨126, true, (6309/31250)⟩, ⟨256, true, (62683/500000)⟩, ⟨236, true, (121267/1000000)⟩, ⟨178, true, (161663/1000000)⟩, ⟨479, true, (18937/200000)⟩, ⟨478, true, (182981/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [95, 26, 73, 123, 16, 114, 55], ⟨369, true, (4927/50000)⟩⟩, ⟨.polynomial 31, [22, 108, 96, 134, 24, 109, 58], ⟨234, true, (15091/40000)⟩⟩, ⟨.polynomial 32, [25, 13, 96, 135, 33, 109, 53], ⟨67, true, (119693/1000000)⟩⟩, ⟨.polynomial 33, [96, 136, 117, 1, 126, 110, 50], ⟨36, true, (111/1000)⟩⟩, ⟨.polynomial 34, [0, 110, 3, 137, 34, 111, 55], ⟨69, true, (24923/125000)⟩⟩, ⟨.polynomial 35, [15, 138, 119, 113, 5, 112, 52], ⟨16, true, (104067/500000)⟩⟩, ⟨.polynomial 35, [16, 139, 120, 114, 6, 113, 63], ⟨248, true, (79433/200000)⟩⟩, ⟨.polynomial 36, [102, 0, 100, 115, 26, 114, 58], ⟨168, true, (1721/10000)⟩⟩]
def state4 : List Endpoint := [⟨168, true, (1721/10000)⟩, ⟨248, true, (79433/200000)⟩, ⟨16, true, (104067/500000)⟩, ⟨69, true, (24923/125000)⟩, ⟨36, true, (111/1000)⟩, ⟨67, true, (119693/1000000)⟩, ⟨234, true, (15091/40000)⟩, ⟨369, true, (4927/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨168, true, (1721/10000)⟩, ⟨248, true, (79433/200000)⟩, ⟨16, true, (104067/500000)⟩, ⟨69, true, (24923/125000)⟩, ⟨36, true, (111/1000)⟩, ⟨67, true, (119693/1000000)⟩, ⟨369, true, (4927/50000)⟩, ⟨48, true, (91079/250000)⟩, ⟨126, true, (6309/31250)⟩, ⟨256, true, (62683/500000)⟩, ⟨236, true, (121267/1000000)⟩, ⟨178, true, (161663/1000000)⟩, ⟨479, true, (18937/200000)⟩, ⟨478, true, (182981/1000000)⟩, ⟨467, true, (8367/62500)⟩, ⟨137, true, (190129/1000000)⟩, ⟨247, true, (44261/200000)⟩, ⟨189, true, (1643/12500)⟩, ⟨149, true, (18697/200000)⟩, ⟨139, true, (21011/125000)⟩, ⟨129, true, (55851/500000)⟩, ⟨389, true, (16731/125000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨356, true, (63453/250000)⟩, ⟨13, true, (40347/125000)⟩, ⟨346, true, (225531/1000000)⟩, ⟨148, true, (60963/200000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨89, true, (385163/1000000)⟩, ⟨78, true, (285219/1000000)⟩, ⟨58, true, (142143/250000)⟩, ⟨37, true, (285219/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (136035731/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨17, false, (34725116308719/100400000000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (122204678656353/246097656250000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨249, true, (374633457/630010000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (6813403543911531/25200400000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (11024724209777/20080000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨27, true, (15480616115225957/126002000000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 84, 86, 87, 88, 91, 93, 94, 95, 97, 99, 101, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 122, 124, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [73, 82, 21, 83, 6, 1, 46], ⟨689, true, (5061/31250)⟩⟩, ⟨.polynomial 38, [104, 24, 84, 96, 101, 80, 46], ⟨46, true, (41139/200000)⟩⟩, ⟨.polynomial 39, [102, 24, 89, 29, 100, 76, 61], ⟨268, true, (63003/500000)⟩⟩, ⟨.polynomial 40, [96, 18, 73, 27, 93, 81, 43], ⟨47, true, (36009/250000)⟩⟩, ⟨.polynomial 41, [2, 26, 91, 82, 11, 78, 63], ⟨468, true, (118183/500000)⟩⟩, ⟨.polynomial 42, [96, 27, 92, 80, 35, 79, 64], ⟨568, true, (73107/250000)⟩⟩, ⟨.polynomial 42, [97, 28, 93, 81, 36, 80, 39], ⟨13, true, (337667/1000000)⟩⟩, ⟨.polynomial 43, [12, 29, 36, 81, 94, 22, 66], ⟨678, true, (117327/1000000)⟩⟩]
def state5 : List Endpoint := [⟨678, true, (117327/1000000)⟩, ⟨13, true, (337667/1000000)⟩, ⟨568, true, (73107/250000)⟩, ⟨468, true, (118183/500000)⟩, ⟨47, true, (36009/250000)⟩, ⟨268, true, (63003/500000)⟩, ⟨46, true, (41139/200000)⟩, ⟨689, true, (5061/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [72, 12, 96, 31, 97, 82, 62], ⟨369, true, (27349/250000)⟩⟩, ⟨.polynomial 45, [111, 76, 99, 93, 108, 80, 66], ⟨257, true, (160573/1000000)⟩⟩, ⟨.polynomial 46, [105, 77, 100, 88, 41, 81, 67], ⟨357, true, (259159/1000000)⟩⟩, ⟨.polynomial 46, [106, 78, 101, 89, 42, 82, 50], ⟨14, true, (298591/1000000)⟩⟩, ⟨.polynomial 47, [102, 38, 41, 83, 42, 79, 69], ⟨578, true, (186489/1000000)⟩⟩, ⟨.polynomial 48, [85, 31, 74, 91, 34, 80, 50], ⟨379, true, (109223/1000000)⟩⟩, ⟨.polynomial 49, [109, 76, 106, 0, 7, 77, 54], ⟨79, true, (5813/40000)⟩⟩, ⟨.polynomial 50, [99, 76, 96, 27, 16, 77, 52], ⟨279, true, (18477/100000)⟩⟩]
def state6 : List Endpoint := [⟨279, true, (18477/100000)⟩, ⟨79, true, (5813/40000)⟩, ⟨379, true, (109223/1000000)⟩, ⟨578, true, (186489/1000000)⟩, ⟨14, true, (298591/1000000)⟩, ⟨357, true, (259159/1000000)⟩, ⟨257, true, (160573/1000000)⟩, ⟨369, true, (27349/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 51, [94, 77, 38, 28, 93, 78, 53], ⟨379, true, (28413/250000)⟩⟩, ⟨.polynomial 52, [83, 78, 17, 80, 11, 79, 51], ⟨679, true, (95931/1000000)⟩⟩, ⟨.polynomial 53, [6, 79, 85, 46, 14, 35, 53], ⟨17, true, (122221/1000000)⟩⟩, ⟨.polynomial 54, [103, 80, 86, 99, 35, 36, 54], ⟨127, true, (201979/1000000)⟩⟩, ⟨.polynomial 55, [24, 22, 94], ⟨13, true, (206067/500000)⟩⟩, ⟨.polynomial 55, [80, 25, 95], ⟨16, false, (171659/500000)⟩⟩, ⟨.polynomial 56, [1, 71, 41], ⟨39, true, (420043/1000000)⟩⟩, ⟨.polynomial 57, [21, 110, 18], ⟨48, true, (535061/1000000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (535061/1000000)⟩, ⟨39, true, (420043/1000000)⟩, ⟨16, false, (171659/500000)⟩, ⟨13, true, (206067/500000)⟩, ⟨127, true, (201979/1000000)⟩, ⟨17, true, (122221/1000000)⟩, ⟨679, true, (95931/1000000)⟩, ⟨379, true, (28413/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 58, [20, 9, 36], ⟨49, true, (192023/500000)⟩⟩, ⟨.polynomial 59, [115, 6, 90], ⟨15, true, (308221/1000000)⟩⟩, ⟨.polynomial 60, [117, 113, 20], ⟨58, true, (163949/250000)⟩⟩, ⟨.polynomial 61, [117, 12, 90], ⟨59, true, (13253/40000)⟩⟩, ⟨.polynomial 62, [30, 115, 28], ⟨18, true, (236617/500000)⟩⟩, ⟨.polynomial 63, [34, 116, 21], ⟨78, true, (16501/50000)⟩⟩, ⟨.polynomial 64, [117, 33, 29], ⟨89, true, (7099/15625)⟩⟩, ⟨.polynomial 65, [41, 114, 56], ⟨234, true, (219899/500000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (219899/500000)⟩, ⟨89, true, (7099/15625)⟩, ⟨78, true, (16501/50000)⟩, ⟨18, true, (236617/500000)⟩, ⟨59, true, (13253/40000)⟩, ⟨58, true, (163949/250000)⟩, ⟨15, true, (308221/1000000)⟩, ⟨49, true, (192023/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 66, [41, 29, 26], ⟨258, true, (2719/5000)⟩⟩, ⟨.polynomial 67, [41, 30, 33], ⟨128, true, (249997/500000)⟩⟩, ⟨.polynomial 68, [23, 17, 97], ⟨359, true, (465811/1000000)⟩⟩, ⟨.polynomial 69, [102, 48, 46], ⟨148, true, (109411/250000)⟩⟩, ⟨.polynomial 70, [50, 48, 18], ⟨469, true, (40561/125000)⟩⟩, ⟨.polynomial 71, [50, 49, 98], ⟨489, true, (185333/500000)⟩⟩, ⟨.polynomial 72, [25, 101, 99], ⟨589, true, (372489/1000000)⟩⟩, ⟨.polynomial 73, [10, 87], ⟨17, true, (38891/200000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (38891/200000)⟩, ⟨589, true, (372489/1000000)⟩, ⟨489, true, (185333/500000)⟩, ⟨469, true, (40561/125000)⟩, ⟨148, true, (109411/250000)⟩, ⟨359, true, (465811/1000000)⟩, ⟨128, true, (249997/500000)⟩, ⟨258, true, (2719/5000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (38891/200000)⟩, ⟨589, true, (372489/1000000)⟩, ⟨489, true, (185333/500000)⟩, ⟨469, true, (40561/125000)⟩, ⟨148, true, (109411/250000)⟩, ⟨359, true, (465811/1000000)⟩, ⟨128, true, (249997/500000)⟩, ⟨258, true, (2719/5000)⟩, ⟨234, true, (219899/500000)⟩, ⟨89, true, (7099/15625)⟩, ⟨78, true, (16501/50000)⟩, ⟨18, true, (236617/500000)⟩, ⟨59, true, (13253/40000)⟩, ⟨58, true, (163949/250000)⟩, ⟨15, true, (308221/1000000)⟩, ⟨49, true, (192023/500000)⟩, ⟨48, true, (535061/1000000)⟩, ⟨39, true, (420043/1000000)⟩, ⟨16, false, (171659/500000)⟩, ⟨13, true, (206067/500000)⟩, ⟨127, true, (201979/1000000)⟩, ⟨379, true, (28413/250000)⟩, ⟨279, true, (18477/100000)⟩, ⟨79, true, (5813/40000)⟩, ⟨357, true, (259159/1000000)⟩, ⟨257, true, (160573/1000000)⟩, ⟨369, true, (27349/250000)⟩, ⟨568, true, (73107/250000)⟩, ⟨47, true, (36009/250000)⟩, ⟨268, true, (63003/500000)⟩, ⟨46, true, (41139/200000)⟩, ⟨168, true, (1721/10000)⟩, ⟨16, true, (104067/500000)⟩, ⟨36, true, (111/1000)⟩, ⟨178, true, (161663/1000000)⟩, ⟨479, true, (18937/200000)⟩, ⟨137, true, (190129/1000000)⟩, ⟨189, true, (1643/12500)⟩, ⟨139, true, (21011/125000)⟩, ⟨129, true, (55851/500000)⟩, ⟨389, true, (16731/125000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨356, true, (63453/250000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨17, false, (34725116308719/100400000000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (374633457/630010000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (6813403543911531/25200400000000000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (11024724209777/20080000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨27, true, (15480616115225957/126002000000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 29, 30, 31, 34, 36, 37, 38, 40, 42, 44, 51, 52, 55, 57, 59, 60, 61, 62, 63, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 74, [8], ⟨123, true, (219899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 43, 96, 34, 94, 39, 73], ⟨169, true, (58081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [70, 83, 34, 35, 101, 87], ⟨346, true, (226539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [71, 84, 35, 36, 101, 85], ⟨356, true, (50967/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [72, 85, 36, 37, 100, 90, 83], ⟨456, true, (16739/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 86, 37, 38, 21, 89, 9], ⟨468, true, (238011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 87, 38, 39, 15, 46, 43], ⟨689, true, (93611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [73, 82, 7, 35, 104, 91, 48], ⟨378, true, (56199/500000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (56199/500000)⟩, ⟨689, true, (93611/500000)⟩, ⟨468, true, (238011/1000000)⟩, ⟨456, true, (16739/125000)⟩, ⟨356, true, (50967/200000)⟩, ⟨346, true, (226539/1000000)⟩, ⟨169, true, (58081/500000)⟩, ⟨123, true, (219899/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 83, 8, 36, 20, 84, 80], ⟨579, true, (64247/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 82, 9, 103, 115, 99, 98], ⟨247, true, (11769/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [73, 83, 10, 104, 111, 17, 16], ⟨278, true, (366849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 84, 11, 105, 110, 97, 96], ⟨347, true, (143233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [74, 39, 104, 107, 76, 88, 57], ⟨469, false, (605313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [74, 4, 36, 107, 43, 8, 16], ⟨467, true, (181759/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [75, 5, 37, 108, 30, 91, 16], ⟨478, true, (59927/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [76, 6, 38, 109, 28, 16], ⟨578, true, (21113/100000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (21113/100000)⟩, ⟨478, true, (59927/250000)⟩, ⟨467, true, (181759/1000000)⟩, ⟨469, false, (605313/1000000)⟩, ⟨347, true, (143233/500000)⟩, ⟨278, true, (366849/1000000)⟩, ⟨247, true, (11769/40000)⟩, ⟨579, true, (64247/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 47, 108, 48, 123, 15, 107], ⟨236, true, (75721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 14, 105, 0, 122, 115, 113], ⟨56, true, (141549/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 15, 106, 1, 118, 35, 33], ⟨69, true, (52603/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [74, 16, 107, 2, 18, 108], ⟨126, true, (212731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [75, 17, 108, 3, 75], ⟨346, false, (103887/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [76, 18, 109, 4, 46, 45, 99], ⟨567, true, (139607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [75, 103, 2, 5, 112, 108, 101], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 104, 3, 6, 12, 15, 57], ⟨678, true, (159557/1000000)⟩⟩]
def state12 : List Endpoint := [⟨678, true, (159557/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨567, true, (139607/1000000)⟩, ⟨346, false, (103887/250000)⟩, ⟨126, true, (212731/1000000)⟩, ⟨69, true, (52603/250000)⟩, ⟨56, true, (141549/500000)⟩, ⟨236, true, (75721/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 105, 4, 7, 46, 45, 95], ⟨679, true, (28147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 100, 45, 15, 116, 109, 66], ⟨378, true, (117893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [77, 20, 55, 114, 128, 54, 36], ⟨67, true, (78047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [77, 102, 63, 15, 109, 106], ⟨157, true, (97503/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [78, 103, 64, 16, 33, 104, 100], ⟨579, true, (33139/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [76, 63, 14, 104, 135, 133, 130], ⟨27, true, (149469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [75, 100, 65, 15, 119, 36, 69], ⟨127, true, (241267/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 65, 15, 3, 27, 112, 111], ⟨367, true, (5011/40000)⟩⟩]
def state13 : List Endpoint := [⟨367, true, (5011/40000)⟩, ⟨127, true, (241267/1000000)⟩, ⟨27, true, (149469/1000000)⟩, ⟨579, true, (33139/250000)⟩, ⟨157, true, (97503/1000000)⟩, ⟨67, true, (78047/500000)⟩, ⟨378, true, (117893/1000000)⟩, ⟨679, true, (28147/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨367, true, (5011/40000)⟩, ⟨127, true, (241267/1000000)⟩, ⟨27, true, (149469/1000000)⟩, ⟨579, true, (33139/250000)⟩, ⟨157, true, (97503/1000000)⟩, ⟨67, true, (78047/500000)⟩, ⟨378, true, (117893/1000000)⟩, ⟨679, true, (28147/250000)⟩, ⟨678, true, (159557/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨567, true, (139607/1000000)⟩, ⟨346, false, (103887/250000)⟩, ⟨126, true, (212731/1000000)⟩, ⟨69, true, (52603/250000)⟩, ⟨56, true, (141549/500000)⟩, ⟨236, true, (75721/500000)⟩, ⟨578, true, (21113/100000)⟩, ⟨478, true, (59927/250000)⟩, ⟨467, true, (181759/1000000)⟩, ⟨469, false, (605313/1000000)⟩, ⟨247, true, (11769/40000)⟩, ⟨689, true, (93611/500000)⟩, ⟨468, true, (238011/1000000)⟩, ⟨346, true, (226539/1000000)⟩, ⟨169, true, (58081/500000)⟩, ⟨18, true, (236617/500000)⟩, ⟨15, true, (308221/1000000)⟩, ⟨16, false, (171659/500000)⟩, ⟨13, true, (206067/500000)⟩, ⟨79, true, (5813/40000)⟩, ⟨369, true, (27349/250000)⟩, ⟨568, true, (73107/250000)⟩, ⟨268, true, (63003/500000)⟩, ⟨46, true, (41139/200000)⟩, ⟨168, true, (1721/10000)⟩, ⟨36, true, (111/1000)⟩, ⟨178, true, (161663/1000000)⟩, ⟨139, true, (21011/125000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨17, false, (34725116308719/100400000000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (374633457/630010000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 26, 29, 30, 43, 46, 50, 51, 55, 58, 59, 61, 62, 63, 65, 66, 70, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 133, 135, 136, 137, 138, 139] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [39, 65, 3, 16, 26, 25, 87], ⟨17, true, (196059/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [40, 66, 4, 17, 77, 39, 38], ⟨137, true, (235403/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [41, 67, 5, 18, 70, 36, 26], ⟨167, true, (20223/125000)⟩⟩, ⟨.polynomial 0, [38, 8, 3], ⟨37, true, (392369/1000000)⟩⟩, ⟨.polynomial 75, [37, 90, 26], ⟨48, true, (268353/500000)⟩⟩, ⟨.polynomial 76, [93, 4, 9], ⟨15, true, (193281/500000)⟩⟩, ⟨.polynomial 2, [20, 92, 37], ⟨58, true, (334263/500000)⟩⟩, ⟨.polynomial 77, [95, 36, 10], ⟨59, true, (370881/1000000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (370881/1000000)⟩, ⟨58, true, (334263/500000)⟩, ⟨15, true, (193281/500000)⟩, ⟨48, true, (268353/500000)⟩, ⟨37, true, (392369/1000000)⟩, ⟨167, true, (20223/125000)⟩, ⟨137, true, (235403/1000000)⟩, ⟨17, true, (196059/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [64, 96, 11], ⟨79, false, (337639/1000000)⟩⟩, ⟨.polynomial 4, [14, 95, 17], ⟨78, true, (408651/1000000)⟩⟩, ⟨.polynomial 5, [96, 23, 31], ⟨89, true, (245317/500000)⟩⟩, ⟨.polynomial 78, [26, 93, 34], ⟨234, true, (470981/1000000)⟩⟩, ⟨.polynomial 6, [27, 24, 87], ⟨123, true, (457173/1000000)⟩⟩, ⟨.polynomial 79, [25, 45, 47], ⟨128, true, (510837/1000000)⟩⟩, ⟨.polynomial 80, [83, 32, 11], ⟨146, true, (436543/1000000)⟩⟩, ⟨.polynomial 7, [84, 32, 51], ⟨148, true, (494371/1000000)⟩⟩]
def state15 : List Endpoint := [⟨148, true, (494371/1000000)⟩, ⟨146, true, (436543/1000000)⟩, ⟨128, true, (510837/1000000)⟩, ⟨123, true, (457173/1000000)⟩, ⟨234, true, (470981/1000000)⟩, ⟨89, true, (245317/500000)⟩, ⟨78, true, (408651/1000000)⟩, ⟨79, false, (337639/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [20, 26, 13], ⟨156, true, (199447/500000)⟩⟩, ⟨.polynomial 82, [27, 20, 24], ⟨569, true, (384751/1000000)⟩⟩, ⟨.polynomial 83, [113, 105, 112, 10, 76], ⟨29, true, (21371/200000)⟩⟩, ⟨.polynomial 11, [98, 93, 97, 94, 30], ⟨138, true, (167853/1000000)⟩⟩, ⟨.polynomial 12, [98, 50, 97, 94, 31], ⟨389, true, (138073/1000000)⟩⟩, ⟨.polynomial 14, [49, 88, 108, 97, 79], ⟨139, true, (183271/1000000)⟩⟩, ⟨.polynomial 84, [47, 88, 109, 58, 77], ⟨189, true, (42679/250000)⟩⟩, ⟨.polynomial 85, [102, 90, 1, 96, 68], ⟨149, true, (5971/62500)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (5971/62500)⟩, ⟨189, true, (42679/250000)⟩, ⟨139, true, (183271/1000000)⟩, ⟨389, true, (138073/1000000)⟩, ⟨138, true, (167853/1000000)⟩, ⟨29, true, (21371/200000)⟩, ⟨569, true, (384751/1000000)⟩, ⟨156, true, (199447/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [23, 89, 14, 90, 15], ⟨178, true, (83281/500000)⟩⟩, ⟨.polynomial 23, [94, 18, 0, 114, 9, 113, 83], ⟨478, true, (253823/1000000)⟩⟩, ⟨.polynomial 24, [95, 18, 92, 115, 2, 114, 84], ⟨479, true, (55323/500000)⟩⟩, ⟨.polynomial 25, [92, 21, 4, 115, 93, 20, 83], ⟨178, true, (12651/62500)⟩⟩, ⟨.polynomial 28, [111, 114, 13, 120, 110, 53, 88], ⟨126, true, (61971/250000)⟩⟩, ⟨.polynomial 87, [108, 115, 14, 119, 104, 24, 83], ⟨346, true, (6339/25000)⟩⟩, ⟨.polynomial 29, [106, 116, 13, 120, 105, 23, 84], ⟨356, true, (134031/500000)⟩⟩, ⟨.polynomial 33, [105, 127, 117, 19, 121, 113, 77], ⟨36, true, (24841/200000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (24841/200000)⟩, ⟨356, true, (134031/500000)⟩, ⟨346, true, (6339/25000)⟩, ⟨126, true, (61971/250000)⟩, ⟨178, true, (12651/62500)⟩, ⟨479, true, (55323/500000)⟩, ⟨478, true, (253823/1000000)⟩, ⟨178, true, (83281/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, true, (24841/200000)⟩, ⟨356, true, (134031/500000)⟩, ⟨346, true, (6339/25000)⟩, ⟨126, true, (61971/250000)⟩, ⟨178, true, (12651/62500)⟩, ⟨479, true, (55323/500000)⟩, ⟨478, true, (253823/1000000)⟩, ⟨189, true, (42679/250000)⟩, ⟨139, true, (183271/1000000)⟩, ⟨389, true, (138073/1000000)⟩, ⟨138, true, (167853/1000000)⟩, ⟨29, true, (21371/200000)⟩, ⟨569, true, (384751/1000000)⟩, ⟨148, true, (494371/1000000)⟩, ⟨146, true, (436543/1000000)⟩, ⟨128, true, (510837/1000000)⟩, ⟨123, true, (457173/1000000)⟩, ⟨89, true, (245317/500000)⟩, ⟨78, true, (408651/1000000)⟩, ⟨59, true, (370881/1000000)⟩, ⟨58, true, (334263/500000)⟩, ⟨15, true, (193281/500000)⟩, ⟨48, true, (268353/500000)⟩, ⟨37, true, (392369/1000000)⟩, ⟨167, true, (20223/125000)⟩, ⟨137, true, (235403/1000000)⟩, ⟨17, true, (196059/1000000)⟩, ⟨127, true, (241267/1000000)⟩, ⟨27, true, (149469/1000000)⟩, ⟨579, true, (33139/250000)⟩, ⟨378, true, (117893/1000000)⟩, ⟨678, true, (159557/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨56, true, (141549/500000)⟩, ⟨236, true, (75721/500000)⟩, ⟨469, false, (605313/1000000)⟩, ⟨247, true, (11769/40000)⟩, ⟨689, true, (93611/500000)⟩, ⟨18, true, (236617/500000)⟩, ⟨16, false, (171659/500000)⟩, ⟨13, true, (206067/500000)⟩, ⟨168, true, (1721/10000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (374633457/630010000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 38, 40, 41, 46, 47, 51, 52, 53, 57, 59, 60, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [41, 96, 86, 83, 38, 82, 49], ⟨16, true, (14877/62500)⟩⟩, ⟨.polynomial 35, [42, 97, 87, 84, 39, 83, 40], ⟨248, true, (45759/100000)⟩⟩, ⟨.polynomial 88, [33, 98, 20, 84, 88, 38, 51], ⟨67, true, (17207/100000)⟩⟩, ⟨.polynomial 89, [89, 84, 40, 99, 20, 85, 52], ⟨69, true, (238617/1000000)⟩⟩, ⟨.polynomial 36, [80, 2, 79, 87, 14, 86, 57], ⟨168, true, (22589/125000)⟩⟩, ⟨.polynomial 38, [101, 6, 87, 96, 98, 85, 57], ⟨46, true, (52853/250000)⟩⟩, ⟨.polynomial 39, [99, 16, 92, 22, 98, 82, 71], ⟨268, true, (140999/1000000)⟩⟩, ⟨.polynomial 40, [96, 32, 80, 47, 95, 86, 55], ⟨47, true, (8153/50000)⟩⟩]
def state18 : List Endpoint := [⟨47, true, (8153/50000)⟩, ⟨268, true, (140999/1000000)⟩, ⟨46, true, (52853/250000)⟩, ⟨168, true, (22589/125000)⟩, ⟨69, true, (238617/1000000)⟩, ⟨67, true, (17207/100000)⟩, ⟨248, true, (45759/100000)⟩, ⟨16, true, (14877/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 41, [2, 18, 94, 87, 30, 84, 73], ⟨468, true, (33459/125000)⟩⟩, ⟨.polynomial 42, [42, 19, 95, 86, 29, 85, 74], ⟨568, true, (313659/1000000)⟩⟩, ⟨.polynomial 44, [79, 10, 97, 11, 29, 86, 70], ⟨369, true, (129673/1000000)⟩⟩, ⟨.polynomial 45, [106, 81, 99, 94, 39, 85, 74], ⟨257, true, (41459/250000)⟩⟩, ⟨.polynomial 46, [103, 82, 100, 91, 35, 86, 75], ⟨357, true, (8761/31250)⟩⟩, ⟨.polynomial 47, [101, 26, 31, 87, 33, 83, 76], ⟨578, true, (12701/50000)⟩⟩, ⟨.polynomial 90, [46, 82, 26, 84, 85, 38, 49], ⟨157, true, (4183/40000)⟩⟩, ⟨.polynomial 91, [84, 101, 102, 5, 34, 10, 75], ⟨689, true, (38311/200000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (38311/200000)⟩, ⟨157, true, (4183/40000)⟩, ⟨578, true, (12701/50000)⟩, ⟨357, true, (8761/31250)⟩, ⟨257, true, (41459/250000)⟩, ⟨369, true, (129673/1000000)⟩, ⟨568, true, (313659/1000000)⟩, ⟨468, true, (33459/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 92, [92, 34, 15, 46, 16, 20, 81], ⟨678, true, (33329/200000)⟩⟩, ⟨.polynomial 93, [38, 84, 55, 46, 37, 85, 60], ⟨79, true, (49609/250000)⟩⟩, ⟨.polynomial 50, [101, 85, 33, 23, 16, 86, 64], ⟨279, true, (106363/500000)⟩⟩, ⟨.polynomial 55, [19, 18, 95], ⟨13, true, (455237/1000000)⟩⟩, ⟨.polynomial 94, [20, 16, 9], ⟨39, true, (98499/200000)⟩⟩, ⟨.polynomial 57, [15, 107, 12], ⟨48, true, (143021/250000)⟩⟩, ⟨.polynomial 58, [14, 4, 27], ⟨49, true, (236071/500000)⟩⟩, ⟨.polynomial 59, [111, 49, 8], ⟨15, true, (196817/500000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (196817/500000)⟩, ⟨49, true, (236071/500000)⟩, ⟨48, true, (143021/250000)⟩, ⟨39, true, (98499/200000)⟩, ⟨13, true, (455237/1000000)⟩, ⟨279, true, (106363/500000)⟩, ⟨79, true, (49609/250000)⟩, ⟨678, true, (33329/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [57, 110, 14], ⟨58, true, (689757/1000000)⟩⟩, ⟨.polynomial 61, [113, 7, 54], ⟨59, true, (52999/125000)⟩⟩, ⟨.polynomial 62, [25, 112, 21], ⟨18, true, (7996/15625)⟩⟩, ⟨.polynomial 63, [24, 113, 10], ⟨78, true, (86343/200000)⟩⟩, ⟨.polynomial 64, [114, 24, 12], ⟨89, true, (130793/250000)⟩⟩, ⟨.polynomial 65, [63, 111, 31], ⟨234, true, (249001/500000)⟩⟩, ⟨.polynomial 67, [33, 23, 25], ⟨128, true, (113919/200000)⟩⟩, ⟨.polynomial 69, [101, 37, 35], ⟨148, true, (549239/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (549239/1000000)⟩, ⟨128, true, (113919/200000)⟩, ⟨234, true, (249001/500000)⟩, ⟨89, true, (130793/250000)⟩, ⟨78, true, (86343/200000)⟩, ⟨18, true, (7996/15625)⟩, ⟨59, true, (52999/125000)⟩, ⟨58, true, (689757/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨148, true, (549239/1000000)⟩, ⟨128, true, (113919/200000)⟩, ⟨234, true, (249001/500000)⟩, ⟨89, true, (130793/250000)⟩, ⟨78, true, (86343/200000)⟩, ⟨18, true, (7996/15625)⟩, ⟨59, true, (52999/125000)⟩, ⟨58, true, (689757/1000000)⟩, ⟨15, true, (196817/500000)⟩, ⟨49, true, (236071/500000)⟩, ⟨48, true, (143021/250000)⟩, ⟨39, true, (98499/200000)⟩, ⟨13, true, (455237/1000000)⟩, ⟨279, true, (106363/500000)⟩, ⟨79, true, (49609/250000)⟩, ⟨157, true, (4183/40000)⟩, ⟨578, true, (12701/50000)⟩, ⟨357, true, (8761/31250)⟩, ⟨257, true, (41459/250000)⟩, ⟨568, true, (313659/1000000)⟩, ⟨47, true, (8153/50000)⟩, ⟨268, true, (140999/1000000)⟩, ⟨46, true, (52853/250000)⟩, ⟨168, true, (22589/125000)⟩, ⟨16, true, (14877/62500)⟩, ⟨36, true, (24841/200000)⟩, ⟨356, true, (134031/500000)⟩, ⟨346, true, (6339/25000)⟩, ⟨126, true, (61971/250000)⟩, ⟨178, true, (12651/62500)⟩, ⟨479, true, (55323/500000)⟩, ⟨478, true, (253823/1000000)⟩, ⟨189, true, (42679/250000)⟩, ⟨139, true, (183271/1000000)⟩, ⟨389, true, (138073/1000000)⟩, ⟨138, true, (167853/1000000)⟩, ⟨29, true, (21371/200000)⟩, ⟨146, true, (436543/1000000)⟩, ⟨127, true, (241267/1000000)⟩, ⟨27, true, (149469/1000000)⟩, ⟨378, true, (117893/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨56, true, (141549/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 59, 60, 62, 64, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [31, 30, 68], ⟨489, true, (457469/1000000)⟩⟩, ⟨.polynomial 95, [16, 17, 30], ⟨158, true, (561011/1000000)⟩⟩, ⟨.polynomial 73, [7, 58], ⟨17, true, (210279/1000000)⟩⟩, ⟨.polynomial 74, [5], ⟨123, true, (249001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 30, 46, 29, 91, 37, 74], ⟨169, true, (30539/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [71, 82, 29, 30, 15, 84, 5], ⟨468, true, (277941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 83, 30, 31, 10, 46, 35], ⟨678, true, (95199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 84, 31, 32, 10, 41, 39], ⟨689, true, (52729/250000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (52729/250000)⟩, ⟨678, true, (95199/500000)⟩, ⟨468, true, (277941/1000000)⟩, ⟨169, true, (30539/250000)⟩, ⟨123, true, (249001/500000)⟩, ⟨17, true, (210279/1000000)⟩, ⟨158, true, (561011/1000000)⟩, ⟨489, true, (457469/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [72, 79, 5, 28, 14, 80, 78], ⟨579, true, (28459/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 24, 6, 97, 105, 93, 92], ⟨247, true, (37051/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 25, 7, 98, 32, 51, 47], ⟨467, true, (8011/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,1, false⟩, [70, 2, 25, 99, 72, 68], ⟨17, false, (172553/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [71, 3, 26, 100, 22, 85, 11], ⟨478, true, (68557/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 36, 99, 37, 110, 9, 98], ⟨236, true, (3209/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [68, 41, 96, 0, 50, 25, 23], ⟨69, true, (1/4)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [69, 42, 97, 1, 69], ⟨346, false, (20327/50000)⟩⟩]
def state23 : List Endpoint := [⟨346, false, (20327/50000)⟩, ⟨69, true, (1/4)⟩, ⟨236, true, (3209/20000)⟩, ⟨478, true, (68557/250000)⟩, ⟨17, false, (172553/500000)⟩, ⟨467, true, (8011/40000)⟩, ⟨247, true, (37051/125000)⟩, ⟨579, true, (28459/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 43, 98, 2, 34, 33, 90], ⟨567, true, (73691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 88, 55, 7, 102, 96, 52], ⟨378, true, (118313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 12, 39, 100, 113, 107, 25], ⟨56, true, (1147/4000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 13, 40, 101, 58, 39, 23], ⟨67, true, (12009/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [67, 49, 7, 91, 116, 114, 112], ⟨27, true, (32157/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [66, 89, 51, 8, 101, 56, 54], ⟨137, true, (241493/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [67, 90, 52, 9, 59, 45, 17], ⟨167, true, (10941/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [66, 91, 14, 39, 31, 28, 110], ⟨17, true, (221123/1000000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (221123/1000000)⟩, ⟨167, true, (10941/62500)⟩, ⟨137, true, (241493/1000000)⟩, ⟨27, true, (32157/200000)⟩, ⟨67, true, (12009/62500)⟩, ⟨56, true, (1147/4000)⟩, ⟨378, true, (118313/1000000)⟩, ⟨567, true, (73691/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 96, [44, 0, 95], ⟨14, true, (477183/1000000)⟩⟩, ⟨.polynomial 75, [47, 111, 19], ⟨48, true, (582353/1000000)⟩⟩, ⟨.polynomial 76, [114, 2, 41], ⟨15, true, (209349/500000)⟩⟩, ⟨.polynomial 2, [8, 113, 46], ⟨58, true, (693409/1000000)⟩⟩, ⟨.polynomial 77, [116, 42, 19], ⟨59, true, (433731/1000000)⟩⟩, ⟨.polynomial 4, [9, 115, 22], ⟨78, true, (237771/500000)⟩⟩, ⟨.polynomial 5, [116, 15, 22], ⟨89, true, (138479/250000)⟩⟩, ⟨.polynomial 78, [17, 113, 58], ⟨234, true, (50701/100000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (50701/100000)⟩, ⟨89, true, (138479/250000)⟩, ⟨78, true, (237771/500000)⟩, ⟨59, true, (433731/1000000)⟩, ⟨58, true, (693409/1000000)⟩, ⟨15, true, (209349/500000)⟩, ⟨48, true, (582353/1000000)⟩, ⟨14, true, (477183/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨234, true, (50701/100000)⟩, ⟨89, true, (138479/250000)⟩, ⟨78, true, (237771/500000)⟩, ⟨59, true, (433731/1000000)⟩, ⟨58, true, (693409/1000000)⟩, ⟨15, true, (209349/500000)⟩, ⟨48, true, (582353/1000000)⟩, ⟨14, true, (477183/1000000)⟩, ⟨17, true, (221123/1000000)⟩, ⟨167, true, (10941/62500)⟩, ⟨137, true, (241493/1000000)⟩, ⟨27, true, (32157/200000)⟩, ⟨56, true, (1147/4000)⟩, ⟨378, true, (118313/1000000)⟩, ⟨567, true, (73691/500000)⟩, ⟨346, false, (20327/50000)⟩, ⟨236, true, (3209/20000)⟩, ⟨478, true, (68557/250000)⟩, ⟨17, false, (172553/500000)⟩, ⟨467, true, (8011/40000)⟩, ⟨247, true, (37051/125000)⟩, ⟨579, true, (28459/200000)⟩, ⟨689, true, (52729/250000)⟩, ⟨678, true, (95199/500000)⟩, ⟨468, true, (277941/1000000)⟩, ⟨158, true, (561011/1000000)⟩, ⟨128, true, (113919/200000)⟩, ⟨18, true, (7996/15625)⟩, ⟨13, true, (455237/1000000)⟩, ⟨279, true, (106363/500000)⟩, ⟨157, true, (4183/40000)⟩, ⟨268, true, (140999/1000000)⟩, ⟨168, true, (22589/125000)⟩, ⟨126, true, (61971/250000)⟩, ⟨178, true, (12651/62500)⟩, ⟨479, true, (55323/500000)⟩, ⟨139, true, (183271/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (2731499730692627/25200400000000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 33, 37, 44, 45, 47, 53, 55, 60, 61, 62, 65, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [16, 33, 71], ⟨123, true, (250667/500000)⟩⟩, ⟨.polynomial 97, [77, 32, 25], ⟨248, true, (25597/50000)⟩⟩, ⟨.polynomial 98, [22, 31, 37], ⟨249, true, (30989/50000)⟩⟩, ⟨.polynomial 80, [68, 22, 12], ⟨146, true, (468331/1000000)⟩⟩, ⟨.polynomial 7, [69, 21, 38], ⟨148, true, (142411/250000)⟩⟩, ⟨.polynomial 99, [22, 40, 67], ⟨489, true, (238937/500000)⟩⟩, ⟨.polynomial 81, [36, 20, 15], ⟨156, true, (427013/1000000)⟩⟩, ⟨.polynomial 83, [96, 88, 95, 10, 63], ⟨29, true, (23507/200000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (23507/200000)⟩, ⟨156, true, (427013/1000000)⟩, ⟨489, true, (238937/500000)⟩, ⟨148, true, (142411/250000)⟩, ⟨146, true, (468331/1000000)⟩, ⟨249, true, (30989/50000)⟩, ⟨248, true, (25597/50000)⟩, ⟨123, true, (250667/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [82, 78, 81, 79, 23], ⟨138, true, (171573/1000000)⟩⟩, ⟨.polynomial 100, [97, 45, 90, 8, 70], ⟨129, true, (116327/1000000)⟩⟩, ⟨.polynomial 14, [38, 74, 91, 82, 66], ⟨139, true, (38119/200000)⟩⟩, ⟨.polynomial 101, [18, 75, 92, 80, 67], ⟨149, true, (25517/250000)⟩⟩, ⟨.polynomial 84, [39, 75, 93, 46, 30], ⟨189, true, (192453/1000000)⟩⟩, ⟨.polynomial 102, [97, 80, 17, 86, 71], ⟨358, true, (24757/250000)⟩⟩, ⟨.polynomial 103, [87, 36, 84, 8, 55], ⟨389, true, (153589/1000000)⟩⟩, ⟨.polynomial 104, [89, 97, 80, 100, 25, 98, 71], ⟨347, true, (312833/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (312833/1000000)⟩, ⟨389, true, (153589/1000000)⟩, ⟨358, true, (24757/250000)⟩, ⟨189, true, (192453/1000000)⟩, ⟨149, true, (25517/250000)⟩, ⟨139, true, (38119/200000)⟩, ⟨129, true, (116327/1000000)⟩, ⟨138, true, (171573/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [81, 20, 50, 99, 11, 98, 72], ⟨478, true, (4421/15625)⟩⟩, ⟨.polynomial 24, [82, 20, 80, 100, 5, 99, 73], ⟨479, true, (24487/200000)⟩⟩, ⟨.polynomial 25, [80, 23, 5, 100, 81, 22, 72], ⟨178, true, (215421/1000000)⟩⟩, ⟨.polynomial 28, [96, 99, 15, 105, 95, 46, 77], ⟨126, true, (130263/500000)⟩⟩, ⟨.polynomial 29, [92, 100, 13, 104, 91, 24, 73], ⟨356, true, (276649/1000000)⟩⟩, ⟨.polynomial 33, [91, 111, 101, 21, 105, 97, 66], ⟨36, true, (129281/1000000)⟩⟩, ⟨.polynomial 35, [54, 112, 102, 99, 49, 98, 67], ⟨16, true, (1237/5000)⟩⟩, ⟨.polynomial 88, [46, 113, 25, 99, 103, 43, 68], ⟨67, true, (195919/1000000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (195919/1000000)⟩, ⟨16, true, (1237/5000)⟩, ⟨36, true, (129281/1000000)⟩, ⟨356, true, (276649/1000000)⟩, ⟨126, true, (130263/500000)⟩, ⟨178, true, (215421/1000000)⟩, ⟨479, true, (24487/200000)⟩, ⟨478, true, (4421/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 89, [104, 21, 46, 114, 25, 100, 69], ⟨69, true, (1637/6250)⟩⟩, ⟨.polynomial 36, [96, 23, 95, 102, 16, 101, 74], ⟨168, true, (37779/200000)⟩⟩, ⟨.polynomial 38, [116, 5, 102, 111, 113, 101, 74], ⟨46, true, (214857/1000000)⟩⟩, ⟨.polynomial 39, [114, 18, 107, 26, 113, 98, 88], ⟨268, true, (149203/1000000)⟩⟩, ⟨.polynomial 41, [1, 19, 108, 102, 34, 99, 89], ⟨468, true, (138973/500000)⟩⟩, ⟨.polynomial 42, [41, 20, 109, 101, 33, 100, 90], ⟨568, true, (80239/250000)⟩⟩, ⟨.polynomial 105, [37, 100, 25, 8, 36, 101, 83], ⟨346, true, (34467/125000)⟩⟩, ⟨.polynomial 106, [36, 101, 56, 9, 35, 102, 84], ⟨356, true, (281779/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (281779/1000000)⟩, ⟨346, true, (34467/125000)⟩, ⟨568, true, (80239/250000)⟩, ⟨468, true, (138973/500000)⟩, ⟨268, true, (149203/1000000)⟩, ⟨46, true, (214857/1000000)⟩, ⟨168, true, (37779/200000)⟩, ⟨69, true, (1637/6250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨356, true, (281779/1000000)⟩, ⟨346, true, (34467/125000)⟩, ⟨568, true, (80239/250000)⟩, ⟨468, true, (138973/500000)⟩, ⟨268, true, (149203/1000000)⟩, ⟨46, true, (214857/1000000)⟩, ⟨168, true, (37779/200000)⟩, ⟨69, true, (1637/6250)⟩, ⟨67, true, (195919/1000000)⟩, ⟨16, true, (1237/5000)⟩, ⟨36, true, (129281/1000000)⟩, ⟨126, true, (130263/500000)⟩, ⟨178, true, (215421/1000000)⟩, ⟨479, true, (24487/200000)⟩, ⟨478, true, (4421/15625)⟩, ⟨347, true, (312833/1000000)⟩, ⟨389, true, (153589/1000000)⟩, ⟨358, true, (24757/250000)⟩, ⟨189, true, (192453/1000000)⟩, ⟨139, true, (38119/200000)⟩, ⟨129, true, (116327/1000000)⟩, ⟨138, true, (171573/1000000)⟩, ⟨29, true, (23507/200000)⟩, ⟨148, true, (142411/250000)⟩, ⟨146, true, (468331/1000000)⟩, ⟨248, true, (25597/50000)⟩, ⟨78, true, (237771/500000)⟩, ⟨59, true, (433731/1000000)⟩, ⟨58, true, (693409/1000000)⟩, ⟨15, true, (209349/500000)⟩, ⟨17, true, (221123/1000000)⟩, ⟨167, true, (10941/62500)⟩, ⟨27, true, (32157/200000)⟩, ⟨56, true, (1147/4000)⟩, ⟨378, true, (118313/1000000)⟩, ⟨236, true, (3209/20000)⟩, ⟨247, true, (37051/125000)⟩, ⟨579, true, (28459/200000)⟩, ⟨678, true, (95199/500000)⟩, ⟨128, true, (113919/200000)⟩, ⟨18, true, (7996/15625)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨19, false, (20182839646510911/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 30, 34, 35, 36, 37, 40, 41, 43, 44, 45, 48, 52, 53, 55, 58, 59, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [66, 10, 83, 0, 27, 73, 58], ⟨369, true, (71773/500000)⟩⟩, ⟨.polynomial 47, [85, 24, 27, 72, 29, 68, 62], ⟨578, true, (141083/500000)⟩⟩, ⟨.polynomial 107, [87, 67, 70, 32, 29, 69, 61], ⟨157, true, (55939/500000)⟩⟩, ⟨.polynomial 108, [88, 15, 73, 43, 87, 26, 46], ⟨47, true, (34633/200000)⟩⟩, ⟨.polynomial 91, [70, 86, 87, 6, 31, 10, 62], ⟨689, true, (3438/15625)⟩⟩, ⟨.polynomial 93, [34, 69, 45, 42, 33, 70, 48], ⟨79, true, (13589/62500)⟩⟩, ⟨.polynomial 50, [85, 70, 45, 19, 31, 71, 51], ⟨279, true, (23699/100000)⟩⟩, ⟨.polynomial 51, [83, 71, 28, 20, 82, 72, 52], ⟨379, true, (12053/100000)⟩⟩]
def state30 : List Endpoint := [⟨379, true, (12053/100000)⟩, ⟨279, true, (23699/100000)⟩, ⟨79, true, (13589/62500)⟩, ⟨689, true, (3438/15625)⟩, ⟨47, true, (34633/200000)⟩, ⟨157, true, (55939/500000)⟩, ⟨578, true, (141083/500000)⟩, ⟨369, true, (71773/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 109, [18, 13, 9], ⟨34, true, (309937/500000)⟩⟩, ⟨.polynomial 55, [19, 18, 82], ⟨13, true, (469681/1000000)⟩⟩, ⟨.polynomial 94, [20, 17, 9], ⟨39, true, (534747/1000000)⟩⟩, ⟨.polynomial 57, [16, 93, 14], ⟨48, true, (585803/1000000)⟩⟩, ⟨.polynomial 58, [8, 6, 25], ⟨49, true, (8016/15625)⟩⟩, ⟨.polynomial 59, [97, 43, 10], ⟨15, true, (426001/1000000)⟩⟩, ⟨.polynomial 60, [47, 96, 16], ⟨58, true, (350353/500000)⟩⟩, ⟨.polynomial 61, [99, 9, 52], ⟨59, true, (452719/1000000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (452719/1000000)⟩, ⟨58, true, (350353/500000)⟩, ⟨15, true, (426001/1000000)⟩, ⟨49, true, (8016/15625)⟩, ⟨48, true, (585803/1000000)⟩, ⟨39, true, (534747/1000000)⟩, ⟨13, true, (469681/1000000)⟩, ⟨34, true, (309937/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [25, 98, 22], ⟨18, true, (105859/200000)⟩⟩, ⟨.polynomial 63, [25, 99, 55], ⟨78, true, (479317/1000000)⟩⟩, ⟨.polynomial 64, [100, 25, 13], ⟨89, true, (71869/125000)⟩⟩, ⟨.polynomial 65, [54, 97, 20], ⟨234, true, (264593/500000)⟩⟩, ⟨.polynomial 110, [56, 13, 33], ⟨249, true, (655833/1000000)⟩⟩, ⟨.polynomial 67, [32, 25, 27], ⟨128, true, (18707/31250)⟩⟩, ⟨.polynomial 111, [37, 14, 35], ⟨349, true, (277899/500000)⟩⟩, ⟨.polynomial 69, [90, 37, 35], ⟨148, true, (118273/200000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (118273/200000)⟩, ⟨349, true, (277899/500000)⟩, ⟨128, true, (18707/31250)⟩, ⟨249, true, (655833/1000000)⟩, ⟨234, true, (264593/500000)⟩, ⟨89, true, (71869/125000)⟩, ⟨78, true, (479317/1000000)⟩, ⟨18, true, (105859/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 71, [38, 37, 88], ⟨489, true, (498379/1000000)⟩⟩, ⟨.polynomial 95, [22, 23, 37], ⟨158, true, (121893/200000)⟩⟩, ⟨.polynomial 74, [6], ⟨123, true, (264593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 100, 36, 37, 15, 102, 3], ⟨468, true, (147227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [91, 101, 37, 38, 13, 45, 2], ⟨568, true, (160917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 102, 38, 39, 11, 63, 41], ⟨678, true, (6331/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [93, 103, 39, 40, 11, 46, 48], ⟨689, true, (117183/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [92, 98, 61, 27, 15, 99, 97], ⟨579, true, (73287/500000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (73287/500000)⟩, ⟨689, true, (117183/500000)⟩, ⟨678, true, (6331/31250)⟩, ⟨568, true, (160917/500000)⟩, ⟨468, true, (147227/500000)⟩, ⟨123, true, (264593/500000)⟩, ⟨158, true, (121893/200000)⟩, ⟨489, true, (498379/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [90, 29, 62, 116, 37, 73, 56], ⟨467, true, (207411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 4, 115, 66, 116, 99, 51], ⟨169, true, (15767/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,1, false⟩, [90, 2, 28, 118, 92, 88], ⟨17, false, (85237/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [91, 3, 29, 119, 125, 115, 14], ⟨247, true, (150581/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [92, 4, 30, 120, 27, 113, 13], ⟨347, true, (40509/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [93, 5, 31, 121, 25, 106, 12], ⟨478, true, (144097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [93, 44, 120, 47, 129, 11, 119], ⟨236, true, (165417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [94, 45, 121, 48, 100, 84], ⟨146, false, (601957/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, false, (601957/1000000)⟩, ⟨236, true, (165417/1000000)⟩, ⟨478, true, (144097/500000)⟩, ⟨347, true, (40509/125000)⟩, ⟨247, true, (150581/500000)⟩, ⟨17, false, (85237/250000)⟩, ⟨169, true, (15767/125000)⟩, ⟨467, true, (207411/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨146, false, (601957/1000000)⟩, ⟨236, true, (165417/1000000)⟩, ⟨478, true, (144097/500000)⟩, ⟨347, true, (40509/125000)⟩, ⟨247, true, (150581/500000)⟩, ⟨17, false, (85237/250000)⟩, ⟨169, true, (15767/125000)⟩, ⟨467, true, (207411/1000000)⟩, ⟨579, true, (73287/500000)⟩, ⟨689, true, (117183/500000)⟩, ⟨678, true, (6331/31250)⟩, ⟨568, true, (160917/500000)⟩, ⟨468, true, (147227/500000)⟩, ⟨123, true, (264593/500000)⟩, ⟨158, true, (121893/200000)⟩, ⟨128, true, (18707/31250)⟩, ⟨78, true, (479317/1000000)⟩, ⟨18, true, (105859/200000)⟩, ⟨58, true, (350353/500000)⟩, ⟨15, true, (426001/1000000)⟩, ⟨49, true, (8016/15625)⟩, ⟨48, true, (585803/1000000)⟩, ⟨39, true, (534747/1000000)⟩, ⟨13, true, (469681/1000000)⟩, ⟨379, true, (12053/100000)⟩, ⟨279, true, (23699/100000)⟩, ⟨79, true, (13589/62500)⟩, ⟨47, true, (34633/200000)⟩, ⟨157, true, (55939/500000)⟩, ⟨578, true, (141083/500000)⟩, ⟨369, true, (71773/500000)⟩, ⟨346, true, (34467/125000)⟩, ⟨268, true, (149203/1000000)⟩, ⟨168, true, (37779/200000)⟩, ⟨178, true, (215421/1000000)⟩, ⟨479, true, (24487/200000)⟩, ⟨139, true, (38119/200000)⟩, ⟨129, true, (116327/1000000)⟩, ⟨138, true, (171573/1000000)⟩, ⟨29, true, (23507/200000)⟩, ⟨146, true, (468331/1000000)⟩, ⟨167, true, (10941/62500)⟩, ⟨27, true, (32157/200000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 41, 44, 46, 52, 53, 59, 60, 61, 62, 64, 71, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [53, 31, 78, 1, 39, 22, 20], ⟨69, true, (34431/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [54, 32, 79, 2, 54], ⟨346, false, (401573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,4, true⟩, [52, 14, 34, 80, 92, 23], ⟨46, true, (108657/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [53, 15, 35, 81, 92, 88, 21], ⟨56, true, (2321/8000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 16, 36, 82, 46, 31, 20], ⟨67, true, (52117/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 46, 12, 73, 81, 43, 78], ⟨378, true, (120073/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [53, 40, 8, 74, 96, 94, 92], ⟨27, true, (32879/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [53, 72, 42, 9, 86, 22, 44], ⟨127, true, (278261/1000000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (278261/1000000)⟩, ⟨27, true, (32879/200000)⟩, ⟨378, true, (120073/1000000)⟩, ⟨67, true, (52117/250000)⟩, ⟨56, true, (2321/8000)⟩, ⟨46, true, (108657/500000)⟩, ⟨346, false, (401573/1000000)⟩, ⟨69, true, (34431/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [54, 73, 43, 10, 48, 41, 14], ⟨167, true, (184651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [53, 74, 17, 38, 28, 26, 92], ⟨17, true, (57979/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [54, 75, 18, 39, 85, 48, 46], ⟨137, true, (3856/15625)⟩⟩, ⟨.polynomial 96, [38, 1, 79], ⟨14, true, (498081/1000000)⟩⟩, ⟨.polynomial 75, [9, 94, 24], ⟨48, true, (18899/31250)⟩⟩, ⟨.polynomial 76, [97, 3, 41], ⟨15, true, (218397/500000)⟩⟩, ⟨.polynomial 2, [10, 96, 25], ⟨58, true, (704959/1000000)⟩⟩, ⟨.polynomial 77, [99, 41, 23], ⟨59, true, (228499/500000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (228499/500000)⟩, ⟨58, true, (704959/1000000)⟩, ⟨15, true, (218397/500000)⟩, ⟨48, true, (18899/31250)⟩, ⟨14, true, (498081/1000000)⟩, ⟨137, true, (3856/15625)⟩, ⟨17, true, (57979/250000)⟩, ⟨167, true, (184651/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [11, 98, 26], ⟨78, true, (25203/50000)⟩⟩, ⟨.polynomial 5, [99, 16, 26], ⟨89, true, (301407/500000)⟩⟩, ⟨.polynomial 78, [19, 96, 49], ⟨234, true, (534153/1000000)⟩⟩, ⟨.polynomial 112, [23, 11, 87], ⟨124, true, (672423/1000000)⟩⟩, ⟨.polynomial 97, [98, 52, 32], ⟨248, true, (536657/1000000)⟩⟩, ⟨.polynomial 98, [25, 46, 56], ⟨249, true, (660587/1000000)⟩⟩, ⟨.polynomial 113, [25, 11, 90], ⟨134, true, (41491/62500)⟩⟩, ⟨.polynomial 114, [26, 47, 58], ⟨349, true, (567037/1000000)⟩⟩]
def state37 : List Endpoint := [⟨349, true, (567037/1000000)⟩, ⟨134, true, (41491/62500)⟩, ⟨249, true, (660587/1000000)⟩, ⟨248, true, (536657/1000000)⟩, ⟨124, true, (672423/1000000)⟩, ⟨234, true, (534153/1000000)⟩, ⟨89, true, (301407/500000)⟩, ⟨78, true, (25203/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 80, [92, 31, 15], ⟨146, true, (242531/500000)⟩⟩, ⟨.polynomial 7, [93, 27, 59], ⟨148, true, (119323/200000)⟩⟩, ⟨.polynomial 115, [55, 34, 91], ⟨589, true, (26087/50000)⟩⟩, ⟨.polynomial 83, [116, 110, 115, 11, 86], ⟨29, true, (7593/62500)⟩⟩, ⟨.polynomial 11, [5, 101, 104, 102, 26], ⟨138, true, (175279/1000000)⟩⟩, ⟨.polynomial 12, [105, 59, 5, 102, 27], ⟨389, true, (164563/1000000)⟩⟩, ⟨.polynomial 116, [120, 5, 18, 108, 81], ⟨46, true, (220017/1000000)⟩⟩, ⟨.polynomial 100, [119, 67, 114, 44, 95], ⟨129, true, (1911/15625)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (1911/15625)⟩, ⟨46, true, (220017/1000000)⟩, ⟨389, true, (164563/1000000)⟩, ⟨138, true, (175279/1000000)⟩, ⟨29, true, (7593/62500)⟩, ⟨589, true, (26087/50000)⟩, ⟨148, true, (119323/200000)⟩, ⟨146, true, (242531/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨129, true, (1911/15625)⟩, ⟨46, true, (220017/1000000)⟩, ⟨389, true, (164563/1000000)⟩, ⟨138, true, (175279/1000000)⟩, ⟨29, true, (7593/62500)⟩, ⟨589, true, (26087/50000)⟩, ⟨148, true, (119323/200000)⟩, ⟨146, true, (242531/500000)⟩, ⟨249, true, (660587/1000000)⟩, ⟨248, true, (536657/1000000)⟩, ⟨124, true, (672423/1000000)⟩, ⟨234, true, (534153/1000000)⟩, ⟨89, true, (301407/500000)⟩, ⟨78, true, (25203/50000)⟩, ⟨59, true, (228499/500000)⟩, ⟨58, true, (704959/1000000)⟩, ⟨15, true, (218397/500000)⟩, ⟨48, true, (18899/31250)⟩, ⟨14, true, (498081/1000000)⟩, ⟨137, true, (3856/15625)⟩, ⟨17, true, (57979/250000)⟩, ⟨167, true, (184651/1000000)⟩, ⟨27, true, (32879/200000)⟩, ⟨378, true, (120073/1000000)⟩, ⟨67, true, (52117/250000)⟩, ⟨56, true, (2321/8000)⟩, ⟨236, true, (165417/1000000)⟩, ⟨347, true, (40509/125000)⟩, ⟨247, true, (150581/500000)⟩, ⟨17, false, (85237/250000)⟩, ⟨579, true, (73287/500000)⟩, ⟨689, true, (117183/500000)⟩, ⟨468, true, (147227/500000)⟩, ⟨123, true, (264593/500000)⟩, ⟨158, true, (121893/200000)⟩, ⟨128, true, (18707/31250)⟩, ⟨18, true, (105859/200000)⟩, ⟨13, true, (469681/1000000)⟩, ⟨279, true, (23699/100000)⟩, ⟨168, true, (37779/200000)⟩, ⟨178, true, (215421/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 33, 35, 36, 37, 40, 41, 44, 45, 46, 47, 49, 55, 57, 65, 66, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 117, [37, 63, 79, 19, 29], ⟨139, true, (195429/1000000)⟩⟩, ⟨.polynomial 101, [19, 65, 80, 70, 57], ⟨149, true, (105619/1000000)⟩⟩, ⟨.polynomial 84, [38, 65, 81, 42, 31], ⟨189, true, (40627/200000)⟩⟩, ⟨.polynomial 118, [85, 76, 20, 80, 51], ⟨38, true, (111539/1000000)⟩⟩, ⟨.polynomial 102, [0, 71, 19, 77, 62], ⟨358, true, (100843/1000000)⟩⟩, ⟨.polynomial 23, [70, 20, 45, 86, 11, 85, 61], ⟨478, true, (7347/25000)⟩⟩, ⟨.polynomial 24, [71, 20, 69, 87, 4, 86, 62], ⟨479, true, (7937/62500)⟩⟩, ⟨.polynomial 25, [69, 23, 4, 87, 70, 22, 61], ⟨178, true, (694/3125)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (694/3125)⟩, ⟨479, true, (7937/62500)⟩, ⟨478, true, (7347/25000)⟩, ⟨358, true, (100843/1000000)⟩, ⟨38, true, (111539/1000000)⟩, ⟨189, true, (40627/200000)⟩, ⟨149, true, (105619/1000000)⟩, ⟨139, true, (195429/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [84, 86, 49, 90, 83, 23, 66], ⟨256, true, (72447/500000)⟩⟩, ⟨.polynomial 28, [19, 87, 16, 91, 84, 45, 67], ⟨126, true, (268747/1000000)⟩⟩, ⟨.polynomial 33, [80, 96, 88, 21, 6, 85, 58], ⟨36, true, (2671/20000)⟩⟩, ⟨.polynomial 35, [50, 97, 89, 21, 47, 86, 59], ⟨16, true, (25579/100000)⟩⟩, ⟨.polynomial 89, [90, 20, 43, 98, 24, 87, 60], ⟨69, true, (142647/500000)⟩⟩, ⟨.polynomial 36, [84, 22, 83, 23, 16, 88, 63], ⟨168, true, (195071/1000000)⟩⟩, ⟨.polynomial 39, [97, 17, 92, 47, 96, 85, 75], ⟨268, true, (154633/1000000)⟩⟩, ⟨.polynomial 42, [40, 18, 93, 87, 30, 86, 76], ⟨568, true, (325941/1000000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (325941/1000000)⟩, ⟨268, true, (154633/1000000)⟩, ⟨168, true, (195071/1000000)⟩, ⟨69, true, (142647/500000)⟩, ⟨16, true, (25579/100000)⟩, ⟨36, true, (2671/20000)⟩, ⟨126, true, (268747/1000000)⟩, ⟨256, true, (72447/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 105, [34, 86, 22, 5, 33, 87, 69], ⟨346, true, (5837/20000)⟩⟩, ⟨.polynomial 106, [33, 87, 51, 6, 32, 88, 70], ⟨356, true, (37549/125000)⟩⟩, ⟨.polynomial 44, [82, 7, 97, 0, 32, 89, 74], ⟨369, true, (37847/250000)⟩⟩, ⟨.polynomial 47, [99, 25, 32, 88, 34, 84, 78], ⟨578, true, (36693/125000)⟩⟩, ⟨.polynomial 108, [101, 12, 88, 56, 100, 26, 63], ⟨47, true, (179791/1000000)⟩⟩, ⟨.polynomial 93, [37, 83, 57, 51, 36, 84, 64], ⟨79, true, (2267/10000)⟩⟩, ⟨.polynomial 119, [33, 84, 95, 60, 99, 15, 70], ⟨379, true, (126557/1000000)⟩⟩, ⟨.polynomial 50, [33, 85, 58, 16, 32, 86, 68], ⟨279, true, (250289/1000000)⟩⟩]
def state41 : List Endpoint := [⟨279, true, (250289/1000000)⟩, ⟨379, true, (126557/1000000)⟩, ⟨79, true, (2267/10000)⟩, ⟨47, true, (179791/1000000)⟩, ⟨578, true, (36693/125000)⟩, ⟨369, true, (37847/250000)⟩, ⟨356, true, (37549/125000)⟩, ⟨346, true, (5837/20000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 120, [93, 86, 89, 29, 92, 21, 68], ⟨157, true, (116857/1000000)⟩⟩, ⟨.polynomial 109, [14, 26, 8], ⟨34, true, (645417/1000000)⟩⟩, ⟨.polynomial 121, [15, 51, 8], ⟨35, true, (724067/1000000)⟩⟩, ⟨.polynomial 94, [16, 14, 8], ⟨39, true, (71279/125000)⟩⟩, ⟨.polynomial 57, [29, 106, 60], ⟨48, true, (607471/1000000)⟩⟩, ⟨.polynomial 58, [8, 7, 22], ⟨49, true, (533483/1000000)⟩⟩, ⟨.polynomial 59, [110, 50, 5], ⟨15, true, (441773/1000000)⟩⟩, ⟨.polynomial 59, [87, 111, 6], ⟨17, false, (337461/1000000)⟩⟩]
def state42 : List Endpoint := [⟨17, false, (337461/1000000)⟩, ⟨15, true, (441773/1000000)⟩, ⟨49, true, (533483/1000000)⟩, ⟨48, true, (607471/1000000)⟩, ⟨39, true, (71279/125000)⟩, ⟨35, true, (724067/1000000)⟩, ⟨34, true, (645417/1000000)⟩, ⟨157, true, (116857/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [57, 110, 16], ⟨58, true, (354533/500000)⟩⟩, ⟨.polynomial 61, [113, 11, 63], ⟨59, true, (233137/500000)⟩⟩, ⟨.polynomial 62, [22, 112, 20], ⟨18, true, (543861/1000000)⟩⟩, ⟨.polynomial 64, [113, 22, 66], ⟨89, true, (30633/50000)⟩⟩, ⟨.polynomial 65, [62, 111, 19], ⟨234, true, (550267/1000000)⟩⟩, ⟨.polynomial 122, [112, 85, 22], ⟨468, false, (412357/1000000)⟩⟩, ⟨.polynomial 110, [66, 14, 31], ⟨249, true, (678443/1000000)⟩⟩, ⟨.polynomial 67, [29, 24, 25], ⟨128, true, (618451/1000000)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (618451/1000000)⟩, ⟨249, true, (678443/1000000)⟩, ⟨468, false, (412357/1000000)⟩, ⟨234, true, (550267/1000000)⟩, ⟨89, true, (30633/50000)⟩, ⟨18, true, (543861/1000000)⟩, ⟨59, true, (233137/500000)⟩, ⟨58, true, (354533/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨128, true, (618451/1000000)⟩, ⟨249, true, (678443/1000000)⟩, ⟨468, false, (412357/1000000)⟩, ⟨234, true, (550267/1000000)⟩, ⟨89, true, (30633/50000)⟩, ⟨18, true, (543861/1000000)⟩, ⟨59, true, (233137/500000)⟩, ⟨58, true, (354533/500000)⟩, ⟨17, false, (337461/1000000)⟩, ⟨15, true, (441773/1000000)⟩, ⟨49, true, (533483/1000000)⟩, ⟨48, true, (607471/1000000)⟩, ⟨39, true, (71279/125000)⟩, ⟨35, true, (724067/1000000)⟩, ⟨34, true, (645417/1000000)⟩, ⟨157, true, (116857/1000000)⟩, ⟨279, true, (250289/1000000)⟩, ⟨379, true, (126557/1000000)⟩, ⟨79, true, (2267/10000)⟩, ⟨47, true, (179791/1000000)⟩, ⟨578, true, (36693/125000)⟩, ⟨369, true, (37847/250000)⟩, ⟨356, true, (37549/125000)⟩, ⟨346, true, (5837/20000)⟩, ⟨268, true, (154633/1000000)⟩, ⟨168, true, (195071/1000000)⟩, ⟨16, true, (25579/100000)⟩, ⟨36, true, (2671/20000)⟩, ⟨256, true, (72447/500000)⟩, ⟨178, true, (694/3125)⟩, ⟨479, true, (7937/62500)⟩, ⟨478, true, (7347/25000)⟩, ⟨358, true, (100843/1000000)⟩, ⟨189, true, (40627/200000)⟩, ⟨139, true, (195429/1000000)⟩, ⟨129, true, (1911/15625)⟩, ⟨46, true, (220017/1000000)⟩, ⟨389, true, (164563/1000000)⟩, ⟨138, true, (175279/1000000)⟩, ⟨29, true, (7593/62500)⟩, ⟨146, true, (242531/500000)⟩, ⟨124, true, (672423/1000000)⟩, ⟨78, true, (25203/50000)⟩, ⟨17, true, (57979/250000)⟩, ⟨167, true, (184651/1000000)⟩, ⟨27, true, (32879/200000)⟩, ⟨378, true, (120073/1000000)⟩, ⟨67, true, (52117/250000)⟩, ⟨347, true, (40509/125000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 47, 50, 53, 60, 61, 62, 63, 64, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 111, [48, 17, 30], ⟨349, true, (577621/1000000)⟩⟩, ⟨.polynomial 69, [74, 32, 30], ⟨148, true, (1903/3125)⟩⟩, ⟨.polynomial 71, [33, 32, 72], ⟨489, true, (32117/62500)⟩⟩, ⟨.polynomial 95, [18, 23, 32], ⟨158, true, (632481/1000000)⟩⟩, ⟨.polynomial 74, [7], ⟨123, true, (550267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 84, 31, 32, 16, 85, 3], ⟨468, true, (306317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 85, 32, 33, 13, 38, 2], ⟨568, true, (83479/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 86, 33, 34, 49, 53, 36], ⟨678, true, (21021/100000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (21021/100000)⟩, ⟨568, true, (83479/250000)⟩, ⟨468, true, (306317/1000000)⟩, ⟨123, true, (550267/1000000)⟩, ⟨158, true, (632481/1000000)⟩, ⟨489, true, (32117/62500)⟩, ⟨148, true, (1903/3125)⟩, ⟨349, true, (577621/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 87, 34, 35, 12, 45, 41], ⟨689, true, (50023/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [76, 82, 52, 28, 15, 83, 81], ⟨579, true, (148593/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 25, 53, 97, 46, 59, 50], ⟨467, true, (212091/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,9, false⟩, [73, 1, 29, 98, 73], ⟨79, false, (160801/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 2, 30, 99, 105, 95, 13], ⟨247, true, (61053/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [75, 3, 31, 100, 27, 94, 12], ⟨347, true, (168097/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [76, 4, 32, 101, 25, 89, 11], ⟨478, true, (74559/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [76, 40, 100, 41, 109, 10, 99], ⟨236, true, (168801/1000000)⟩⟩]
def state45 : List Endpoint := [⟨236, true, (168801/1000000)⟩, ⟨478, true, (74559/250000)⟩, ⟨347, true, (168097/500000)⟩, ⟨247, true, (61053/200000)⟩, ⟨79, false, (160801/500000)⟩, ⟨467, true, (212091/1000000)⟩, ⟨579, true, (148593/1000000)⟩, ⟨689, true, (50023/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [77, 41, 101, 42, 83, 69], ⟨146, false, (300343/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [77, 9, 102, 64, 103, 88, 50], ⟨169, true, (65549/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 41, 100, 2, 110, 31, 106], ⟨56, true, (36641/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [77, 42, 101, 3, 58, 31, 29], ⟨69, true, (145047/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,4, true⟩, [76, 14, 44, 102, 113, 31], ⟨46, true, (225797/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [77, 15, 45, 103, 66, 40, 63], ⟨67, true, (26983/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 66, 11, 95, 102, 60, 100], ⟨378, true, (122051/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [76, 52, 8, 96, 116, 114, 112], ⟨27, true, (41561/250000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (41561/250000)⟩, ⟨378, true, (122051/1000000)⟩, ⟨67, true, (26983/125000)⟩, ⟨46, true, (225797/1000000)⟩, ⟨69, true, (145047/500000)⟩, ⟨56, true, (36641/125000)⟩, ⟨169, true, (65549/500000)⟩, ⟨146, false, (300343/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [76, 94, 54, 9, 65, 24, 59], ⟨127, true, (291397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [77, 95, 55, 10, 65, 50, 7], ⟨167, true, (95943/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [76, 96, 16, 46, 35, 31, 112], ⟨17, true, (5963/25000)⟩⟩, ⟨.polynomial 123, [54, 8, 49], ⟨35, true, (72707/100000)⟩⟩, ⟨.polynomial 1, [55, 8, 49], ⟨39, true, (71879/125000)⟩⟩, ⟨.polynomial 96, [48, 2, 102], ⟨14, true, (511311/1000000)⟩⟩, ⟨.polynomial 75, [9, 115, 24], ⟨48, true, (312557/500000)⟩⟩, ⟨.polynomial 76, [118, 4, 46], ⟨15, true, (448377/1000000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (448377/1000000)⟩, ⟨48, true, (312557/500000)⟩, ⟨14, true, (511311/1000000)⟩, ⟨39, true, (71879/125000)⟩, ⟨35, true, (72707/100000)⟩, ⟨17, true, (5963/25000)⟩, ⟨167, true, (95943/500000)⟩, ⟨127, true, (291397/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨15, true, (448377/1000000)⟩, ⟨48, true, (312557/500000)⟩, ⟨14, true, (511311/1000000)⟩, ⟨39, true, (71879/125000)⟩, ⟨35, true, (72707/100000)⟩, ⟨17, true, (5963/25000)⟩, ⟨167, true, (95943/500000)⟩, ⟨127, true, (291397/1000000)⟩, ⟨27, true, (41561/250000)⟩, ⟨378, true, (122051/1000000)⟩, ⟨67, true, (26983/125000)⟩, ⟨69, true, (145047/500000)⟩, ⟨56, true, (36641/125000)⟩, ⟨236, true, (168801/1000000)⟩, ⟨478, true, (74559/250000)⟩, ⟨347, true, (168097/500000)⟩, ⟨247, true, (61053/200000)⟩, ⟨79, false, (160801/500000)⟩, ⟨467, true, (212091/1000000)⟩, ⟨579, true, (148593/1000000)⟩, ⟨689, true, (50023/200000)⟩, ⟨678, true, (21021/100000)⟩, ⟨568, true, (83479/250000)⟩, ⟨468, true, (306317/1000000)⟩, ⟨123, true, (550267/1000000)⟩, ⟨158, true, (632481/1000000)⟩, ⟨128, true, (618451/1000000)⟩, ⟨468, false, (412357/1000000)⟩, ⟨18, true, (543861/1000000)⟩, ⟨17, false, (337461/1000000)⟩, ⟨49, true, (533483/1000000)⟩, ⟨279, true, (250289/1000000)⟩, ⟨379, true, (126557/1000000)⟩, ⟨79, true, (2267/10000)⟩, ⟨578, true, (36693/125000)⟩, ⟨356, true, (37549/125000)⟩, ⟨346, true, (5837/20000)⟩, ⟨268, true, (154633/1000000)⟩, ⟨168, true, (195071/1000000)⟩, ⟨256, true, (72447/500000)⟩, ⟨178, true, (694/3125)⟩, ⟨479, true, (7937/62500)⟩, ⟨139, true, (195429/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 34, 37, 40, 42, 48, 49, 50, 52, 54, 55, 56, 57, 60, 61, 62, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 2, [12, 79, 22], ⟨58, true, (180011/250000)⟩⟩, ⟨.polynomial 77, [82, 34, 20], ⟨59, true, (468293/1000000)⟩⟩, ⟨.polynomial 4, [12, 81, 23], ⟨78, true, (259537/500000)⟩⟩, ⟨.polynomial 5, [82, 14, 23], ⟨89, true, (633209/1000000)⟩⟩, ⟨.polynomial 78, [17, 80, 40], ⟨234, true, (553651/1000000)⟩⟩, ⟨.polynomial 124, [18, 44, 40], ⟨235, true, (614087/1000000)⟩⟩, ⟨.polynomial 112, [22, 13, 73], ⟨124, true, (344831/500000)⟩⟩, ⟨.polynomial 97, [83, 44, 30], ⟨248, true, (11079/20000)⟩⟩]
def state48 : List Endpoint := [⟨248, true, (11079/20000)⟩, ⟨124, true, (344831/500000)⟩, ⟨235, true, (614087/1000000)⟩, ⟨234, true, (553651/1000000)⟩, ⟨89, true, (633209/1000000)⟩, ⟨78, true, (259537/500000)⟩, ⟨59, true, (468293/1000000)⟩, ⟨58, true, (180011/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 98, [24, 39, 49], ⟨249, true, (341273/500000)⟩⟩, ⟨.polynomial 80, [76, 27, 15], ⟨146, true, (496977/1000000)⟩⟩, ⟨.polynomial 7, [77, 24, 50], ⟨148, true, (153329/250000)⟩⟩, ⟨.polynomial 99, [25, 52, 75], ⟨489, true, (129557/250000)⟩⟩, ⟨.polynomial 115, [46, 31, 76], ⟨589, true, (535137/1000000)⟩⟩, ⟨.polynomial 125, [100, 93, 98, 43, 74], ⟨29, true, (124441/1000000)⟩⟩, ⟨.polynomial 126, [8, 88, 92, 89, 66], ⟨358, true, (20787/200000)⟩⟩, ⟨.polynomial 127, [102, 38, 16, 91, 65], ⟨46, true, (228283/1000000)⟩⟩]
def state49 : List Endpoint := [⟨46, true, (228283/1000000)⟩, ⟨358, true, (20787/200000)⟩, ⟨29, true, (124441/1000000)⟩, ⟨589, true, (535137/1000000)⟩, ⟨489, true, (129557/250000)⟩, ⟨148, true, (153329/250000)⟩, ⟨146, true, (496977/1000000)⟩, ⟨249, true, (341273/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 100, [101, 58, 96, 40, 79], ⟨129, true, (31677/250000)⟩⟩, ⟨.polynomial 101, [19, 83, 97, 88, 75], ⟨149, true, (107867/1000000)⟩⟩, ⟨.polynomial 84, [46, 83, 98, 58, 47], ⟨189, true, (211083/1000000)⟩⟩, ⟨.polynomial 118, [102, 93, 20, 97, 69], ⟨38, true, (57203/500000)⟩⟩, ⟨.polynomial 128, [94, 58, 92, 9, 47], ⟨138, true, (182317/1000000)⟩⟩, ⟨.polynomial 103, [95, 41, 93, 9, 48], ⟨389, true, (86643/500000)⟩⟩, ⟨.polynomial 129, [25, 87, 102, 54, 39], ⟨139, true, (202883/1000000)⟩⟩, ⟨.polynomial 21, [88, 27, 55, 23, 0, 104, 79], ⟨137, true, (127159/500000)⟩⟩]
def state50 : List Endpoint := [⟨137, true, (127159/500000)⟩, ⟨139, true, (202883/1000000)⟩, ⟨389, true, (86643/500000)⟩, ⟨138, true, (182317/1000000)⟩, ⟨38, true, (57203/500000)⟩, ⟨189, true, (211083/1000000)⟩, ⟨149, true, (107867/1000000)⟩, ⟨129, true, (31677/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [91, 23, 64, 106, 13, 105, 82], ⟨478, true, (37691/125000)⟩⟩, ⟨.polynomial 24, [92, 23, 90, 107, 7, 106, 83], ⟨479, true, (129293/1000000)⟩⟩, ⟨.polynomial 25, [90, 26, 7, 107, 91, 25, 82], ⟨178, true, (56949/250000)⟩⟩, ⟨.polynomial 27, [104, 106, 70, 110, 103, 26, 87], ⟨256, true, (146757/1000000)⟩⟩, ⟨.polynomial 28, [21, 107, 18, 111, 104, 56, 88], ⟨126, true, (275631/1000000)⟩⟩, ⟨.polynomial 33, [101, 116, 108, 24, 9, 105, 79], ⟨36, true, (136701/1000000)⟩⟩, ⟨.polynomial 35, [68, 117, 109, 23, 58, 106, 80], ⟨16, true, (263099/1000000)⟩⟩, ⟨.polynomial 89, [110, 22, 51, 118, 27, 107, 81], ⟨69, true, (299879/1000000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (299879/1000000)⟩, ⟨16, true, (263099/1000000)⟩, ⟨36, true, (136701/1000000)⟩, ⟨126, true, (275631/1000000)⟩, ⟨256, true, (146757/1000000)⟩, ⟨178, true, (56949/250000)⟩, ⟨479, true, (129293/1000000)⟩, ⟨478, true, (37691/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [105, 24, 104, 25, 11, 108, 84], ⟨168, true, (200929/1000000)⟩⟩, ⟨.polynomial 39, [117, 12, 112, 57, 116, 106, 96], ⟨268, true, (159539/1000000)⟩⟩, ⟨.polynomial 105, [36, 106, 23, 4, 35, 107, 89], ⟨346, true, (303517/1000000)⟩⟩, ⟨.polynomial 106, [35, 107, 60, 5, 34, 108, 90], ⟨356, true, (156239/500000)⟩⟩, ⟨.polynomial 44, [102, 6, 116, 0, 34, 109, 94], ⟨369, true, (19487/125000)⟩⟩, ⟨.polynomial 130, [42, 109, 10, 7, 34, 110, 92], ⟨367, true, (162699/1000000)⟩⟩, ⟨.polynomial 47, [119, 27, 35, 109, 37, 105, 99], ⟨578, true, (4707/15625)⟩⟩, ⟨.polynomial 108, [121, 12, 109, 67, 120, 28, 84], ⟨47, true, (184681/1000000)⟩⟩]
def state52 : List Endpoint := [⟨47, true, (184681/1000000)⟩, ⟨578, true, (4707/15625)⟩, ⟨367, true, (162699/1000000)⟩, ⟨369, true, (19487/125000)⟩, ⟨356, true, (156239/500000)⟩, ⟨346, true, (303517/1000000)⟩, ⟨268, true, (159539/1000000)⟩, ⟨168, true, (200929/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨47, true, (184681/1000000)⟩, ⟨578, true, (4707/15625)⟩, ⟨367, true, (162699/1000000)⟩, ⟨369, true, (19487/125000)⟩, ⟨356, true, (156239/500000)⟩, ⟨346, true, (303517/1000000)⟩, ⟨268, true, (159539/1000000)⟩, ⟨168, true, (200929/1000000)⟩, ⟨69, true, (299879/1000000)⟩, ⟨16, true, (263099/1000000)⟩, ⟨36, true, (136701/1000000)⟩, ⟨126, true, (275631/1000000)⟩, ⟨256, true, (146757/1000000)⟩, ⟨178, true, (56949/250000)⟩, ⟨479, true, (129293/1000000)⟩, ⟨478, true, (37691/125000)⟩, ⟨137, true, (127159/500000)⟩, ⟨139, true, (202883/1000000)⟩, ⟨389, true, (86643/500000)⟩, ⟨138, true, (182317/1000000)⟩, ⟨189, true, (211083/1000000)⟩, ⟨129, true, (31677/250000)⟩, ⟨46, true, (228283/1000000)⟩, ⟨358, true, (20787/200000)⟩, ⟨29, true, (124441/1000000)⟩, ⟨589, true, (535137/1000000)⟩, ⟨146, true, (496977/1000000)⟩, ⟨248, true, (11079/20000)⟩, ⟨124, true, (344831/500000)⟩, ⟨234, true, (553651/1000000)⟩, ⟨78, true, (259537/500000)⟩, ⟨58, true, (180011/250000)⟩, ⟨15, true, (448377/1000000)⟩, ⟨17, true, (5963/25000)⟩, ⟨167, true, (95943/500000)⟩, ⟨27, true, (41561/250000)⟩, ⟨378, true, (122051/1000000)⟩, ⟨67, true, (26983/125000)⟩, ⟨56, true, (36641/125000)⟩, ⟨236, true, (168801/1000000)⟩, ⟨347, true, (168097/500000)⟩, ⟨247, true, (61053/200000)⟩, ⟨579, true, (148593/1000000)⟩, ⟨689, true, (50023/200000)⟩, ⟨468, true, (306317/1000000)⟩, ⟨128, true, (618451/1000000)⟩, ⟨18, true, (543861/1000000)⟩, ⟨279, true, (250289/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨78, false, (60505217091281/100400000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 30, 32, 33, 35, 37, 39, 40, 45, 46, 48, 49, 50, 52, 53, 55, 56, 59, 60, 63, 66, 68, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 93, [32, 69, 46, 42, 31, 70, 50], ⟨79, true, (58437/250000)⟩⟩, ⟨.polynomial 119, [30, 70, 80, 48, 84, 15, 56], ⟨379, true, (131503/1000000)⟩⟩, ⟨.polynomial 50, [30, 71, 47, 16, 29, 72, 54], ⟨279, true, (64947/250000)⟩⟩, ⟨.polynomial 120, [79, 72, 75, 28, 78, 23, 54], ⟨157, true, (119797/1000000)⟩⟩, ⟨.polynomial 109, [14, 26, 9], ⟨34, true, (668501/1000000)⟩⟩, ⟨.polynomial 121, [15, 43, 9], ⟨35, true, (742307/1000000)⟩⟩, ⟨.polynomial 94, [16, 14, 9], ⟨39, true, (148119/250000)⟩⟩, ⟨.polynomial 57, [29, 91, 51], ⟨48, true, (1569/2500)⟩⟩]
def state53 : List Endpoint := [⟨48, true, (1569/2500)⟩, ⟨39, true, (148119/250000)⟩, ⟨35, true, (742307/1000000)⟩, ⟨34, true, (668501/1000000)⟩, ⟨157, true, (119797/1000000)⟩, ⟨279, true, (64947/250000)⟩, ⟨379, true, (131503/1000000)⟩, ⟨79, true, (58437/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [8, 7, 22], ⟨49, true, (273861/500000)⟩⟩, ⟨.polynomial 59, [95, 42, 5], ⟨15, true, (451317/1000000)⟩⟩, ⟨.polynomial 59, [73, 96, 6], ⟨17, false, (334521/1000000)⟩⟩, ⟨.polynomial 61, [97, 10, 53], ⟨59, true, (475341/1000000)⟩⟩, ⟨.polynomial 62, [21, 96, 19], ⟨18, true, (139257/250000)⟩⟩, ⟨.polynomial 64, [97, 21, 56], ⟨89, true, (321497/500000)⟩⟩, ⟨.polynomial 65, [53, 95, 19], ⟨234, true, (282659/500000)⟩⟩, ⟨.polynomial 122, [96, 70, 21], ⟨468, false, (407451/1000000)⟩⟩]
def state54 : List Endpoint := [⟨468, false, (407451/1000000)⟩, ⟨234, true, (282659/500000)⟩, ⟨89, true, (321497/500000)⟩, ⟨18, true, (139257/250000)⟩, ⟨59, true, (475341/1000000)⟩, ⟨17, false, (334521/1000000)⟩, ⟨15, true, (451317/1000000)⟩, ⟨49, true, (273861/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 110, [57, 13, 30], ⟨249, true, (347173/500000)⟩⟩, ⟨.polynomial 67, [28, 23, 24], ⟨128, true, (636099/1000000)⟩⟩, ⟨.polynomial 131, [58, 34, 90], ⟨134, true, (85439/125000)⟩⟩, ⟨.polynomial 111, [59, 17, 33], ⟨349, true, (59699/100000)⟩⟩, ⟨.polynomial 69, [92, 35, 33], ⟨148, true, (155581/250000)⟩⟩, ⟨.polynomial 71, [36, 35, 90], ⟨489, true, (523821/1000000)⟩⟩, ⟨.polynomial 95, [18, 23, 35], ⟨158, true, (648841/1000000)⟩⟩, ⟨.polynomial 74, [8], ⟨123, true, (282659/500000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (282659/500000)⟩, ⟨158, true, (648841/1000000)⟩, ⟨489, true, (523821/1000000)⟩, ⟨148, true, (155581/250000)⟩, ⟨349, true, (59699/100000)⟩, ⟨134, true, (85439/125000)⟩, ⟨128, true, (636099/1000000)⟩, ⟨249, true, (347173/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 102, 33, 34, 16, 103, 3], ⟨468, true, (63209/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [93, 103, 34, 35, 56, 48, 2], ⟨568, true, (172361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 104, 35, 36, 56, 62, 39], ⟨678, true, (53981/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 105, 36, 37, 13, 45, 47], ⟨689, true, (262539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [94, 100, 61, 28, 16, 101, 99], ⟨579, true, (149943/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [92, 25, 62, 115, 51, 77, 55], ⟨467, true, (108193/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,9, false⟩, [91, 1, 29, 116, 91], ⟨79, false, (80063/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [92, 2, 30, 117, 123, 113, 14], ⟨247, true, (308139/1000000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (308139/1000000)⟩, ⟨79, false, (80063/250000)⟩, ⟨467, true, (108193/500000)⟩, ⟨579, true, (149943/1000000)⟩, ⟨689, true, (262539/1000000)⟩, ⟨678, true, (53981/250000)⟩, ⟨568, true, (172361/500000)⟩, ⟨468, true, (63209/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [93, 3, 31, 118, 27, 112, 12], ⟨347, true, (346789/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [94, 4, 32, 119, 25, 107, 11], ⟨478, true, (306471/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [94, 41, 118, 43, 127, 10, 117], ⟨236, true, (171273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [95, 42, 119, 44, 101, 87], ⟨146, false, (14987/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [95, 9, 120, 73, 121, 106, 56], ⟨169, true, (2114/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [94, 42, 118, 2, 129, 32], ⟨46, true, (46623/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [95, 43, 119, 3, 129, 32, 125], ⟨56, true, (296993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [96, 44, 120, 4, 63, 32, 30], ⟨69, true, (300237/1000000)⟩⟩]
def state57 : List Endpoint := [⟨69, true, (300237/1000000)⟩, ⟨56, true, (296993/1000000)⟩, ⟨46, true, (46623/200000)⟩, ⟨169, true, (2114/15625)⟩, ⟨146, false, (14987/25000)⟩, ⟨236, true, (171273/1000000)⟩, ⟨478, true, (306471/1000000)⟩, ⟨347, true, (346789/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨69, true, (300237/1000000)⟩, ⟨56, true, (296993/1000000)⟩, ⟨46, true, (46623/200000)⟩, ⟨169, true, (2114/15625)⟩, ⟨146, false, (14987/25000)⟩, ⟨236, true, (171273/1000000)⟩, ⟨478, true, (306471/1000000)⟩, ⟨347, true, (346789/1000000)⟩, ⟨247, true, (308139/1000000)⟩, ⟨79, false, (80063/250000)⟩, ⟨467, true, (108193/500000)⟩, ⟨579, true, (149943/1000000)⟩, ⟨689, true, (262539/1000000)⟩, ⟨678, true, (53981/250000)⟩, ⟨568, true, (172361/500000)⟩, ⟨468, true, (63209/200000)⟩, ⟨123, true, (282659/500000)⟩, ⟨158, true, (648841/1000000)⟩, ⟨134, true, (85439/125000)⟩, ⟨128, true, (636099/1000000)⟩, ⟨468, false, (407451/1000000)⟩, ⟨18, true, (139257/250000)⟩, ⟨17, false, (334521/1000000)⟩, ⟨15, true, (451317/1000000)⟩, ⟨157, true, (119797/1000000)⟩, ⟨279, true, (64947/250000)⟩, ⟨379, true, (131503/1000000)⟩, ⟨79, true, (58437/250000)⟩, ⟨47, true, (184681/1000000)⟩, ⟨578, true, (4707/15625)⟩, ⟨367, true, (162699/1000000)⟩, ⟨369, true, (19487/125000)⟩, ⟨356, true, (156239/500000)⟩, ⟨346, true, (303517/1000000)⟩, ⟨268, true, (159539/1000000)⟩, ⟨168, true, (200929/1000000)⟩, ⟨36, true, (136701/1000000)⟩, ⟨256, true, (146757/1000000)⟩, ⟨178, true, (56949/250000)⟩, ⟨479, true, (129293/1000000)⟩, ⟨139, true, (202883/1000000)⟩, ⟨138, true, (182317/1000000)⟩, ⟨129, true, (31677/250000)⟩, ⟨146, true, (496977/1000000)⟩, ⟨124, true, (344831/500000)⟩, ⟨78, true, (259537/500000)⟩, ⟨167, true, (95943/500000)⟩, ⟨27, true, (41561/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 24, 27, 29, 30, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 52, 53, 54, 57, 59, 61, 66, 68, 70, 74, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [55, 15, 34, 80, 47, 28, 45], ⟨67, true, (110209/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 47, 11, 72, 79, 42, 77], ⟨378, true, (125239/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [54, 40, 8, 73, 93, 91, 89], ⟨27, true, (167831/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [54, 71, 42, 9, 47, 22, 45], ⟨127, true, (75449/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [55, 72, 43, 10, 22, 45, 44], ⟨137, true, (260687/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 73, 44, 11, 48, 40, 8], ⟨167, true, (197683/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [55, 74, 17, 35, 29, 27, 90], ⟨17, true, (243599/1000000)⟩⟩, ⟨.polynomial 123, [43, 8, 39], ⟨35, true, (186543/250000)⟩⟩]
def state58 : List Endpoint := [⟨35, true, (186543/250000)⟩, ⟨17, true, (243599/1000000)⟩, ⟨167, true, (197683/1000000)⟩, ⟨137, true, (260687/1000000)⟩, ⟨127, true, (75449/250000)⟩, ⟨27, true, (167831/1000000)⟩, ⟨378, true, (125239/1000000)⟩, ⟨67, true, (110209/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 0, [44, 7, 38], ⟨37, true, (259909/500000)⟩⟩, ⟨.polynomial 1, [45, 9, 40], ⟨39, true, (296417/500000)⟩⟩, ⟨.polynomial 96, [38, 3, 81], ⟨14, true, (1629/3125)⟩⟩, ⟨.polynomial 75, [13, 94, 26], ⟨48, true, (8027/12500)⟩⟩, ⟨.polynomial 76, [97, 5, 36], ⟨15, true, (114099/250000)⟩⟩, ⟨.polynomial 2, [14, 96, 27], ⟨58, true, (146943/200000)⟩⟩, ⟨.polynomial 77, [99, 41, 25], ⟨59, true, (476691/1000000)⟩⟩, ⟨.polynomial 4, [14, 98, 28], ⟨78, true, (264671/500000)⟩⟩]
def state59 : List Endpoint := [⟨78, true, (264671/500000)⟩, ⟨59, true, (476691/1000000)⟩, ⟨58, true, (146943/200000)⟩, ⟨15, true, (114099/250000)⟩, ⟨48, true, (8027/12500)⟩, ⟨14, true, (1629/3125)⟩, ⟨39, true, (296417/500000)⟩, ⟨37, true, (259909/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 5, [99, 16, 28], ⟨89, true, (20493/31250)⟩⟩, ⟨.polynomial 78, [22, 97, 50], ⟨234, true, (56779/100000)⟩⟩, ⟨.polynomial 124, [23, 55, 50], ⟨235, true, (157627/250000)⟩⟩, ⟨.polynomial 112, [27, 15, 90], ⟨124, true, (140587/200000)⟩⟩, ⟨.polynomial 97, [100, 54, 35], ⟨248, true, (71073/125000)⟩⟩, ⟨.polynomial 98, [29, 46, 60], ⟨249, true, (34861/50000)⟩⟩, ⟨.polynomial 113, [29, 17, 93], ⟨134, true, (175119/250000)⟩⟩, ⟨.polynomial 80, [94, 33, 17], ⟨146, true, (507069/1000000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (507069/1000000)⟩, ⟨134, true, (175119/250000)⟩, ⟨249, true, (34861/50000)⟩, ⟨248, true, (71073/125000)⟩, ⟨124, true, (140587/200000)⟩, ⟨235, true, (157627/250000)⟩, ⟨234, true, (56779/100000)⟩, ⟨89, true, (20493/31250)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 7, [95, 30, 62], ⟨148, true, (627267/1000000)⟩⟩, ⟨.polynomial 99, [31, 64, 93], ⟨489, true, (132191/250000)⟩⟩, ⟨.polynomial 115, [55, 37, 94], ⟨589, true, (544191/1000000)⟩⟩, ⟨.polynomial 126, [8, 105, 109, 106, 84], ⟨358, true, (106249/1000000)⟩⟩, ⟨.polynomial 127, [119, 43, 16, 108, 83], ⟨46, true, (235137/1000000)⟩⟩, ⟨.polynomial 100, [118, 69, 113, 45, 96], ⟨129, true, (32633/250000)⟩⟩, ⟨.polynomial 101, [19, 100, 114, 105, 92], ⟨149, true, (109561/1000000)⟩⟩, ⟨.polynomial 84, [52, 100, 115, 69, 53], ⟨189, true, (54547/250000)⟩⟩]
def state61 : List Endpoint := [⟨189, true, (54547/250000)⟩, ⟨149, true, (109561/1000000)⟩, ⟨129, true, (32633/250000)⟩, ⟨46, true, (235137/1000000)⟩, ⟨358, true, (106249/1000000)⟩, ⟨589, true, (544191/1000000)⟩, ⟨489, true, (132191/250000)⟩, ⟨148, true, (627267/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨189, true, (54547/250000)⟩, ⟨149, true, (109561/1000000)⟩, ⟨129, true, (32633/250000)⟩, ⟨46, true, (235137/1000000)⟩, ⟨358, true, (106249/1000000)⟩, ⟨589, true, (544191/1000000)⟩, ⟨489, true, (132191/250000)⟩, ⟨148, true, (627267/1000000)⟩, ⟨146, true, (507069/1000000)⟩, ⟨134, true, (175119/250000)⟩, ⟨249, true, (34861/50000)⟩, ⟨248, true, (71073/125000)⟩, ⟨124, true, (140587/200000)⟩, ⟨234, true, (56779/100000)⟩, ⟨89, true, (20493/31250)⟩, ⟨78, true, (264671/500000)⟩, ⟨59, true, (476691/1000000)⟩, ⟨58, true, (146943/200000)⟩, ⟨15, true, (114099/250000)⟩, ⟨48, true, (8027/12500)⟩, ⟨14, true, (1629/3125)⟩, ⟨39, true, (296417/500000)⟩, ⟨37, true, (259909/500000)⟩, ⟨35, true, (186543/250000)⟩, ⟨17, true, (243599/1000000)⟩, ⟨167, true, (197683/1000000)⟩, ⟨27, true, (167831/1000000)⟩, ⟨378, true, (125239/1000000)⟩, ⟨67, true, (110209/500000)⟩, ⟨56, true, (296993/1000000)⟩, ⟨236, true, (171273/1000000)⟩, ⟨347, true, (346789/1000000)⟩, ⟨247, true, (308139/1000000)⟩, ⟨79, false, (80063/250000)⟩, ⟨579, true, (149943/1000000)⟩, ⟨689, true, (262539/1000000)⟩, ⟨468, true, (63209/200000)⟩, ⟨123, true, (282659/500000)⟩, ⟨158, true, (648841/1000000)⟩, ⟨128, true, (636099/1000000)⟩, ⟨468, false, (407451/1000000)⟩, ⟨18, true, (139257/250000)⟩, ⟨279, true, (64947/250000)⟩, ⟨379, true, (131503/1000000)⟩, ⟨168, true, (200929/1000000)⟩, ⟨178, true, (56949/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 37, 39, 40, 41, 43, 44, 47, 48, 49, 51, 52, 53, 57, 58, 67, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 118, [85, 76, 19, 80, 53], ⟨38, true, (14601/125000)⟩⟩, ⟨.polynomial 128, [77, 45, 75, 8, 41], ⟨138, true, (94517/500000)⟩⟩, ⟨.polynomial 103, [78, 37, 76, 8, 42], ⟨389, true, (180613/1000000)⟩⟩, ⟨.polynomial 129, [24, 70, 85, 46, 36], ⟨139, true, (26293/125000)⟩⟩, ⟨.polynomial 21, [71, 27, 47, 22, 0, 87, 62], ⟨137, true, (52903/200000)⟩⟩, ⟨.polynomial 23, [74, 22, 50, 89, 12, 88, 65], ⟨478, true, (308321/1000000)⟩⟩, ⟨.polynomial 24, [75, 22, 73, 90, 7, 89, 66], ⟨479, true, (2047/15625)⟩⟩, ⟨.polynomial 25, [73, 25, 7, 90, 74, 24, 65], ⟨178, true, (58179/250000)⟩⟩]
def state62 : List Endpoint := [⟨178, true, (58179/250000)⟩, ⟨479, true, (2047/15625)⟩, ⟨478, true, (308321/1000000)⟩, ⟨137, true, (52903/200000)⟩, ⟨139, true, (26293/125000)⟩, ⟨389, true, (180613/1000000)⟩, ⟨138, true, (94517/500000)⟩, ⟨38, true, (14601/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 27, [87, 89, 54, 93, 86, 25, 70], ⟨256, true, (148569/1000000)⟩⟩, ⟨.polynomial 28, [21, 90, 17, 94, 87, 50, 71], ⟨126, true, (1407/5000)⟩⟩, ⟨.polynomial 33, [84, 99, 91, 23, 9, 88, 63], ⟨36, true, (17379/125000)⟩⟩, ⟨.polynomial 35, [55, 100, 92, 23, 52, 89, 64], ⟨16, true, (53901/200000)⟩⟩, ⟨.polynomial 89, [93, 22, 47, 101, 26, 90, 65], ⟨69, true, (310813/1000000)⟩⟩, ⟨.polynomial 36, [88, 24, 87, 25, 11, 91, 68], ⟨168, true, (12863/62500)⟩⟩, ⟨.polynomial 39, [100, 12, 95, 51, 99, 89, 79], ⟨268, true, (1021/6250)⟩⟩, ⟨.polynomial 105, [35, 89, 22, 4, 34, 90, 72], ⟨346, true, (39117/125000)⟩⟩]
def state63 : List Endpoint := [⟨346, true, (39117/125000)⟩, ⟨268, true, (1021/6250)⟩, ⟨168, true, (12863/62500)⟩, ⟨69, true, (310813/1000000)⟩, ⟨16, true, (53901/200000)⟩, ⟨36, true, (17379/125000)⟩, ⟨126, true, (1407/5000)⟩, ⟨256, true, (148569/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 106, [34, 90, 54, 5, 33, 91, 73], ⟨356, true, (321861/1000000)⟩⟩, ⟨.polynomial 130, [41, 91, 9, 6, 32, 92, 74], ⟨367, true, (166931/1000000)⟩⟩, ⟨.polynomial 132, [18, 7, 32, 93, 100, 92, 75], ⟨369, true, (160097/1000000)⟩⟩, ⟨.polynomial 46, [42, 88, 102, 28, 41, 92, 82], ⟨357, true, (318267/1000000)⟩⟩, ⟨.polynomial 47, [103, 27, 35, 93, 37, 89, 83], ⟨578, true, (307541/1000000)⟩⟩, ⟨.polynomial 108, [105, 13, 93, 62, 104, 28, 69], ⟨47, true, (188913/1000000)⟩⟩, ⟨.polynomial 133, [42, 88, 63, 15, 41, 89, 72], ⟨79, true, (7519/31250)⟩⟩, ⟨.polynomial 119, [36, 89, 99, 65, 103, 16, 76], ⟨379, true, (5403/40000)⟩⟩]
def state64 : List Endpoint := [⟨379, true, (5403/40000)⟩, ⟨79, true, (7519/31250)⟩, ⟨47, true, (188913/1000000)⟩, ⟨578, true, (307541/1000000)⟩, ⟨357, true, (318267/1000000)⟩, ⟨369, true, (160097/1000000)⟩, ⟨367, true, (166931/1000000)⟩, ⟨356, true, (321861/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 50, [36, 90, 63, 17, 35, 91, 74], ⟨279, true, (267713/1000000)⟩⟩, ⟨.polynomial 120, [98, 91, 94, 30, 97, 25, 74], ⟨157, true, (122023/1000000)⟩⟩, ⟨.polynomial 109, [15, 29, 10], ⟨34, true, (137421/200000)⟩⟩, ⟨.polynomial 121, [16, 56, 10], ⟨35, true, (378943/500000)⟩⟩, ⟨.polynomial 94, [17, 15, 9], ⟨39, true, (304971/500000)⟩⟩, ⟨.polynomial 57, [32, 110, 65], ⟨48, true, (322091/500000)⟩⟩, ⟨.polynomial 59, [113, 54, 4], ⟨15, true, (229311/500000)⟩⟩, ⟨.polynomial 61, [114, 8, 65], ⟨59, true, (483551/1000000)⟩⟩]
def state65 : List Endpoint := [⟨59, true, (483551/1000000)⟩, ⟨15, true, (229311/500000)⟩, ⟨48, true, (322091/500000)⟩, ⟨39, true, (304971/500000)⟩, ⟨35, true, (378943/500000)⟩, ⟨34, true, (137421/200000)⟩, ⟨157, true, (122023/1000000)⟩, ⟨279, true, (267713/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [20, 113, 18], ⟨18, true, (568313/1000000)⟩⟩, ⟨.polynomial 64, [114, 20, 68], ⟨89, true, (41647/62500)⟩⟩, ⟨.polynomial 65, [64, 112, 18], ⟨234, true, (577209/1000000)⟩⟩, ⟨.polynomial 122, [113, 88, 20], ⟨468, false, (40363/100000)⟩⟩, ⟨.polynomial 110, [68, 11, 29], ⟨249, true, (35343/50000)⟩⟩, ⟨.polynomial 67, [27, 22, 23], ⟨128, true, (81321/125000)⟩⟩, ⟨.polynomial 131, [69, 33, 107], ⟨134, true, (44019/62500)⟩⟩, ⟨.polynomial 111, [70, 15, 32], ⟨349, true, (76609/125000)⟩⟩]
def state66 : List Endpoint := [⟨349, true, (76609/125000)⟩, ⟨134, true, (44019/62500)⟩, ⟨128, true, (81321/125000)⟩, ⟨249, true, (35343/50000)⟩, ⟨468, false, (40363/100000)⟩, ⟨234, true, (577209/1000000)⟩, ⟨89, true, (41647/62500)⟩, ⟨18, true, (568313/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨349, true, (76609/125000)⟩, ⟨134, true, (44019/62500)⟩, ⟨128, true, (81321/125000)⟩, ⟨249, true, (35343/50000)⟩, ⟨468, false, (40363/100000)⟩, ⟨234, true, (577209/1000000)⟩, ⟨89, true, (41647/62500)⟩, ⟨18, true, (568313/1000000)⟩, ⟨59, true, (483551/1000000)⟩, ⟨15, true, (229311/500000)⟩, ⟨48, true, (322091/500000)⟩, ⟨39, true, (304971/500000)⟩, ⟨35, true, (378943/500000)⟩, ⟨34, true, (137421/200000)⟩, ⟨157, true, (122023/1000000)⟩, ⟨279, true, (267713/1000000)⟩, ⟨379, true, (5403/40000)⟩, ⟨79, true, (7519/31250)⟩, ⟨47, true, (188913/1000000)⟩, ⟨578, true, (307541/1000000)⟩, ⟨357, true, (318267/1000000)⟩, ⟨367, true, (166931/1000000)⟩, ⟨356, true, (321861/1000000)⟩, ⟨346, true, (39117/125000)⟩, ⟨268, true, (1021/6250)⟩, ⟨168, true, (12863/62500)⟩, ⟨69, true, (310813/1000000)⟩, ⟨16, true, (53901/200000)⟩, ⟨36, true, (17379/125000)⟩, ⟨256, true, (148569/1000000)⟩, ⟨178, true, (58179/250000)⟩, ⟨479, true, (2047/15625)⟩, ⟨478, true, (308321/1000000)⟩, ⟨139, true, (26293/125000)⟩, ⟨389, true, (180613/1000000)⟩, ⟨138, true, (94517/500000)⟩, ⟨189, true, (54547/250000)⟩, ⟨129, true, (32633/250000)⟩, ⟨46, true, (235137/1000000)⟩, ⟨358, true, (106249/1000000)⟩, ⟨146, true, (507069/1000000)⟩, ⟨124, true, (140587/200000)⟩, ⟨78, true, (264671/500000)⟩, ⟨58, true, (146943/200000)⟩, ⟨17, true, (243599/1000000)⟩, ⟨167, true, (197683/1000000)⟩, ⟨27, true, (167831/1000000)⟩, ⟨378, true, (125239/1000000)⟩, ⟨67, true, (110209/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩, ⟨23, true, (29528748380963/251000000000000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 40, 42, 43, 44, 48, 52, 55, 57, 64, 65, 66, 67, 68, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [72, 32, 30], ⟨148, true, (634037/1000000)⟩⟩, ⟨.polynomial 71, [33, 32, 70], ⟨489, true, (532329/1000000)⟩⟩, ⟨.polynomial 95, [16, 21, 32], ⟨158, true, (16557/25000)⟩⟩, ⟨.polynomial 74, [8], ⟨123, true, (577209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 82, 31, 32, 14, 83, 3], ⟨468, true, (324093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 83, 32, 33, 48, 44, 2], ⟨568, true, (354283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 84, 33, 34, 48, 53, 36], ⟨678, true, (44241/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 85, 34, 35, 13, 41, 43], ⟨689, true, (136347/500000)⟩⟩]
def state67 : List Endpoint := [⟨689, true, (136347/500000)⟩, ⟨678, true, (44241/200000)⟩, ⟨568, true, (354283/1000000)⟩, ⟨468, true, (324093/1000000)⟩, ⟨123, true, (577209/1000000)⟩, ⟨158, true, (16557/25000)⟩, ⟨489, true, (532329/1000000)⟩, ⟨148, true, (634037/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [74, 80, 52, 26, 73, 68], ⟨78, false, (601953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 81, 53, 27, 17, 82, 80], ⟨579, true, (75583/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 24, 54, 96, 48, 59, 50], ⟨467, true, (55003/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,9, false⟩, [72, 1, 28, 97, 72], ⟨79, false, (319029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 2, 29, 98, 104, 94, 15], ⟨247, true, (310429/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [74, 3, 30, 99, 26, 93, 13], ⟨347, true, (355589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [75, 4, 31, 100, 24, 88, 12], ⟨478, true, (19593/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 40, 99, 42, 108, 11, 98], ⟨236, true, (173237/1000000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (173237/1000000)⟩, ⟨478, true, (19593/62500)⟩, ⟨347, true, (355589/1000000)⟩, ⟨247, true, (310429/1000000)⟩, ⟨79, false, (319029/1000000)⟩, ⟨467, true, (55003/250000)⟩, ⟨579, true, (75583/500000)⟩, ⟨78, false, (601953/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [76, 41, 100, 43, 82, 69], ⟨146, false, (23939/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [8, 10, 101, 65, 102, 87, 53], ⟨169, true, (3471/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [76, 41, 99, 2, 110, 31], ⟨46, true, (240047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 42, 100, 3, 110, 31, 106], ⟨56, true, (300233/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [76, 15, 44, 101, 66, 38, 62], ⟨67, true, (22399/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 66, 10, 93, 100, 56, 98], ⟨378, true, (8019/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [75, 52, 7, 94, 114, 112, 110], ⟨27, true, (169197/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [75, 92, 54, 8, 64, 25, 60], ⟨127, true, (310281/1000000)⟩⟩]
def state69 : List Endpoint := [⟨127, true, (310281/1000000)⟩, ⟨27, true, (169197/1000000)⟩, ⟨378, true, (8019/62500)⟩, ⟨67, true, (22399/100000)⟩, ⟨56, true, (300233/1000000)⟩, ⟨46, true, (240047/1000000)⟩, ⟨169, true, (3471/25000)⟩, ⟨146, false, (23939/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [76, 93, 55, 9, 25, 59, 57], ⟨137, true, (134951/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [77, 94, 56, 10, 65, 50, 7], ⟨167, true, (101277/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [76, 95, 16, 45, 35, 33, 111], ⟨17, true, (247921/1000000)⟩⟩, ⟨.polynomial 123, [55, 7, 49], ⟨35, true, (380563/500000)⟩⟩, ⟨.polynomial 0, [56, 7, 49], ⟨37, true, (529953/1000000)⟩⟩, ⟨.polynomial 96, [47, 2, 101], ⟨14, true, (264917/500000)⟩⟩, ⟨.polynomial 75, [11, 114, 25], ⟨48, true, (32857/50000)⟩⟩, ⟨.polynomial 76, [117, 4, 45], ⟨15, true, (14467/31250)⟩⟩]
def state70 : List Endpoint := [⟨15, true, (14467/31250)⟩, ⟨48, true, (32857/50000)⟩, ⟨14, true, (264917/500000)⟩, ⟨37, true, (529953/1000000)⟩, ⟨35, true, (380563/500000)⟩, ⟨17, true, (247921/1000000)⟩, ⟨167, true, (101277/500000)⟩, ⟨137, true, (134951/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨15, true, (14467/31250)⟩, ⟨48, true, (32857/50000)⟩, ⟨14, true, (264917/500000)⟩, ⟨37, true, (529953/1000000)⟩, ⟨35, true, (380563/500000)⟩, ⟨17, true, (247921/1000000)⟩, ⟨167, true, (101277/500000)⟩, ⟨137, true, (134951/500000)⟩, ⟨127, true, (310281/1000000)⟩, ⟨27, true, (169197/1000000)⟩, ⟨378, true, (8019/62500)⟩, ⟨67, true, (22399/100000)⟩, ⟨56, true, (300233/1000000)⟩, ⟨236, true, (173237/1000000)⟩, ⟨478, true, (19593/62500)⟩, ⟨347, true, (355589/1000000)⟩, ⟨247, true, (310429/1000000)⟩, ⟨79, false, (319029/1000000)⟩, ⟨467, true, (55003/250000)⟩, ⟨579, true, (75583/500000)⟩, ⟨689, true, (136347/500000)⟩, ⟨678, true, (44241/200000)⟩, ⟨568, true, (354283/1000000)⟩, ⟨468, true, (324093/1000000)⟩, ⟨123, true, (577209/1000000)⟩, ⟨158, true, (16557/25000)⟩, ⟨128, true, (81321/125000)⟩, ⟨468, false, (40363/100000)⟩, ⟨18, true, (568313/1000000)⟩, ⟨39, true, (304971/500000)⟩, ⟨157, true, (122023/1000000)⟩, ⟨279, true, (267713/1000000)⟩, ⟨379, true, (5403/40000)⟩, ⟨79, true, (7519/31250)⟩, ⟨578, true, (307541/1000000)⟩, ⟨357, true, (318267/1000000)⟩, ⟨356, true, (321861/1000000)⟩, ⟨346, true, (39117/125000)⟩, ⟨268, true, (1021/6250)⟩, ⟨168, true, (12863/62500)⟩, ⟨69, true, (310813/1000000)⟩, ⟨256, true, (148569/1000000)⟩, ⟨178, true, (58179/250000)⟩, ⟨479, true, (2047/15625)⟩, ⟨139, true, (26293/125000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 34, 36, 39, 43, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 61, 62, 63, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 2, [12, 80, 22], ⟨58, true, (186879/250000)⟩⟩, ⟨.polynomial 77, [83, 34, 20], ⟨59, true, (242387/500000)⟩⟩, ⟨.polynomial 4, [13, 82, 23], ⟨78, true, (107639/200000)⟩⟩, ⟨.polynomial 5, [83, 43, 23], ⟨89, true, (676507/1000000)⟩⟩, ⟨.polynomial 78, [17, 81, 41], ⟨234, true, (579173/1000000)⟩⟩, ⟨.polynomial 124, [18, 46, 41], ⟨235, true, (643667/1000000)⟩⟩, ⟨.polynomial 112, [22, 14, 74], ⟨124, true, (71371/100000)⟩⟩, ⟨.polynomial 97, [84, 45, 30], ⟨248, true, (580453/1000000)⟩⟩]
def state71 : List Endpoint := [⟨248, true, (580453/1000000)⟩, ⟨124, true, (71371/100000)⟩, ⟨235, true, (643667/1000000)⟩, ⟨234, true, (579173/1000000)⟩, ⟨89, true, (676507/1000000)⟩, ⟨78, true, (107639/200000)⟩, ⟨59, true, (242387/500000)⟩, ⟨58, true, (186879/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 98, [24, 39, 51], ⟨249, true, (14183/20000)⟩⟩, ⟨.polynomial 113, [24, 16, 77], ⟨134, true, (718491/1000000)⟩⟩, ⟨.polynomial 134, [45, 17, 40], ⟨135, true, (44387/62500)⟩⟩, ⟨.polynomial 80, [79, 29, 17], ⟨146, true, (257783/500000)⟩⟩, ⟨.polynomial 7, [80, 26, 54], ⟨148, true, (159801/250000)⟩⟩, ⟨.polynomial 99, [27, 56, 78], ⟨489, true, (67187/125000)⟩⟩, ⟨.polynomial 115, [48, 33, 79], ⟨589, true, (551707/1000000)⟩⟩, ⟨.polynomial 126, [9, 90, 94, 91, 69], ⟨358, true, (108103/1000000)⟩⟩]
def state72 : List Endpoint := [⟨358, true, (108103/1000000)⟩, ⟨589, true, (551707/1000000)⟩, ⟨489, true, (67187/125000)⟩, ⟨148, true, (159801/250000)⟩, ⟨146, true, (257783/500000)⟩, ⟨135, true, (44387/62500)⟩, ⟨134, true, (718491/1000000)⟩, ⟨249, true, (14183/20000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 127, [104, 39, 17, 93, 68], ⟨46, true, (60233/250000)⟩⟩, ⟨.polynomial 100, [103, 61, 98, 41, 81], ⟨129, true, (6691/50000)⟩⟩, ⟨.polynomial 101, [20, 85, 99, 90, 77], ⟨149, true, (22203/200000)⟩⟩, ⟨.polynomial 118, [103, 94, 20, 98, 71], ⟨38, true, (118919/1000000)⟩⟩, ⟨.polynomial 128, [95, 59, 93, 7, 47], ⟨138, true, (97349/500000)⟩⟩, ⟨.polynomial 103, [96, 41, 94, 7, 48], ⟨389, true, (7467/40000)⟩⟩, ⟨.polynomial 129, [51, 88, 103, 54, 39], ⟨139, true, (217179/1000000)⟩⟩, ⟨.polynomial 135, [104, 88, 19, 89, 40], ⟨189, true, (112159/500000)⟩⟩]
def state73 : List Endpoint := [⟨189, true, (112159/500000)⟩, ⟨139, true, (217179/1000000)⟩, ⟨389, true, (7467/40000)⟩, ⟨138, true, (97349/500000)⟩, ⟨38, true, (118919/1000000)⟩, ⟨149, true, (22203/200000)⟩, ⟨129, true, (6691/50000)⟩, ⟨46, true, (60233/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 21, [90, 28, 56, 24, 1, 106, 81], ⟨137, true, (136289/500000)⟩⟩, ⟨.polynomial 23, [93, 24, 67, 108, 12, 107, 84], ⟨478, true, (157093/500000)⟩⟩, ⟨.polynomial 24, [94, 24, 92, 109, 7, 108, 85], ⟨479, true, (132629/1000000)⟩⟩, ⟨.polynomial 25, [92, 27, 3, 109, 93, 26, 84], ⟨178, true, (59231/250000)⟩⟩, ⟨.polynomial 27, [106, 108, 73, 112, 105, 27, 89], ⟨256, true, (3003/20000)⟩⟩, ⟨.polynomial 28, [22, 109, 17, 113, 106, 57, 90], ⟨126, true, (35779/125000)⟩⟩, ⟨.polynomial 33, [103, 118, 110, 25, 10, 107, 82], ⟨36, true, (70467/500000)⟩⟩, ⟨.polynomial 35, [70, 119, 111, 24, 59, 108, 83], ⟨16, true, (274847/1000000)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (274847/1000000)⟩, ⟨36, true, (70467/500000)⟩, ⟨126, true, (35779/125000)⟩, ⟨256, true, (3003/20000)⟩, ⟨178, true, (59231/250000)⟩, ⟨479, true, (132629/1000000)⟩, ⟨478, true, (157093/500000)⟩, ⟨137, true, (136289/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 89, [112, 23, 52, 120, 28, 109, 84], ⟨69, true, (320063/1000000)⟩⟩, ⟨.polynomial 36, [107, 25, 106, 26, 12, 110, 87], ⟨168, true, (209797/1000000)⟩⟩, ⟨.polynomial 39, [119, 13, 114, 58, 118, 108, 98], ⟨268, true, (83223/500000)⟩⟩, ⟨.polynomial 42, [47, 14, 115, 24, 34, 109, 99], ⟨568, true, (70899/200000)⟩⟩, ⟨.polynomial 105, [38, 109, 23, 5, 37, 110, 92], ⟨346, true, (160523/500000)⟩⟩, ⟨.polynomial 106, [37, 110, 62, 6, 36, 111, 93], ⟨356, true, (41219/125000)⟩⟩, ⟨.polynomial 130, [43, 111, 10, 7, 35, 112, 94], ⟨367, true, (21319/125000)⟩⟩, ⟨.polynomial 132, [15, 8, 35, 113, 120, 112, 95], ⟨369, true, (165233/1000000)⟩⟩]
def state75 : List Endpoint := [⟨369, true, (165233/1000000)⟩, ⟨367, true, (21319/125000)⟩, ⟨356, true, (41219/125000)⟩, ⟨346, true, (160523/500000)⟩, ⟨568, true, (70899/200000)⟩, ⟨268, true, (83223/500000)⟩, ⟨168, true, (209797/1000000)⟩, ⟨69, true, (320063/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨369, true, (165233/1000000)⟩, ⟨367, true, (21319/125000)⟩, ⟨356, true, (41219/125000)⟩, ⟨346, true, (160523/500000)⟩, ⟨568, true, (70899/200000)⟩, ⟨268, true, (83223/500000)⟩, ⟨168, true, (209797/1000000)⟩, ⟨69, true, (320063/1000000)⟩, ⟨16, true, (274847/1000000)⟩, ⟨36, true, (70467/500000)⟩, ⟨126, true, (35779/125000)⟩, ⟨256, true, (3003/20000)⟩, ⟨178, true, (59231/250000)⟩, ⟨479, true, (132629/1000000)⟩, ⟨478, true, (157093/500000)⟩, ⟨137, true, (136289/500000)⟩, ⟨189, true, (112159/500000)⟩, ⟨139, true, (217179/1000000)⟩, ⟨389, true, (7467/40000)⟩, ⟨138, true, (97349/500000)⟩, ⟨129, true, (6691/50000)⟩, ⟨46, true, (60233/250000)⟩, ⟨358, true, (108103/1000000)⟩, ⟨589, true, (551707/1000000)⟩, ⟨148, true, (159801/250000)⟩, ⟨146, true, (257783/500000)⟩, ⟨134, true, (718491/1000000)⟩, ⟨248, true, (580453/1000000)⟩, ⟨124, true, (71371/100000)⟩, ⟨234, true, (579173/1000000)⟩, ⟨78, true, (107639/200000)⟩, ⟨58, true, (186879/250000)⟩, ⟨48, true, (32857/50000)⟩, ⟨14, true, (264917/500000)⟩, ⟨37, true, (529953/1000000)⟩, ⟨35, true, (380563/500000)⟩, ⟨17, true, (247921/1000000)⟩, ⟨167, true, (101277/500000)⟩, ⟨27, true, (169197/1000000)⟩, ⟨378, true, (8019/62500)⟩, ⟨67, true, (22399/100000)⟩, ⟨56, true, (300233/1000000)⟩, ⟨236, true, (173237/1000000)⟩, ⟨347, true, (355589/1000000)⟩, ⟨247, true, (310429/1000000)⟩, ⟨579, true, (75583/500000)⟩, ⟨689, true, (136347/500000)⟩, ⟨468, true, (324093/1000000)⟩, ⟨123, true, (577209/1000000)⟩, ⟨128, true, (81321/125000)⟩, ⟨18, true, (568313/1000000)⟩, ⟨279, true, (267713/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 30, 32, 33, 35, 37, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 55, 56, 59, 60, 63, 64, 66, 68, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 46, [35, 75, 89, 26, 34, 79, 69], ⟨357, true, (162591/500000)⟩⟩, ⟨.polynomial 47, [90, 25, 31, 80, 32, 76, 70], ⟨578, true, (312977/1000000)⟩⟩, ⟨.polynomial 108, [92, 14, 80, 52, 91, 26, 56], ⟨47, true, (192537/1000000)⟩⟩, ⟨.polynomial 133, [36, 75, 53, 16, 35, 76, 59], ⟨79, true, (246701/1000000)⟩⟩, ⟨.polynomial 119, [33, 76, 86, 55, 90, 17, 63], ⟨379, true, (17253/125000)⟩⟩, ⟨.polynomial 50, [33, 77, 54, 18, 32, 78, 61], ⟨279, true, (68607/250000)⟩⟩, ⟨.polynomial 120, [85, 78, 81, 29, 84, 22, 61], ⟨157, true, (123903/1000000)⟩⟩, ⟨.polynomial 136, [100, 78, 55], ⟨23, true, (122891/1000000)⟩⟩]
def state76 : List Endpoint := [⟨23, true, (122891/1000000)⟩, ⟨157, true, (123903/1000000)⟩, ⟨279, true, (68607/250000)⟩, ⟨379, true, (17253/125000)⟩, ⟨79, true, (246701/1000000)⟩, ⟨47, true, (192537/1000000)⟩, ⟨578, true, (312977/1000000)⟩, ⟨357, true, (162591/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 109, [17, 29, 11], ⟨34, true, (10983/15625)⟩⟩, ⟨.polynomial 121, [18, 50, 11], ⟨35, true, (770919/1000000)⟩⟩, ⟨.polynomial 55, [19, 18, 91], ⟨13, true, (508781/1000000)⟩⟩, ⟨.polynomial 94, [20, 18, 11], ⟨39, true, (62623/100000)⟩⟩, ⟨.polynomial 57, [33, 99, 59], ⟨48, true, (26321/40000)⟩⟩, ⟨.polynomial 59, [102, 49, 6], ⟨15, true, (58103/125000)⟩⟩, ⟨.polynomial 60, [55, 101, 18], ⟨58, true, (46733/62500)⟩⟩, ⟨.polynomial 61, [104, 11, 60], ⟨59, true, (490867/1000000)⟩⟩]
def state77 : List Endpoint := [⟨59, true, (490867/1000000)⟩, ⟨58, true, (46733/62500)⟩, ⟨15, true, (58103/125000)⟩, ⟨48, true, (26321/40000)⟩, ⟨39, true, (62623/100000)⟩, ⟨13, true, (508781/1000000)⟩, ⟨35, true, (770919/1000000)⟩, ⟨34, true, (10983/15625)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 62, [24, 103, 22], ⟨18, true, (144411/250000)⟩⟩, ⟨.polynomial 64, [104, 24, 63], ⟨89, true, (685757/1000000)⟩⟩, ⟨.polynomial 65, [60, 102, 21], ⟨234, true, (587283/1000000)⟩⟩, ⟨.polynomial 122, [103, 78, 24], ⟨468, false, (12517/31250)⟩⟩, ⟨.polynomial 110, [64, 14, 33], ⟨249, true, (358743/500000)⟩⟩, ⟨.polynomial 67, [31, 26, 27], ⟨128, true, (26499/40000)⟩⟩, ⟨.polynomial 131, [65, 37, 97], ⟨134, true, (721167/1000000)⟩⟩, ⟨.polynomial 111, [66, 18, 36], ⟨349, true, (313121/500000)⟩⟩]
def state78 : List Endpoint := [⟨349, true, (313121/500000)⟩, ⟨134, true, (721167/1000000)⟩, ⟨128, true, (26499/40000)⟩, ⟨249, true, (358743/500000)⟩, ⟨468, false, (12517/31250)⟩, ⟨234, true, (587283/1000000)⟩, ⟨89, true, (685757/1000000)⟩, ⟨18, true, (144411/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 69, [99, 80, 36], ⟨478, false, (84613/200000)⟩⟩, ⟨.polynomial 69, [100, 39, 37], ⟨148, true, (64411/100000)⟩⟩, ⟨.polynomial 71, [40, 39, 98], ⟨489, true, (107963/200000)⟩⟩, ⟨.polynomial 95, [20, 25, 39], ⟨158, true, (168451/250000)⟩⟩, ⟨.polynomial 74, [9], ⟨123, true, (587283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [100, 110, 37, 38, 16, 111, 3], ⟨468, true, (330919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [101, 111, 38, 39, 15, 52, 2], ⟨568, true, (72491/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [102, 112, 39, 40, 61, 70, 43], ⟨678, true, (112961/500000)⟩⟩]
def state79 : List Endpoint := [⟨678, true, (112961/500000)⟩, ⟨568, true, (72491/200000)⟩, ⟨468, true, (330919/1000000)⟩, ⟨123, true, (587283/1000000)⟩, ⟨158, true, (168451/250000)⟩, ⟨489, true, (107963/200000)⟩, ⟨148, true, (64411/100000)⟩, ⟨478, false, (84613/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [103, 113, 40, 41, 14, 50, 48], ⟨689, true, (281171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [102, 108, 69, 30, 101, 96], ⟨78, false, (601207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [103, 109, 70, 31, 18, 110, 108], ⟨579, true, (30451/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [101, 28, 71, 124, 56, 87, 60], ⟨467, true, (111557/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,9, false⟩, [100, 1, 32, 125, 100], ⟨79, false, (15897/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [101, 2, 33, 126, 132, 122, 16], ⟨247, true, (4881/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [102, 3, 34, 127, 29, 121, 14], ⟨347, true, (9079/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [103, 4, 35, 128, 26, 116, 12], ⟨478, true, (79883/250000)⟩⟩]
def state80 : List Endpoint := [⟨478, true, (79883/250000)⟩, ⟨347, true, (9079/25000)⟩, ⟨247, true, (4881/15625)⟩, ⟨79, false, (15897/50000)⟩, ⟨467, true, (111557/500000)⟩, ⟨579, true, (30451/200000)⟩, ⟨78, false, (601207/1000000)⟩, ⟨689, true, (281171/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨478, true, (79883/250000)⟩, ⟨347, true, (9079/25000)⟩, ⟨247, true, (4881/15625)⟩, ⟨79, false, (15897/50000)⟩, ⟨467, true, (111557/500000)⟩, ⟨579, true, (30451/200000)⟩, ⟨78, false, (601207/1000000)⟩, ⟨689, true, (281171/1000000)⟩, ⟨678, true, (112961/500000)⟩, ⟨568, true, (72491/200000)⟩, ⟨468, true, (330919/1000000)⟩, ⟨123, true, (587283/1000000)⟩, ⟨158, true, (168451/250000)⟩, ⟨478, false, (84613/200000)⟩, ⟨134, true, (721167/1000000)⟩, ⟨128, true, (26499/40000)⟩, ⟨468, false, (12517/31250)⟩, ⟨18, true, (144411/250000)⟩, ⟨15, true, (58103/125000)⟩, ⟨39, true, (62623/100000)⟩, ⟨13, true, (508781/1000000)⟩, ⟨35, true, (770919/1000000)⟩, ⟨34, true, (10983/15625)⟩, ⟨23, true, (122891/1000000)⟩, ⟨157, true, (123903/1000000)⟩, ⟨279, true, (68607/250000)⟩, ⟨379, true, (17253/125000)⟩, ⟨79, true, (246701/1000000)⟩, ⟨47, true, (192537/1000000)⟩, ⟨578, true, (312977/1000000)⟩, ⟨357, true, (162591/500000)⟩, ⟨367, true, (21319/125000)⟩, ⟨356, true, (41219/125000)⟩, ⟨346, true, (160523/500000)⟩, ⟨268, true, (83223/500000)⟩, ⟨168, true, (209797/1000000)⟩, ⟨69, true, (320063/1000000)⟩, ⟨16, true, (274847/1000000)⟩, ⟨36, true, (70467/500000)⟩, ⟨256, true, (3003/20000)⟩, ⟨178, true, (59231/250000)⟩, ⟨479, true, (132629/1000000)⟩, ⟨189, true, (112159/500000)⟩, ⟨139, true, (217179/1000000)⟩, ⟨138, true, (97349/500000)⟩, ⟨129, true, (6691/50000)⟩, ⟨146, true, (257783/500000)⟩, ⟨124, true, (71371/100000)⟩, ⟨78, true, (107639/200000)⟩, ⟨167, true, (101277/500000)⟩, ⟨27, true, (169197/1000000)⟩, ⟨67, true, (22399/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 20, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 56, 57, 59, 60, 65, 68, 70, 77, 78, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 35, 87, 37, 23, 11, 86], ⟨236, true, (176657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [64, 36, 88, 38, 70, 57], ⟨146, false, (298827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [65, 37, 89, 39, 29, 75, 74], ⟨679, true, (144639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [9, 11, 90, 54, 91, 76, 45], ⟨169, true, (35481/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [65, 37, 88, 3, 99, 26], ⟨46, true, (245987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 38, 89, 4, 99, 26, 95], ⟨56, true, (30297/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [65, 16, 40, 90, 56, 34, 54], ⟨67, true, (227079/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 56, 11, 82, 89, 51, 87], ⟨378, true, (26193/200000)⟩⟩]
def state81 : List Endpoint := [⟨378, true, (26193/200000)⟩, ⟨67, true, (227079/1000000)⟩, ⟨56, true, (30297/100000)⟩, ⟨46, true, (245987/1000000)⟩, ⟨169, true, (35481/250000)⟩, ⟨679, true, (144639/1000000)⟩, ⟨146, false, (298827/500000)⟩, ⟨236, true, (176657/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [64, 48, 8, 83, 103, 101, 99], ⟨27, true, (85183/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [64, 81, 50, 9, 56, 24, 54], ⟨127, true, (158771/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [65, 82, 51, 10, 24, 54, 53], ⟨137, true, (138927/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 83, 52, 11, 57, 46, 7], ⟨167, true, (103361/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [65, 84, 17, 41, 30, 29, 100], ⟨17, true, (125801/500000)⟩⟩, ⟨.polynomial 137, [51, 8, 46], ⟨34, true, (707967/1000000)⟩⟩, ⟨.polynomial 123, [52, 8, 46], ⟨35, true, (96707/125000)⟩⟩, ⟨.polynomial 0, [53, 8, 46], ⟨37, true, (107713/200000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (107713/200000)⟩, ⟨35, true, (96707/125000)⟩, ⟨34, true, (707967/1000000)⟩, ⟨17, true, (125801/500000)⟩, ⟨167, true, (103361/500000)⟩, ⟨137, true, (138927/500000)⟩, ⟨127, true, (158771/500000)⟩, ⟨27, true, (85183/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 96, [44, 3, 91], ⟨14, true, (537139/1000000)⟩⟩, ⟨.polynomial 75, [12, 104, 27], ⟨48, true, (334953/500000)⟩⟩, ⟨.polynomial 76, [107, 5, 42], ⟨15, true, (93701/200000)⟩⟩, ⟨.polynomial 2, [13, 106, 28], ⟨58, true, (30337/40000)⟩⟩, ⟨.polynomial 77, [109, 47, 25], ⟨59, true, (122989/250000)⟩⟩, ⟨.polynomial 4, [14, 108, 29], ⟨78, true, (546001/1000000)⟩⟩, ⟨.polynomial 5, [109, 58, 29], ⟨89, true, (347117/500000)⟩⟩, ⟨.polynomial 78, [22, 107, 56], ⟨234, true, (590703/1000000)⟩⟩]
def state83 : List Endpoint := [⟨234, true, (590703/1000000)⟩, ⟨89, true, (347117/500000)⟩, ⟨78, true, (546001/1000000)⟩, ⟨59, true, (122989/250000)⟩, ⟨58, true, (30337/40000)⟩, ⟨15, true, (93701/200000)⟩, ⟨48, true, (334953/500000)⟩, ⟨14, true, (537139/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 124, [23, 63, 56], ⟨235, true, (656559/1000000)⟩⟩, ⟨.polynomial 112, [27, 15, 100], ⟨124, true, (361463/500000)⟩⟩, ⟨.polynomial 97, [110, 60, 36], ⟨248, true, (118073/200000)⟩⟩, ⟨.polynomial 98, [29, 52, 68], ⟨249, true, (719441/1000000)⟩⟩, ⟨.polynomial 113, [29, 17, 103], ⟨134, true, (367007/500000)⟩⟩, ⟨.polynomial 134, [59, 18, 53], ⟨135, true, (726939/1000000)⟩⟩, ⟨.polynomial 80, [105, 34, 18], ⟨146, true, (130709/250000)⟩⟩, ⟨.polynomial 7, [106, 31, 71], ⟨148, true, (40591/62500)⟩⟩]
def state84 : List Endpoint := [⟨148, true, (40591/62500)⟩, ⟨146, true, (130709/250000)⟩, ⟨135, true, (726939/1000000)⟩, ⟨134, true, (367007/500000)⟩, ⟨249, true, (719441/1000000)⟩, ⟨248, true, (118073/200000)⟩, ⟨124, true, (361463/500000)⟩, ⟨235, true, (656559/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨148, true, (40591/62500)⟩, ⟨146, true, (130709/250000)⟩, ⟨135, true, (726939/1000000)⟩, ⟨134, true, (367007/500000)⟩, ⟨249, true, (719441/1000000)⟩, ⟨248, true, (118073/200000)⟩, ⟨124, true, (361463/500000)⟩, ⟨235, true, (656559/1000000)⟩, ⟨234, true, (590703/1000000)⟩, ⟨89, true, (347117/500000)⟩, ⟨78, true, (546001/1000000)⟩, ⟨59, true, (122989/250000)⟩, ⟨58, true, (30337/40000)⟩, ⟨15, true, (93701/200000)⟩, ⟨48, true, (334953/500000)⟩, ⟨14, true, (537139/1000000)⟩, ⟨37, true, (107713/200000)⟩, ⟨35, true, (96707/125000)⟩, ⟨34, true, (707967/1000000)⟩, ⟨17, true, (125801/500000)⟩, ⟨167, true, (103361/500000)⟩, ⟨27, true, (85183/500000)⟩, ⟨378, true, (26193/200000)⟩, ⟨67, true, (227079/1000000)⟩, ⟨56, true, (30297/100000)⟩, ⟨679, true, (144639/1000000)⟩, ⟨236, true, (176657/1000000)⟩, ⟨478, true, (79883/250000)⟩, ⟨347, true, (9079/25000)⟩, ⟨247, true, (4881/15625)⟩, ⟨79, false, (15897/50000)⟩, ⟨579, true, (30451/200000)⟩, ⟨689, true, (281171/1000000)⟩, ⟨468, true, (330919/1000000)⟩, ⟨123, true, (587283/1000000)⟩, ⟨158, true, (168451/250000)⟩, ⟨478, false, (84613/200000)⟩, ⟨128, true, (26499/40000)⟩, ⟨468, false, (12517/31250)⟩, ⟨18, true, (144411/250000)⟩, ⟨39, true, (62623/100000)⟩, ⟨13, true, (508781/1000000)⟩, ⟨379, true, (17253/125000)⟩, ⟨79, true, (246701/1000000)⟩, ⟨47, true, (192537/1000000)⟩, ⟨578, true, (312977/1000000)⟩, ⟨346, true, (160523/500000)⟩, ⟨168, true, (209797/1000000)⟩, ⟨178, true, (59231/250000)⟩, ⟨479, true, (132629/1000000)⟩, ⟨139, true, (217179/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨26, true, (12922328817587/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 42, 43, 44, 45, 47, 48, 49, 51, 52, 58, 59, 60, 61, 65, 67, 72, 73, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 99, [27, 49, 71], ⟨489, true, (545161/1000000)⟩⟩, ⟨.polynomial 115, [46, 32, 72], ⟨589, true, (69779/125000)⟩⟩, ⟨.polynomial 126, [9, 83, 87, 84, 62], ⟨358, true, (109919/1000000)⟩⟩, ⟨.polynomial 138, [96, 49, 21, 86, 63], ⟨46, true, (246699/1000000)⟩⟩, ⟨.polynomial 139, [48, 80, 18, 81, 40], ⟨45, true, (37917/200000)⟩⟩, ⟨.polynomial 100, [96, 55, 92, 39, 75], ⟨129, true, (136693/1000000)⟩⟩, ⟨.polynomial 101, [21, 79, 93, 84, 71], ⟨149, true, (1754/15625)⟩⟩, ⟨.polynomial 118, [96, 88, 21, 92, 65], ⟨38, true, (120717/1000000)⟩⟩]
def state85 : List Endpoint := [⟨38, true, (120717/1000000)⟩, ⟨149, true, (1754/15625)⟩, ⟨129, true, (136693/1000000)⟩, ⟨45, true, (37917/200000)⟩, ⟨46, true, (246699/1000000)⟩, ⟨358, true, (109919/1000000)⟩, ⟨589, true, (69779/125000)⟩, ⟨489, true, (545161/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 128, [89, 55, 87, 8, 46], ⟨138, true, (12469/62500)⟩⟩, ⟨.polynomial 103, [90, 41, 88, 8, 47], ⟨389, true, (191861/1000000)⟩⟩, ⟨.polynomial 129, [50, 82, 97, 52, 40], ⟨139, true, (4471/20000)⟩⟩, ⟨.polynomial 135, [98, 82, 20, 83, 41], ⟨189, true, (3598/15625)⟩⟩, ⟨.polynomial 23, [86, 24, 60, 7, 12, 100, 77], ⟨478, true, (160647/500000)⟩⟩, ⟨.polynomial 24, [87, 24, 85, 8, 6, 101, 78], ⟨479, true, (134881/1000000)⟩⟩, ⟨.polynomial 25, [85, 27, 2, 102, 86, 26, 77], ⟨178, true, (240627/1000000)⟩⟩, ⟨.polynomial 27, [99, 101, 66, 104, 98, 27, 82], ⟨256, true, (75749/500000)⟩⟩]
def state86 : List Endpoint := [⟨256, true, (75749/500000)⟩, ⟨178, true, (240627/1000000)⟩, ⟨479, true, (134881/1000000)⟩, ⟨478, true, (160647/500000)⟩, ⟨189, true, (3598/15625)⟩, ⟨139, true, (4471/20000)⟩, ⟨389, true, (191861/1000000)⟩, ⟨138, true, (12469/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 28, [22, 102, 17, 105, 99, 55, 83], ⟨126, true, (145163/500000)⟩⟩, ⟨.polynomial 33, [96, 110, 103, 25, 9, 100, 75], ⟨36, true, (35703/250000)⟩⟩, ⟨.polynomial 35, [65, 111, 104, 24, 57, 101, 76], ⟨16, true, (139643/500000)⟩⟩, ⟨.polynomial 89, [105, 23, 51, 112, 28, 102, 77], ⟨69, true, (327891/1000000)⟩⟩, ⟨.polynomial 36, [100, 25, 99, 26, 11, 103, 80], ⟨168, true, (213169/1000000)⟩⟩, ⟨.polynomial 140, [37, 15, 63, 112, 64, 55, 90], ⟨127, true, (321201/1000000)⟩⟩, ⟨.polynomial 39, [112, 13, 108, 56, 111, 102, 92], ⟨268, true, (84531/500000)⟩⟩, ⟨.polynomial 42, [47, 14, 109, 25, 35, 103, 93], ⟨568, true, (90707/250000)⟩⟩]
def state87 : List Endpoint := [⟨568, true, (90707/250000)⟩, ⟨268, true, (84531/500000)⟩, ⟨127, true, (321201/1000000)⟩, ⟨168, true, (213169/1000000)⟩, ⟨69, true, (327891/1000000)⟩, ⟨16, true, (139643/500000)⟩, ⟨36, true, (35703/250000)⟩, ⟨126, true, (145163/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 105, [39, 103, 24, 6, 38, 104, 86], ⟨346, true, (164151/500000)⟩⟩, ⟨.polynomial 106, [38, 104, 60, 7, 37, 105, 87], ⟨356, true, (5263/15625)⟩⟩, ⟨.polynomial 130, [45, 105, 11, 8, 36, 106, 88], ⟨367, true, (86911/500000)⟩⟩, ⟨.polynomial 132, [15, 9, 36, 107, 114, 106, 89], ⟨369, true, (169909/1000000)⟩⟩, ⟨.polynomial 46, [45, 102, 116, 31, 44, 106, 96], ⟨357, true, (331063/1000000)⟩⟩, ⟨.polynomial 47, [117, 29, 39, 107, 41, 103, 97], ⟨578, true, (39709/125000)⟩⟩, ⟨.polynomial 108, [25, 15, 107, 69, 118, 30, 83], ⟨47, true, (98531/500000)⟩⟩, ⟨.polynomial 133, [46, 102, 70, 17, 45, 103, 86], ⟨79, true, (252551/1000000)⟩⟩]
def state88 : List Endpoint := [⟨79, true, (252551/1000000)⟩, ⟨47, true, (98531/500000)⟩, ⟨578, true, (39709/125000)⟩, ⟨357, true, (331063/1000000)⟩, ⟨369, true, (169909/1000000)⟩, ⟨367, true, (86911/500000)⟩, ⟨356, true, (5263/15625)⟩, ⟨346, true, (164151/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨79, true, (252551/1000000)⟩, ⟨47, true, (98531/500000)⟩, ⟨578, true, (39709/125000)⟩, ⟨357, true, (331063/1000000)⟩, ⟨369, true, (169909/1000000)⟩, ⟨367, true, (86911/500000)⟩, ⟨356, true, (5263/15625)⟩, ⟨346, true, (164151/500000)⟩, ⟨568, true, (90707/250000)⟩, ⟨268, true, (84531/500000)⟩, ⟨127, true, (321201/1000000)⟩, ⟨168, true, (213169/1000000)⟩, ⟨69, true, (327891/1000000)⟩, ⟨16, true, (139643/500000)⟩, ⟨36, true, (35703/250000)⟩, ⟨126, true, (145163/500000)⟩, ⟨256, true, (75749/500000)⟩, ⟨178, true, (240627/1000000)⟩, ⟨479, true, (134881/1000000)⟩, ⟨478, true, (160647/500000)⟩, ⟨189, true, (3598/15625)⟩, ⟨139, true, (4471/20000)⟩, ⟨389, true, (191861/1000000)⟩, ⟨138, true, (12469/62500)⟩, ⟨129, true, (136693/1000000)⟩, ⟨45, true, (37917/200000)⟩, ⟨46, true, (246699/1000000)⟩, ⟨358, true, (109919/1000000)⟩, ⟨589, true, (69779/125000)⟩, ⟨146, true, (130709/250000)⟩, ⟨248, true, (118073/200000)⟩, ⟨124, true, (361463/500000)⟩, ⟨78, true, (546001/1000000)⟩, ⟨37, true, (107713/200000)⟩, ⟨17, true, (125801/500000)⟩, ⟨167, true, (103361/500000)⟩, ⟨27, true, (85183/500000)⟩, ⟨378, true, (26193/200000)⟩, ⟨67, true, (227079/1000000)⟩, ⟨56, true, (30297/100000)⟩, ⟨679, true, (144639/1000000)⟩, ⟨236, true, (176657/1000000)⟩, ⟨347, true, (9079/25000)⟩, ⟨247, true, (4881/15625)⟩, ⟨579, true, (30451/200000)⟩, ⟨689, true, (281171/1000000)⟩, ⟨468, true, (330919/1000000)⟩, ⟨123, true, (587283/1000000)⟩, ⟨128, true, (26499/40000)⟩, ⟨468, false, (12517/31250)⟩, ⟨13, true, (508781/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 33, 37, 38, 42, 48, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 69, 70, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 50, [31, 70, 48, 18, 30, 71, 54], ⟨279, true, (280869/1000000)⟩⟩, ⟨.polynomial 141, [8, 71, 79, 19, 81, 41, 50], ⟨379, true, (70563/500000)⟩⟩, ⟨.polynomial 142, [52, 72, 36, 24, 35, 22, 62], ⟨137, true, (281213/1000000)⟩⟩, ⟨.polynomial 120, [80, 73, 76, 31, 79, 23, 56], ⟨157, true, (62811/500000)⟩⟩, ⟨.polynomial 136, [93, 73, 51], ⟨23, true, (26593/200000)⟩⟩, ⟨.polynomial 109, [19, 31, 12], ⟨34, true, (717813/1000000)⟩⟩, ⟨.polynomial 121, [20, 45, 12], ⟨35, true, (391307/500000)⟩⟩, ⟨.polynomial 55, [21, 20, 86], ⟨13, true, (257549/500000)⟩⟩]
def state89 : List Endpoint := [⟨13, true, (257549/500000)⟩, ⟨35, true, (391307/500000)⟩, ⟨34, true, (717813/1000000)⟩, ⟨23, true, (26593/200000)⟩, ⟨157, true, (62811/500000)⟩, ⟨137, true, (281213/1000000)⟩, ⟨379, true, (70563/500000)⟩, ⟨279, true, (280869/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 55, [77, 22, 87], ⟨16, false, (155753/500000)⟩⟩, ⟨.polynomial 143, [23, 47, 14], ⟨37, true, (543713/1000000)⟩⟩, ⟨.polynomial 94, [24, 22, 14], ⟨39, true, (160153/250000)⟩⟩, ⟨.polynomial 57, [37, 96, 57], ⟨48, true, (335309/500000)⟩⟩, ⟨.polynomial 59, [99, 46, 8], ⟨15, true, (29389/62500)⟩⟩, ⟨.polynomial 60, [52, 98, 21], ⟨58, true, (379399/500000)⟩⟩, ⟨.polynomial 61, [101, 14, 58], ⟨59, true, (248903/500000)⟩⟩, ⟨.polynomial 62, [28, 100, 26], ⟨18, true, (117091/200000)⟩⟩]
def state90 : List Endpoint := [⟨18, true, (117091/200000)⟩, ⟨59, true, (248903/500000)⟩, ⟨58, true, (379399/500000)⟩, ⟨15, true, (29389/62500)⟩, ⟨48, true, (335309/500000)⟩, ⟨39, true, (160153/250000)⟩, ⟨37, true, (543713/1000000)⟩, ⟨16, false, (155753/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [101, 28, 61], ⟨89, true, (351031/500000)⟩⟩, ⟨.polynomial 65, [58, 99, 24], ⟨234, true, (597959/1000000)⟩⟩, ⟨.polynomial 144, [61, 28, 91], ⟨124, true, (145317/200000)⟩⟩, ⟨.polynomial 122, [101, 76, 28], ⟨468, false, (49741/125000)⟩⟩, ⟨.polynomial 110, [63, 19, 38], ⟨249, true, (364067/500000)⟩⟩, ⟨.polynomial 67, [36, 30, 32], ⟨128, true, (672557/1000000)⟩⟩, ⟨.polynomial 131, [64, 19, 95], ⟨134, true, (737373/1000000)⟩⟩, ⟨.polynomial 111, [65, 21, 41], ⟨349, true, (639167/1000000)⟩⟩]
def state91 : List Endpoint := [⟨349, true, (639167/1000000)⟩, ⟨134, true, (737373/1000000)⟩, ⟨128, true, (672557/1000000)⟩, ⟨249, true, (364067/500000)⟩, ⟨468, false, (49741/125000)⟩, ⟨124, true, (145317/200000)⟩, ⟨234, true, (597959/1000000)⟩, ⟨89, true, (351031/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 69, [97, 78, 41], ⟨478, false, (209681/500000)⟩⟩, ⟨.polynomial 69, [98, 44, 42], ⟨148, true, (654921/1000000)⟩⟩, ⟨.polynomial 71, [45, 44, 96], ⟨489, true, (21967/40000)⟩⟩, ⟨.polynomial 95, [23, 29, 44], ⟨158, true, (683921/1000000)⟩⟩, ⟨.polynomial 74, [10], ⟨123, true, (597959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [98, 108, 42, 43, 54, 110, 106], ⟨456, true, (67367/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [99, 109, 43, 44, 18, 110, 4], ⟨468, true, (337771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [100, 110, 44, 45, 17, 58, 3], ⟨568, true, (369951/1000000)⟩⟩]
def state92 : List Endpoint := [⟨568, true, (369951/1000000)⟩, ⟨468, true, (337771/1000000)⟩, ⟨456, true, (67367/500000)⟩, ⟨123, true, (597959/1000000)⟩, ⟨158, true, (683921/1000000)⟩, ⟨489, true, (21967/40000)⟩, ⟨148, true, (654921/1000000)⟩, ⟨478, false, (209681/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 111, 45, 46, 64, 69, 49], ⟨678, true, (230101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 112, 46, 47, 16, 55, 53], ⟨689, true, (4509/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [101, 107, 68, 35, 100, 95], ⟨78, false, (150069/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [102, 108, 69, 36, 20, 109, 107], ⟨579, true, (153289/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [100, 32, 70, 123, 62, 6, 65], ⟨467, true, (113189/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,9, false⟩, [99, 1, 37, 124, 99], ⟨79, false, (158453/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [100, 2, 38, 125, 129, 121, 17], ⟨247, true, (78583/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [101, 3, 39, 126, 33, 120, 15], ⟨347, true, (185207/500000)⟩⟩]
def state93 : List Endpoint := [⟨347, true, (185207/500000)⟩, ⟨247, true, (78583/250000)⟩, ⟨79, false, (158453/500000)⟩, ⟨467, true, (113189/500000)⟩, ⟨579, true, (153289/1000000)⟩, ⟨78, false, (150069/250000)⟩, ⟨689, true, (4509/15625)⟩, ⟨678, true, (230101/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨347, true, (185207/500000)⟩, ⟨247, true, (78583/250000)⟩, ⟨79, false, (158453/500000)⟩, ⟨467, true, (113189/500000)⟩, ⟨579, true, (153289/1000000)⟩, ⟨78, false, (150069/250000)⟩, ⟨689, true, (4509/15625)⟩, ⟨678, true, (230101/1000000)⟩, ⟨568, true, (369951/1000000)⟩, ⟨468, true, (337771/1000000)⟩, ⟨123, true, (597959/1000000)⟩, ⟨158, true, (683921/1000000)⟩, ⟨489, true, (21967/40000)⟩, ⟨478, false, (209681/500000)⟩, ⟨134, true, (737373/1000000)⟩, ⟨128, true, (672557/1000000)⟩, ⟨468, false, (49741/125000)⟩, ⟨124, true, (145317/200000)⟩, ⟨18, true, (117091/200000)⟩, ⟨15, true, (29389/62500)⟩, ⟨48, true, (335309/500000)⟩, ⟨39, true, (160153/250000)⟩, ⟨37, true, (543713/1000000)⟩, ⟨16, false, (155753/500000)⟩, ⟨13, true, (257549/500000)⟩, ⟨35, true, (391307/500000)⟩, ⟨34, true, (717813/1000000)⟩, ⟨23, true, (26593/200000)⟩, ⟨157, true, (62811/500000)⟩, ⟨379, true, (70563/500000)⟩, ⟨279, true, (280869/1000000)⟩, ⟨79, true, (252551/1000000)⟩, ⟨47, true, (98531/500000)⟩, ⟨578, true, (39709/125000)⟩, ⟨357, true, (331063/1000000)⟩, ⟨369, true, (169909/1000000)⟩, ⟨367, true, (86911/500000)⟩, ⟨356, true, (5263/15625)⟩, ⟨346, true, (164151/500000)⟩, ⟨268, true, (84531/500000)⟩, ⟨168, true, (213169/1000000)⟩, ⟨69, true, (327891/1000000)⟩, ⟨16, true, (139643/500000)⟩, ⟨36, true, (35703/250000)⟩, ⟨256, true, (75749/500000)⟩, ⟨178, true, (240627/1000000)⟩, ⟨479, true, (134881/1000000)⟩, ⟨189, true, (3598/15625)⟩, ⟨139, true, (4471/20000)⟩, ⟨138, true, (12469/62500)⟩, ⟨129, true, (136693/1000000)⟩, ⟨45, true, (37917/200000)⟩, ⟨146, true, (130709/250000)⟩, ⟨167, true, (103361/500000)⟩, ⟨27, true, (85183/500000)⟩, ⟨67, true, (227079/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 56, 57, 58, 60, 61, 63, 64, 65, 69, 75, 76, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [67, 4, 31, 91, 20, 80, 12], ⟨478, true, (162771/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 41, 90, 43, 28, 11, 89], ⟨236, true, (22731/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [68, 42, 91, 44, 74, 61], ⟨146, false, (3731/6250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [69, 43, 92, 45, 34, 79, 78], ⟨679, true, (73733/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [9, 11, 93, 59, 94, 80, 51], ⟨169, true, (4529/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [69, 43, 92, 3, 100, 31], ⟨46, true, (251407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 44, 93, 4, 100, 31, 57], ⟨56, true, (307171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 45, 94, 5, 61, 29, 39], ⟨67, true, (23033/100000)⟩⟩]
def state94 : List Endpoint := [⟨67, true, (23033/100000)⟩, ⟨56, true, (307171/1000000)⟩, ⟨46, true, (251407/1000000)⟩, ⟨169, true, (4529/31250)⟩, ⟨679, true, (73733/500000)⟩, ⟨146, false, (3731/6250)⟩, ⟨236, true, (22731/125000)⟩, ⟨478, true, (162771/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [70, 17, 47, 95, 103, 100], ⟨26, true, (51849/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [71, 18, 48, 96, 73, 94], ⟨346, false, (384823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 63, 13, 88, 95, 59, 93], ⟨378, true, (33347/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [70, 56, 10, 89, 106, 104, 103], ⟨27, true, (85697/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [70, 87, 58, 11, 29, 27, 62], ⟨127, true, (81249/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [71, 88, 59, 12, 27, 62, 61], ⟨137, true, (57037/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [72, 89, 60, 13, 66, 54, 9], ⟨167, true, (105307/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [71, 90, 19, 48, 34, 33, 105], ⟨17, true, (127411/500000)⟩⟩]
def state95 : List Endpoint := [⟨17, true, (127411/500000)⟩, ⟨167, true, (105307/500000)⟩, ⟨137, true, (57037/200000)⟩, ⟨127, true, (81249/250000)⟩, ⟨27, true, (85697/500000)⟩, ⟨378, true, (33347/250000)⟩, ⟨346, false, (384823/1000000)⟩, ⟨26, true, (51849/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 137, [59, 10, 54], ⟨34, true, (722521/1000000)⟩⟩, ⟨.polynomial 123, [60, 10, 54], ⟨35, true, (157363/200000)⟩⟩, ⟨.polynomial 0, [61, 10, 54], ⟨37, true, (136741/250000)⟩⟩, ⟨.polynomial 96, [51, 3, 97], ⟨14, true, (136221/250000)⟩⟩, ⟨.polynomial 75, [14, 109, 29], ⟨48, true, (341089/500000)⟩⟩, ⟨.polynomial 76, [112, 5, 49], ⟨15, true, (118361/250000)⟩⟩, ⟨.polynomial 2, [15, 111, 30], ⟨58, true, (385061/500000)⟩⟩, ⟨.polynomial 77, [114, 54, 27], ⟨59, true, (12471/25000)⟩⟩]
def state96 : List Endpoint := [⟨59, true, (12471/25000)⟩, ⟨58, true, (385061/500000)⟩, ⟨15, true, (118361/250000)⟩, ⟨48, true, (341089/500000)⟩, ⟨14, true, (136221/250000)⟩, ⟨37, true, (136741/250000)⟩, ⟨35, true, (157363/200000)⟩, ⟨34, true, (722521/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 4, [16, 113, 31], ⟨78, true, (553431/1000000)⟩⟩, ⟨.polynomial 5, [114, 66, 31], ⟨89, true, (709467/1000000)⟩⟩, ⟨.polynomial 78, [24, 113, 64], ⟨234, true, (12063/20000)⟩⟩, ⟨.polynomial 124, [25, 71, 64], ⟨235, true, (335089/500000)⟩⟩, ⟨.polynomial 112, [29, 15, 106], ⟨124, true, (91541/125000)⟩⟩, ⟨.polynomial 97, [116, 68, 38], ⟨248, true, (599833/1000000)⟩⟩, ⟨.polynomial 98, [31, 60, 76], ⟨249, true, (365041/500000)⟩⟩, ⟨.polynomial 113, [31, 17, 109], ⟨134, true, (748599/1000000)⟩⟩]
def state97 : List Endpoint := [⟨134, true, (748599/1000000)⟩, ⟨249, true, (365041/500000)⟩, ⟨248, true, (599833/1000000)⟩, ⟨124, true, (91541/125000)⟩, ⟨235, true, (335089/500000)⟩, ⟨234, true, (12063/20000)⟩, ⟨89, true, (709467/1000000)⟩, ⟨78, true, (553431/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨134, true, (748599/1000000)⟩, ⟨249, true, (365041/500000)⟩, ⟨248, true, (599833/1000000)⟩, ⟨124, true, (91541/125000)⟩, ⟨235, true, (335089/500000)⟩, ⟨234, true, (12063/20000)⟩, ⟨89, true, (709467/1000000)⟩, ⟨78, true, (553431/1000000)⟩, ⟨59, true, (12471/25000)⟩, ⟨58, true, (385061/500000)⟩, ⟨15, true, (118361/250000)⟩, ⟨48, true, (341089/500000)⟩, ⟨14, true, (136221/250000)⟩, ⟨37, true, (136741/250000)⟩, ⟨35, true, (157363/200000)⟩, ⟨34, true, (722521/1000000)⟩, ⟨167, true, (105307/500000)⟩, ⟨137, true, (57037/200000)⟩, ⟨27, true, (85697/500000)⟩, ⟨378, true, (33347/250000)⟩, ⟨346, false, (384823/1000000)⟩, ⟨26, true, (51849/500000)⟩, ⟨67, true, (23033/100000)⟩, ⟨679, true, (73733/500000)⟩, ⟨236, true, (22731/125000)⟩, ⟨478, true, (162771/500000)⟩, ⟨347, true, (185207/500000)⟩, ⟨247, true, (78583/250000)⟩, ⟨79, false, (158453/500000)⟩, ⟨467, true, (113189/500000)⟩, ⟨579, true, (153289/1000000)⟩, ⟨689, true, (4509/15625)⟩, ⟨123, true, (597959/1000000)⟩, ⟨158, true, (683921/1000000)⟩, ⟨478, false, (209681/500000)⟩, ⟨468, false, (49741/125000)⟩, ⟨18, true, (117091/200000)⟩, ⟨39, true, (160153/250000)⟩, ⟨16, false, (155753/500000)⟩, ⟨13, true, (257549/500000)⟩, ⟨23, true, (26593/200000)⟩, ⟨157, true, (62811/500000)⟩, ⟨379, true, (70563/500000)⟩, ⟨79, true, (252551/1000000)⟩, ⟨47, true, (98531/500000)⟩, ⟨578, true, (39709/125000)⟩, ⟨357, true, (331063/1000000)⟩, ⟨369, true, (169909/1000000)⟩, ⟨356, true, (5263/15625)⟩, ⟨346, true, (164151/500000)⟩, ⟨168, true, (213169/1000000)⟩, ⟨36, true, (35703/250000)⟩, ⟨178, true, (240627/1000000)⟩, ⟨479, true, (134881/1000000)⟩, ⟨139, true, (4471/20000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨39, false, (90749888413489089/126002000000000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 38, 42, 43, 45, 48, 50, 53, 55, 56, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 72, 75, 77, 78, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 114, [26, 42, 53], ⟨349, true, (646421/1000000)⟩⟩, ⟨.polynomial 134, [47, 18, 42], ⟨135, true, (74187/100000)⟩⟩, ⟨.polynomial 80, [79, 31, 18], ⟨146, true, (66249/125000)⟩⟩, ⟨.polynomial 7, [80, 28, 55], ⟨148, true, (659169/1000000)⟩⟩, ⟨.polynomial 115, [49, 34, 78], ⟨589, true, (563961/1000000)⟩⟩, ⟨.polynomial 145, [97, 11, 96, 94, 70], ⟨29, true, (66741/500000)⟩⟩, ⟨.polynomial 146, [42, 49, 95, 13, 70], ⟨17, true, (51049/200000)⟩⟩, ⟨.polynomial 126, [11, 91, 94, 92, 70], ⟨358, true, (111839/1000000)⟩⟩]
def state98 : List Endpoint := [⟨358, true, (111839/1000000)⟩, ⟨17, true, (51049/200000)⟩, ⟨29, true, (66741/500000)⟩, ⟨589, true, (563961/1000000)⟩, ⟨148, true, (659169/1000000)⟩, ⟨146, true, (66249/125000)⟩, ⟨135, true, (74187/100000)⟩, ⟨349, true, (646421/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 11, [8, 90, 92, 91, 28], ⟨138, true, (50847/250000)⟩⟩, ⟨.polynomial 12, [93, 56, 8, 91, 29], ⟨389, true, (98641/500000)⟩⟩, ⟨.polynomial 138, [104, 59, 25, 96, 73], ⟨46, true, (252071/1000000)⟩⟩, ⟨.polynomial 139, [55, 90, 22, 91, 45], ⟨45, true, (38997/200000)⟩⟩, ⟨.polynomial 147, [39, 91, 14, 92, 46], ⟨245, true, (20273/100000)⟩⟩, ⟨.polynomial 148, [105, 4, 49, 45, 86], ⟨128, true, (84273/125000)⟩⟩, ⟨.polynomial 100, [106, 68, 103, 46, 87], ⟨129, true, (13959/100000)⟩⟩, ⟨.polynomial 101, [27, 91, 104, 96, 83], ⟨149, true, (28393/250000)⟩⟩]
def state99 : List Endpoint := [⟨149, true, (28393/250000)⟩, ⟨129, true, (13959/100000)⟩, ⟨128, true, (84273/125000)⟩, ⟨245, true, (20273/100000)⟩, ⟨45, true, (38997/200000)⟩, ⟨46, true, (252071/1000000)⟩, ⟨389, true, (98641/500000)⟩, ⟨138, true, (50847/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 118, [107, 100, 27, 103, 77], ⟨38, true, (122447/1000000)⟩⟩, ⟨.polynomial 128, [101, 67, 99, 13, 52], ⟨138, true, (101937/500000)⟩⟩, ⟨.polynomial 129, [55, 93, 107, 60, 46], ⟨139, true, (22941/100000)⟩⟩, ⟨.polynomial 135, [108, 93, 25, 94, 47], ⟨189, true, (235493/1000000)⟩⟩, ⟨.polynomial 23, [97, 29, 72, 8, 16, 110, 88], ⟨478, true, (328589/1000000)⟩⟩, ⟨.polynomial 24, [98, 29, 96, 9, 5, 111, 89], ⟨479, true, (17149/125000)⟩⟩, ⟨.polynomial 25, [96, 32, 2, 112, 97, 31, 88], ⟨178, true, (61059/250000)⟩⟩, ⟨.polynomial 149, [37, 109, 71, 117, 74, 10, 86], ⟨56, true, (154451/500000)⟩⟩]
def state100 : List Endpoint := [⟨56, true, (154451/500000)⟩, ⟨178, true, (61059/250000)⟩, ⟨479, true, (17149/125000)⟩, ⟨478, true, (328589/1000000)⟩, ⟨189, true, (235493/1000000)⟩, ⟨139, true, (22941/100000)⟩, ⟨138, true, (101937/500000)⟩, ⟨38, true, (122447/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 33, [106, 118, 112, 29, 7, 110, 85], ⟨36, true, (144809/1000000)⟩⟩, ⟨.polynomial 35, [75, 119, 113, 28, 61, 111, 86], ⟨16, true, (56651/200000)⟩⟩, ⟨.polynomial 35, [76, 120, 114, 29, 62, 112, 64], ⟨248, true, (300067/500000)⟩⟩, ⟨.polynomial 89, [115, 28, 58, 121, 33, 113, 88], ⟨69, true, (167463/500000)⟩⟩, ⟨.polynomial 36, [111, 1, 110, 31, 10, 114, 91], ⟨168, true, (216487/1000000)⟩⟩, ⟨.polynomial 140, [42, 14, 71, 121, 72, 61, 101], ⟨127, true, (333909/1000000)⟩⟩, ⟨.polynomial 39, [51, 12, 118, 62, 121, 113, 103], ⟨268, true, (171971/1000000)⟩⟩, ⟨.polynomial 42, [7, 13, 119, 29, 40, 114, 104], ⟨568, true, (185991/500000)⟩⟩]
def state101 : List Endpoint := [⟨568, true, (185991/500000)⟩, ⟨268, true, (171971/1000000)⟩, ⟨127, true, (333909/1000000)⟩, ⟨168, true, (216487/1000000)⟩, ⟨69, true, (167463/500000)⟩, ⟨248, true, (300067/500000)⟩, ⟨16, true, (56651/200000)⟩, ⟨36, true, (144809/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨568, true, (185991/500000)⟩, ⟨268, true, (171971/1000000)⟩, ⟨127, true, (333909/1000000)⟩, ⟨168, true, (216487/1000000)⟩, ⟨69, true, (167463/500000)⟩, ⟨248, true, (300067/500000)⟩, ⟨16, true, (56651/200000)⟩, ⟨36, true, (144809/1000000)⟩, ⟨56, true, (154451/500000)⟩, ⟨178, true, (61059/250000)⟩, ⟨479, true, (17149/125000)⟩, ⟨478, true, (328589/1000000)⟩, ⟨189, true, (235493/1000000)⟩, ⟨139, true, (22941/100000)⟩, ⟨138, true, (101937/500000)⟩, ⟨129, true, (13959/100000)⟩, ⟨128, true, (84273/125000)⟩, ⟨245, true, (20273/100000)⟩, ⟨45, true, (38997/200000)⟩, ⟨46, true, (252071/1000000)⟩, ⟨389, true, (98641/500000)⟩, ⟨358, true, (111839/1000000)⟩, ⟨17, true, (51049/200000)⟩, ⟨29, true, (66741/500000)⟩, ⟨589, true, (563961/1000000)⟩, ⟨148, true, (659169/1000000)⟩, ⟨146, true, (66249/125000)⟩, ⟨134, true, (748599/1000000)⟩, ⟨124, true, (91541/125000)⟩, ⟨89, true, (709467/1000000)⟩, ⟨78, true, (553431/1000000)⟩, ⟨58, true, (385061/500000)⟩, ⟨15, true, (118361/250000)⟩, ⟨48, true, (341089/500000)⟩, ⟨14, true, (136221/250000)⟩, ⟨37, true, (136741/250000)⟩, ⟨35, true, (157363/200000)⟩, ⟨27, true, (85697/500000)⟩, ⟨378, true, (33347/250000)⟩, ⟨67, true, (23033/100000)⟩, ⟨679, true, (73733/500000)⟩, ⟨236, true, (22731/125000)⟩, ⟨347, true, (185207/500000)⟩, ⟨247, true, (78583/250000)⟩, ⟨579, true, (153289/1000000)⟩, ⟨689, true, (4509/15625)⟩, ⟨123, true, (597959/1000000)⟩, ⟨158, true, (683921/1000000)⟩, ⟨468, false, (49741/125000)⟩, ⟨18, true, (117091/200000)⟩, ⟨13, true, (257549/500000)⟩, ⟨23, true, (26593/200000)⟩, ⟨157, true, (62811/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 35, 38, 39, 41, 42, 43, 44, 45, 46, 50, 51, 54, 55, 56, 58, 59, 62, 63, 64, 65, 67, 68, 71, 72, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 105, [34, 79, 25, 7, 33, 80, 63], ⟨346, true, (335613/1000000)⟩⟩, ⟨.polynomial 106, [33, 80, 48, 8, 32, 81, 64], ⟨356, true, (343811/1000000)⟩⟩, ⟨.polynomial 130, [24, 81, 11, 9, 32, 82, 65], ⟨367, true, (177077/1000000)⟩⟩, ⟨.polynomial 132, [15, 10, 32, 83, 89, 82, 66], ⟨369, true, (1393/8000)⟩⟩, ⟨.polynomial 46, [40, 78, 91, 31, 39, 82, 73], ⟨357, true, (42107/125000)⟩⟩, ⟨.polynomial 150, [85, 38, 11, 86, 12, 30, 75], ⟨468, true, (21153/62500)⟩⟩, ⟨.polynomial 151, [57, 58, 52, 93, 95, 1, 76], ⟨257, true, (189361/1000000)⟩⟩, ⟨.polynomial 152, [32, 94, 56, 84, 40, 59, 76], ⟨578, true, (322603/1000000)⟩⟩]
def state102 : List Endpoint := [⟨578, true, (322603/1000000)⟩, ⟨257, true, (189361/1000000)⟩, ⟨468, true, (21153/62500)⟩, ⟨357, true, (42107/125000)⟩, ⟨369, true, (1393/8000)⟩, ⟨367, true, (177077/1000000)⟩, ⟨356, true, (343811/1000000)⟩, ⟨346, true, (335613/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 108, [26, 17, 85, 57, 95, 33, 62], ⟨47, true, (25193/125000)⟩⟩, ⟨.polynomial 133, [43, 80, 58, 19, 42, 81, 65], ⟨79, true, (258219/1000000)⟩⟩, ⟨.polynomial 50, [38, 81, 26, 20, 15, 82, 66], ⟨279, true, (287403/1000000)⟩⟩, ⟨.polynomial 141, [10, 82, 90, 21, 92, 51, 59], ⟨379, true, (144963/1000000)⟩⟩, ⟨.polynomial 142, [62, 83, 34, 32, 47, 24, 74], ⟨137, true, (145383/500000)⟩⟩, ⟨.polynomial 120, [91, 84, 87, 37, 90, 25, 68], ⟨157, true, (12713/100000)⟩⟩, ⟨.polynomial 136, [103, 84, 60], ⟨23, true, (143641/1000000)⟩⟩, ⟨.polynomial 109, [22, 34, 14], ⟨34, true, (732493/1000000)⟩⟩]
def state103 : List Endpoint := [⟨34, true, (732493/1000000)⟩, ⟨23, true, (143641/1000000)⟩, ⟨157, true, (12713/100000)⟩, ⟨137, true, (145383/500000)⟩, ⟨379, true, (144963/1000000)⟩, ⟨279, true, (287403/1000000)⟩, ⟨79, true, (258219/1000000)⟩, ⟨47, true, (25193/125000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 121, [23, 24, 14], ⟨35, true, (398761/500000)⟩⟩, ⟨.polynomial 55, [87, 24, 97], ⟨16, false, (309509/1000000)⟩⟩, ⟨.polynomial 143, [25, 57, 15], ⟨37, true, (69027/125000)⟩⟩, ⟨.polynomial 94, [26, 23, 15], ⟨39, true, (32693/50000)⟩⟩, ⟨.polynomial 153, [11, 42, 94], ⟨14, true, (549789/1000000)⟩⟩, ⟨.polynomial 57, [40, 106, 15], ⟨48, true, (683519/1000000)⟩⟩, ⟨.polynomial 58, [13, 12, 32], ⟨49, true, (119391/200000)⟩⟩, ⟨.polynomial 59, [110, 45, 9], ⟨15, true, (3803/8000)⟩⟩]
def state104 : List Endpoint := [⟨15, true, (3803/8000)⟩, ⟨49, true, (119391/200000)⟩, ⟨48, true, (683519/1000000)⟩, ⟨14, true, (549789/1000000)⟩, ⟨39, true, (32693/50000)⟩, ⟨37, true, (69027/125000)⟩, ⟨16, false, (309509/1000000)⟩, ⟨35, true, (398761/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 60, [32, 109, 24], ⟨58, true, (193471/250000)⟩⟩, ⟨.polynomial 61, [112, 15, 69], ⟨59, true, (126127/250000)⟩⟩, ⟨.polynomial 62, [32, 111, 29], ⟨18, true, (296371/500000)⟩⟩, ⟨.polynomial 64, [112, 31, 72], ⟨89, true, (358251/500000)⟩⟩, ⟨.polynomial 65, [69, 111, 27], ⟨234, true, (610461/1000000)⟩⟩, ⟨.polynomial 110, [72, 18, 39], ⟨249, true, (738927/1000000)⟩⟩, ⟨.polynomial 154, [23, 32, 16], ⟨125, true, (813/1250)⟩⟩, ⟨.polynomial 131, [73, 18, 105], ⟨134, true, (37709/50000)⟩⟩]
def state105 : List Endpoint := [⟨134, true, (37709/50000)⟩, ⟨125, true, (813/1250)⟩, ⟨249, true, (738927/1000000)⟩, ⟨234, true, (610461/1000000)⟩, ⟨89, true, (358251/500000)⟩, ⟨18, true, (296371/500000)⟩, ⟨59, true, (126127/250000)⟩, ⟨58, true, (193471/250000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨134, true, (37709/50000)⟩, ⟨125, true, (813/1250)⟩, ⟨249, true, (738927/1000000)⟩, ⟨234, true, (610461/1000000)⟩, ⟨89, true, (358251/500000)⟩, ⟨18, true, (296371/500000)⟩, ⟨59, true, (126127/250000)⟩, ⟨58, true, (193471/250000)⟩, ⟨15, true, (3803/8000)⟩, ⟨49, true, (119391/200000)⟩, ⟨48, true, (683519/1000000)⟩, ⟨14, true, (549789/1000000)⟩, ⟨39, true, (32693/50000)⟩, ⟨37, true, (69027/125000)⟩, ⟨16, false, (309509/1000000)⟩, ⟨35, true, (398761/500000)⟩, ⟨34, true, (732493/1000000)⟩, ⟨23, true, (143641/1000000)⟩, ⟨157, true, (12713/100000)⟩, ⟨379, true, (144963/1000000)⟩, ⟨279, true, (287403/1000000)⟩, ⟨79, true, (258219/1000000)⟩, ⟨47, true, (25193/125000)⟩, ⟨578, true, (322603/1000000)⟩, ⟨357, true, (42107/125000)⟩, ⟨369, true, (1393/8000)⟩, ⟨367, true, (177077/1000000)⟩, ⟨356, true, (343811/1000000)⟩, ⟨346, true, (335613/1000000)⟩, ⟨268, true, (171971/1000000)⟩, ⟨168, true, (216487/1000000)⟩, ⟨16, true, (56651/200000)⟩, ⟨36, true, (144809/1000000)⟩, ⟨178, true, (61059/250000)⟩, ⟨479, true, (17149/125000)⟩, ⟨478, true, (328589/1000000)⟩, ⟨189, true, (235493/1000000)⟩, ⟨139, true, (22941/100000)⟩, ⟨138, true, (101937/500000)⟩, ⟨129, true, (13959/100000)⟩, ⟨245, true, (20273/100000)⟩, ⟨45, true, (38997/200000)⟩, ⟨46, true, (252071/1000000)⟩, ⟨389, true, (98641/500000)⟩, ⟨358, true, (111839/1000000)⟩, ⟨17, true, (51049/200000)⟩, ⟨29, true, (66741/500000)⟩, ⟨146, true, (66249/125000)⟩, ⟨78, true, (553431/1000000)⟩, ⟨27, true, (85697/500000)⟩, ⟨378, true, (33347/250000)⟩, ⟨67, true, (23033/100000)⟩, ⟨347, true, (185207/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (16252939258672721/63001000000000000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 35, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 58, 62, 69, 70, 71, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 111, [52, 19, 34], ⟨349, true, (652569/1000000)⟩⟩, ⟨.polynomial 69, [75, 57, 34], ⟨478, false, (415753/1000000)⟩⟩, ⟨.polynomial 69, [76, 37, 35], ⟨148, true, (26633/40000)⟩⟩, ⟨.polynomial 71, [38, 37, 74], ⟨489, true, (558781/1000000)⟩⟩, ⟨.polynomial 95, [22, 27, 37], ⟨158, true, (693969/1000000)⟩⟩, ⟨.polynomial 74, [8], ⟨123, true, (610461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 2,1, false⟩, [76, 86, 37, 38, 95, 66], ⟨126, false, (357423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [77, 87, 38, 39, 48, 89, 85], ⟨456, true, (135651/1000000)⟩⟩]
def state106 : List Endpoint := [⟨456, true, (135651/1000000)⟩, ⟨126, false, (357423/1000000)⟩, ⟨123, true, (610461/1000000)⟩, ⟨158, true, (693969/1000000)⟩, ⟨489, true, (558781/1000000)⟩, ⟨148, true, (26633/40000)⟩, ⟨478, false, (415753/1000000)⟩, ⟨349, true, (652569/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 88, 39, 40, 18, 89, 5], ⟨468, true, (172449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [79, 89, 40, 41, 75, 67], ⟨156, false, (588659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 90, 41, 42, 17, 54, 5], ⟨568, true, (378353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 91, 42, 43, 59, 61, 44], ⟨678, true, (234089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 92, 43, 44, 16, 55, 48], ⟨689, true, (295617/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [82, 87, 58, 35, 81, 76], ⟨78, false, (599353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [83, 88, 59, 36, 20, 89, 87], ⟨579, true, (154287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [81, 33, 60, 102, 57, 7, 62], ⟨467, true, (229699/1000000)⟩⟩]
def state107 : List Endpoint := [⟨467, true, (229699/1000000)⟩, ⟨579, true, (154287/1000000)⟩, ⟨78, false, (599353/1000000)⟩, ⟨689, true, (295617/1000000)⟩, ⟨678, true, (234089/1000000)⟩, ⟨568, true, (378353/1000000)⟩, ⟨156, false, (588659/1000000)⟩, ⟨468, true, (172449/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 0,9, false⟩, [80, 1, 37, 103, 80], ⟨79, false, (78977/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [81, 2, 38, 104, 108, 57, 19], ⟨247, true, (159243/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [82, 3, 39, 105, 34, 100, 17], ⟨347, true, (377701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [83, 4, 40, 106, 29, 95, 15], ⟨478, true, (165843/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,4, false⟩, [83, 50, 105, 51, 31, 88], ⟨46, false, (74477/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [84, 51, 106, 52, 38, 15, 105], ⟨236, true, (23453/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [85, 52, 107, 53, 91, 78], ⟨146, false, (596277/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [9, 11, 108, 74, 109, 95, 59], ⟨169, true, (147759/1000000)⟩⟩]
def state108 : List Endpoint := [⟨169, true, (147759/1000000)⟩, ⟨146, false, (596277/1000000)⟩, ⟨236, true, (23453/125000)⟩, ⟨46, false, (74477/250000)⟩, ⟨478, true, (165843/500000)⟩, ⟨347, true, (377701/1000000)⟩, ⟨247, true, (159243/500000)⟩, ⟨79, false, (78977/250000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [85, 52, 107, 2, 115, 40], ⟨46, true, (128411/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [86, 53, 108, 3, 115, 40, 66], ⟨56, true, (155961/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [87, 54, 109, 4, 75, 39, 48], ⟨67, true, (233627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [88, 55, 110, 5, 73, 39, 36], ⟨69, true, (169283/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [89, 56, 111, 6, 89], ⟨346, false, (189683/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [86, 14, 48, 53, 23, 30, 68], ⟨127, true, (33441/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [86, 63, 10, 104, 121, 119, 118], ⟨27, true, (43099/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,4, true⟩, [87, 64, 11, 105, 100, 41], ⟨47, false, (65089/250000)⟩⟩]
def state109 : List Endpoint := [⟨47, false, (65089/250000)⟩, ⟨27, true, (43099/250000)⟩, ⟨127, true, (33441/100000)⟩, ⟨346, false, (189683/500000)⟩, ⟨69, true, (169283/500000)⟩, ⟨67, true, (233627/1000000)⟩, ⟨56, true, (155961/500000)⟩, ⟨46, true, (128411/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨47, false, (65089/250000)⟩, ⟨27, true, (43099/250000)⟩, ⟨127, true, (33441/100000)⟩, ⟨346, false, (189683/500000)⟩, ⟨69, true, (169283/500000)⟩, ⟨67, true, (233627/1000000)⟩, ⟨56, true, (155961/500000)⟩, ⟨46, true, (128411/500000)⟩, ⟨169, true, (147759/1000000)⟩, ⟨146, false, (596277/1000000)⟩, ⟨236, true, (23453/125000)⟩, ⟨46, false, (74477/250000)⟩, ⟨478, true, (165843/500000)⟩, ⟨347, true, (377701/1000000)⟩, ⟨247, true, (159243/500000)⟩, ⟨79, false, (78977/250000)⟩, ⟨467, true, (229699/1000000)⟩, ⟨579, true, (154287/1000000)⟩, ⟨689, true, (295617/1000000)⟩, ⟨678, true, (234089/1000000)⟩, ⟨568, true, (378353/1000000)⟩, ⟨156, false, (588659/1000000)⟩, ⟨468, true, (172449/500000)⟩, ⟨126, false, (357423/1000000)⟩, ⟨123, true, (610461/1000000)⟩, ⟨158, true, (693969/1000000)⟩, ⟨478, false, (415753/1000000)⟩, ⟨134, true, (37709/50000)⟩, ⟨18, true, (296371/500000)⟩, ⟨15, true, (3803/8000)⟩, ⟨16, false, (309509/1000000)⟩, ⟨23, true, (143641/1000000)⟩, ⟨157, true, (12713/100000)⟩, ⟨379, true, (144963/1000000)⟩, ⟨279, true, (287403/1000000)⟩, ⟨79, true, (258219/1000000)⟩, ⟨47, true, (25193/125000)⟩, ⟨578, true, (322603/1000000)⟩, ⟨357, true, (42107/125000)⟩, ⟨369, true, (1393/8000)⟩, ⟨367, true, (177077/1000000)⟩, ⟨356, true, (343811/1000000)⟩, ⟨346, true, (335613/1000000)⟩, ⟨268, true, (171971/1000000)⟩, ⟨168, true, (216487/1000000)⟩, ⟨16, true, (56651/200000)⟩, ⟨36, true, (144809/1000000)⟩, ⟨178, true, (61059/250000)⟩, ⟨479, true, (17149/125000)⟩, ⟨139, true, (22941/100000)⟩, ⟨138, true, (101937/500000)⟩, ⟨45, true, (38997/200000)⟩, ⟨146, true, (66249/125000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (98397514664489089/126002000000000000)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 30, 32, 37, 40, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 73, 79, 85, 86, 87, 88, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [55, 68, 48, 12, 27, 50, 49], ⟨137, true, (292219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 69, 49, 13, 53, 45, 9], ⟨167, true, (214373/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [55, 70, 19, 39, 31, 30, 84], ⟨17, true, (8059/31250)⟩⟩, ⟨.polynomial 137, [49, 10, 45], ⟨34, true, (184311/250000)⟩⟩, ⟨.polynomial 123, [50, 10, 45], ⟨35, true, (400271/500000)⟩⟩, ⟨.polynomial 0, [51, 10, 45], ⟨37, true, (555513/1000000)⟩⟩, ⟨.polynomial 96, [42, 3, 77], ⟨14, true, (34527/62500)⟩⟩, ⟨.polynomial 75, [14, 88, 29], ⟨48, true, (2171/3125)⟩⟩]
def state110 : List Endpoint := [⟨48, true, (2171/3125)⟩, ⟨14, true, (34527/62500)⟩, ⟨37, true, (555513/1000000)⟩, ⟨35, true, (400271/500000)⟩, ⟨34, true, (184311/250000)⟩, ⟨17, true, (8059/31250)⟩, ⟨167, true, (214373/1000000)⟩, ⟨137, true, (292219/1000000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 76, [91, 5, 40], ⟨15, true, (239009/500000)⟩⟩, ⟨.polynomial 2, [15, 90, 29], ⟨58, true, (31331/40000)⟩⟩, ⟨.polynomial 77, [93, 45, 27], ⟨59, true, (252753/500000)⟩⟩, ⟨.polynomial 4, [16, 92, 30], ⟨78, true, (140179/250000)⟩⟩, ⟨.polynomial 5, [93, 16, 30], ⟨89, true, (727183/1000000)⟩⟩, ⟨.polynomial 78, [23, 92, 55], ⟨234, true, (616237/1000000)⟩⟩, ⟨.polynomial 112, [28, 16, 85], ⟨124, true, (93237/125000)⟩⟩, ⟨.polynomial 97, [94, 58, 37], ⟨248, true, (609869/1000000)⟩⟩]
def state111 : List Endpoint := [⟨248, true, (609869/1000000)⟩, ⟨124, true, (93237/125000)⟩, ⟨234, true, (616237/1000000)⟩, ⟨89, true, (727183/1000000)⟩, ⟨78, true, (140179/250000)⟩, ⟨59, true, (252753/500000)⟩, ⟨58, true, (31331/40000)⟩, ⟨15, true, (239009/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 98, [30, 50, 64], ⟨249, true, (743081/1000000)⟩⟩, ⟨.polynomial 113, [30, 16, 88], ⟨134, true, (19073/25000)⟩⟩, ⟨.polynomial 114, [31, 51, 66], ⟨349, true, (41241/62500)⟩⟩, ⟨.polynomial 134, [57, 18, 51], ⟨135, true, (151241/200000)⟩⟩, ⟨.polynomial 80, [91, 36, 18], ⟨146, true, (33567/62500)⟩⟩, ⟨.polynomial 7, [92, 33, 68], ⟨148, true, (334461/500000)⟩⟩, ⟨.polynomial 155, [73, 10, 14, 105, 84], ⟨47, true, (20211/100000)⟩⟩, ⟨.polynomial 155, [23, 85, 15, 106, 11], ⟨45, false, (284383/1000000)⟩⟩]
def state112 : List Endpoint := [⟨45, false, (284383/1000000)⟩, ⟨47, true, (20211/100000)⟩, ⟨148, true, (334461/500000)⟩, ⟨146, true, (33567/62500)⟩, ⟨135, true, (151241/200000)⟩, ⟨349, true, (41241/62500)⟩, ⟨134, true, (19073/25000)⟩, ⟨249, true, (743081/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 146, [52, 59, 106, 12, 83], ⟨17, true, (262771/1000000)⟩⟩, ⟨.polynomial 11, [7, 101, 103, 102, 28], ⟨138, true, (8393/40000)⟩⟩, ⟨.polynomial 12, [104, 65, 7, 102, 29], ⟨389, true, (102223/500000)⟩⟩, ⟨.polynomial 138, [113, 69, 23, 106, 85], ⟨46, true, (64373/250000)⟩⟩, ⟨.polynomial 139, [5, 101, 20, 102, 54], ⟨45, true, (50153/250000)⟩⟩, ⟨.polynomial 147, [43, 102, 13, 103, 55], ⟨245, true, (12979/62500)⟩⟩, ⟨.polynomial 148, [115, 4, 58, 54, 97], ⟨128, true, (696779/1000000)⟩⟩, ⟨.polynomial 156, [106, 39, 10, 101, 52], ⟨149, true, (115851/1000000)⟩⟩]
def state113 : List Endpoint := [⟨149, true, (115851/1000000)⟩, ⟨128, true, (696779/1000000)⟩, ⟨245, true, (12979/62500)⟩, ⟨45, true, (50153/250000)⟩, ⟨46, true, (64373/250000)⟩, ⟨389, true, (102223/500000)⟩, ⟨138, true, (8393/40000)⟩, ⟨17, true, (262771/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨149, true, (115851/1000000)⟩, ⟨128, true, (696779/1000000)⟩, ⟨245, true, (12979/62500)⟩, ⟨45, true, (50153/250000)⟩, ⟨46, true, (64373/250000)⟩, ⟨389, true, (102223/500000)⟩, ⟨138, true, (8393/40000)⟩, ⟨17, true, (262771/1000000)⟩, ⟨45, false, (284383/1000000)⟩, ⟨148, true, (334461/500000)⟩, ⟨146, true, (33567/62500)⟩, ⟨135, true, (151241/200000)⟩, ⟨134, true, (19073/25000)⟩, ⟨249, true, (743081/1000000)⟩, ⟨124, true, (93237/125000)⟩, ⟨234, true, (616237/1000000)⟩, ⟨89, true, (727183/1000000)⟩, ⟨78, true, (140179/250000)⟩, ⟨59, true, (252753/500000)⟩, ⟨58, true, (31331/40000)⟩, ⟨15, true, (239009/500000)⟩, ⟨48, true, (2171/3125)⟩, ⟨14, true, (34527/62500)⟩, ⟨37, true, (555513/1000000)⟩, ⟨35, true, (400271/500000)⟩, ⟨27, true, (43099/250000)⟩, ⟨346, false, (189683/500000)⟩, ⟨67, true, (233627/1000000)⟩, ⟨146, false, (596277/1000000)⟩, ⟨236, true, (23453/125000)⟩, ⟨46, false, (74477/250000)⟩, ⟨247, true, (159243/500000)⟩, ⟨79, false, (78977/250000)⟩, ⟨467, true, (229699/1000000)⟩, ⟨579, true, (154287/1000000)⟩, ⟨689, true, (295617/1000000)⟩, ⟨126, false, (357423/1000000)⟩, ⟨123, true, (610461/1000000)⟩, ⟨158, true, (693969/1000000)⟩, ⟨18, true, (296371/500000)⟩, ⟨16, false, (309509/1000000)⟩, ⟨23, true, (143641/1000000)⟩, ⟨157, true, (12713/100000)⟩, ⟨356, true, (343811/1000000)⟩, ⟨168, true, (216487/1000000)⟩, ⟨16, true, (56651/200000)⟩, ⟨36, true, (144809/1000000)⟩, ⟨178, true, (61059/250000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨15, false, (3448155117/6300100000)⟩, ⟨49, false, (10992581309/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (5860485023303/31375000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 35, 37, 41, 42, 43, 46, 47, 48, 49, 50, 55, 56, 57, 60, 62, 63, 64, 73, 76, 77, 78, 79, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 157, [30, 36, 45, 71, 10], ⟨26, false, (14921/100000)⟩⟩, ⟨.polynomial 118, [77, 71, 22, 73, 51], ⟨38, true, (62107/500000)⟩⟩, ⟨.polynomial 135, [76, 62, 18, 63, 34], ⟨189, true, (241453/1000000)⟩⟩, ⟨.polynomial 23, [66, 22, 50, 6, 12, 78, 58], ⟨478, true, (168139/500000)⟩⟩, ⟨.polynomial 24, [67, 22, 65, 7, 4, 79, 59], ⟨479, true, (34917/250000)⟩⟩, ⟨.polynomial 25, [65, 25, 2, 80, 66, 24, 58], ⟨178, true, (248147/1000000)⟩⟩, ⟨.polynomial 158, [77, 23, 39, 82, 37, 79, 63], ⟨267, true, (2587/15625)⟩⟩, ⟨.polynomial 87, [33, 59, 19, 80, 76, 28, 17], ⟨38, false, (188673/1000000)⟩⟩]
def state114 : List Endpoint := [⟨38, false, (188673/1000000)⟩, ⟨267, true, (2587/15625)⟩, ⟨178, true, (248147/1000000)⟩, ⟨479, true, (34917/250000)⟩, ⟨478, true, (168139/500000)⟩, ⟨189, true, (241453/1000000)⟩, ⟨38, true, (62107/500000)⟩, ⟨26, false, (14921/100000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 149, [32, 79, 51, 86, 54, 10, 59], ⟨56, true, (315727/1000000)⟩⟩, ⟨.polynomial 33, [77, 87, 82, 24, 7, 80, 59], ⟨36, true, (73451/500000)⟩⟩, ⟨.polynomial 35, [54, 88, 83, 24, 49, 81, 60], ⟨16, true, (8991/31250)⟩⟩, ⟨.polynomial 35, [55, 89, 84, 25, 50, 82, 51], ⟨248, true, (613511/1000000)⟩⟩, ⟨.polynomial 89, [85, 25, 47, 90, 28, 83, 62], ⟨69, true, (342477/1000000)⟩⟩, ⟨.polynomial 36, [82, 1, 81, 27, 19, 84, 64], ⟨168, true, (110561/500000)⟩⟩, ⟨.polynomial 42, [5, 20, 87, 25, 33, 83, 73], ⟨568, true, (95657/250000)⟩⟩, ⟨.polynomial 105, [37, 83, 24, 5, 36, 84, 67], ⟨346, true, (343109/1000000)⟩⟩]
def state115 : List Endpoint := [⟨346, true, (343109/1000000)⟩, ⟨568, true, (95657/250000)⟩, ⟨168, true, (110561/500000)⟩, ⟨69, true, (342477/1000000)⟩, ⟨248, true, (613511/1000000)⟩, ⟨16, true, (8991/31250)⟩, ⟨36, true, (73451/500000)⟩, ⟨56, true, (315727/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 106, [36, 84, 54, 6, 35, 85, 68], ⟨356, true, (351107/1000000)⟩⟩, ⟨.polynomial 130, [24, 85, 11, 7, 34, 86, 69], ⟨367, true, (90511/500000)⟩⟩, ⟨.polynomial 132, [15, 8, 34, 87, 92, 86, 70], ⟨369, true, (35791/200000)⟩⟩, ⟨.polynomial 46, [43, 82, 94, 31, 42, 86, 77], ⟨357, true, (13709/40000)⟩⟩, ⟨.polynomial 150, [89, 41, 9, 90, 10, 29, 79], ⟨468, true, (13859/40000)⟩⟩, ⟨.polynomial 151, [62, 63, 58, 96, 98, 1, 80], ⟨257, true, (195329/1000000)⟩⟩, ⟨.polynomial 107, [25, 83, 86, 29, 40, 85, 78], ⟨157, true, (25821/200000)⟩⟩, ⟨.polynomial 108, [26, 17, 89, 62, 98, 32, 71], ⟨47, true, (103081/500000)⟩⟩]
def state116 : List Endpoint := [⟨47, true, (103081/500000)⟩, ⟨157, true, (25821/200000)⟩, ⟨257, true, (195329/1000000)⟩, ⟨468, true, (13859/40000)⟩, ⟨357, true, (13709/40000)⟩, ⟨369, true, (35791/200000)⟩, ⟨367, true, (90511/500000)⟩, ⟨356, true, (351107/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨47, true, (103081/500000)⟩, ⟨157, true, (25821/200000)⟩, ⟨257, true, (195329/1000000)⟩, ⟨468, true, (13859/40000)⟩, ⟨357, true, (13709/40000)⟩, ⟨369, true, (35791/200000)⟩, ⟨367, true, (90511/500000)⟩, ⟨356, true, (351107/1000000)⟩, ⟨346, true, (343109/1000000)⟩, ⟨568, true, (95657/250000)⟩, ⟨168, true, (110561/500000)⟩, ⟨69, true, (342477/1000000)⟩, ⟨248, true, (613511/1000000)⟩, ⟨16, true, (8991/31250)⟩, ⟨36, true, (73451/500000)⟩, ⟨56, true, (315727/1000000)⟩, ⟨38, false, (188673/1000000)⟩, ⟨267, true, (2587/15625)⟩, ⟨178, true, (248147/1000000)⟩, ⟨479, true, (34917/250000)⟩, ⟨478, true, (168139/500000)⟩, ⟨189, true, (241453/1000000)⟩, ⟨26, false, (14921/100000)⟩, ⟨149, true, (115851/1000000)⟩, ⟨128, true, (696779/1000000)⟩, ⟨245, true, (12979/62500)⟩, ⟨46, true, (64373/250000)⟩, ⟨389, true, (102223/500000)⟩, ⟨17, true, (262771/1000000)⟩, ⟨45, false, (284383/1000000)⟩, ⟨124, true, (93237/125000)⟩, ⟨89, true, (727183/1000000)⟩, ⟨48, true, (2171/3125)⟩, ⟨14, true, (34527/62500)⟩, ⟨27, true, (43099/250000)⟩, ⟨67, true, (233627/1000000)⟩, ⟨146, false, (596277/1000000)⟩, ⟨236, true, (23453/125000)⟩, ⟨46, false, (74477/250000)⟩, ⟨247, true, (159243/500000)⟩, ⟨579, true, (154287/1000000)⟩, ⟨126, false, (357423/1000000)⟩, ⟨123, true, (610461/1000000)⟩, ⟨18, true, (296371/500000)⟩, ⟨23, true, (143641/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨14, false, (313468647/502000000)⟩, ⟨13, false, (3448155117/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 38, 40, 45, 46, 49, 51, 52, 53, 54, 55, 58, 60, 61, 63, 65, 73, 75, 76, 77, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 159, [44, 10, 42, 64, 67, 59, 51], ⟨268, true, (44391/250000)⟩⟩, ⟨.polynomial 133, [34, 53, 44, 20, 33, 54, 46], ⟨79, true, (263977/1000000)⟩⟩, ⟨.polynomial 50, [32, 54, 26, 21, 14, 55, 47], ⟨279, true, (297139/1000000)⟩⟩, ⟨.polynomial 160, [63, 34, 16, 30, 17, 24, 54], ⟨689, true, (147921/500000)⟩⟩, ⟨.polynomial 136, [71, 55, 46], ⟨23, true, (156143/1000000)⟩⟩, ⟨.polynomial 161, [27, 43, 67], ⟨24, false, (177059/500000)⟩⟩, ⟨.polynomial 109, [20, 32, 14], ⟨34, true, (747503/1000000)⟩⟩, ⟨.polynomial 121, [21, 22, 14], ⟨35, true, (101717/125000)⟩⟩]
def state117 : List Endpoint := [⟨35, true, (101717/125000)⟩, ⟨34, true, (747503/1000000)⟩, ⟨24, false, (177059/500000)⟩, ⟨23, true, (156143/1000000)⟩, ⟨689, true, (147921/500000)⟩, ⟨279, true, (297139/1000000)⟩, ⟨79, true, (263977/1000000)⟩, ⟨268, true, (44391/250000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 55, [22, 21, 68], ⟨13, true, (263807/500000)⟩⟩, ⟨.polynomial 55, [60, 23, 69], ⟨16, false, (38427/125000)⟩⟩, ⟨.polynomial 143, [24, 45, 16], ⟨37, true, (561551/1000000)⟩⟩, ⟨.polynomial 94, [25, 22, 16], ⟨39, true, (334167/500000)⟩⟩, ⟨.polynomial 153, [12, 40, 67], ⟨14, true, (561933/1000000)⟩⟩, ⟨.polynomial 57, [39, 77, 16], ⟨48, true, (696967/1000000)⟩⟩, ⟨.polynomial 58, [14, 12, 33], ⟨49, true, (609807/1000000)⟩⟩, ⟨.polynomial 59, [81, 43, 16], ⟨15, true, (121219/250000)⟩⟩]
def state118 : List Endpoint := [⟨15, true, (121219/250000)⟩, ⟨49, true, (609807/1000000)⟩, ⟨48, true, (696967/1000000)⟩, ⟨14, true, (561933/1000000)⟩, ⟨39, true, (334167/500000)⟩, ⟨37, true, (561551/1000000)⟩, ⟨16, false, (38427/125000)⟩, ⟨13, true, (263807/500000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 60, [31, 80, 25], ⟨58, true, (158271/200000)⟩⟩, ⟨.polynomial 61, [83, 15, 57], ⟨59, true, (15977/31250)⟩⟩, ⟨.polynomial 62, [31, 82, 28], ⟨18, true, (300917/500000)⟩⟩, ⟨.polynomial 64, [83, 30, 15], ⟨89, true, (731319/1000000)⟩⟩, ⟨.polynomial 65, [57, 82, 28], ⟨234, true, (623733/1000000)⟩⟩, ⟨.polynomial 65, [67, 83, 29], ⟨236, false, (223881/1000000)⟩⟩, ⟨.polynomial 162, [59, 39, 28], ⟨237, true, (267107/500000)⟩⟩, ⟨.polynomial 163, [85, 64, 59], ⟨124, false, (8607/10000)⟩⟩]
def state119 : List Endpoint := [⟨124, false, (8607/10000)⟩, ⟨237, true, (267107/500000)⟩, ⟨236, false, (223881/1000000)⟩, ⟨234, true, (623733/1000000)⟩, ⟨89, true, (731319/1000000)⟩, ⟨18, true, (300917/500000)⟩, ⟨59, true, (15977/31250)⟩, ⟨58, true, (158271/200000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 122, [86, 23, 27], ⟨248, true, (617039/1000000)⟩⟩, ⟨.polynomial 110, [64, 22, 44], ⟨249, true, (755293/1000000)⟩⟩, ⟨.polynomial 69, [81, 71, 44], ⟨478, false, (205921/500000)⟩⟩, ⟨.polynomial 69, [82, 47, 45], ⟨148, true, (27097/40000)⟩⟩, ⟨.polynomial 71, [48, 47, 80], ⟨489, true, (284473/500000)⟩⟩, ⟨.polynomial 74, [8], ⟨123, true, (623733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 90, 43, 44, 16, 91, 2], ⟨468, true, (352487/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [81, 86, 59, 31, 13, 87, 85], ⟨579, true, (155293/1000000)⟩⟩]
def state120 : List Endpoint := [⟨579, true, (155293/1000000)⟩, ⟨468, true, (352487/1000000)⟩, ⟨123, true, (623733/1000000)⟩, ⟨489, true, (284473/500000)⟩, ⟨148, true, (27097/40000)⟩, ⟨478, false, (205921/500000)⟩, ⟨249, true, (755293/1000000)⟩, ⟨248, true, (617039/1000000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨579, true, (155293/1000000)⟩, ⟨468, true, (352487/1000000)⟩, ⟨123, true, (623733/1000000)⟩, ⟨489, true, (284473/500000)⟩, ⟨478, false, (205921/500000)⟩, ⟨249, true, (755293/1000000)⟩, ⟨248, true, (617039/1000000)⟩, ⟨124, false, (8607/10000)⟩, ⟨237, true, (267107/500000)⟩, ⟨236, false, (223881/1000000)⟩, ⟨234, true, (623733/1000000)⟩, ⟨89, true, (731319/1000000)⟩, ⟨18, true, (300917/500000)⟩, ⟨59, true, (15977/31250)⟩, ⟨58, true, (158271/200000)⟩, ⟨15, true, (121219/250000)⟩, ⟨49, true, (609807/1000000)⟩, ⟨48, true, (696967/1000000)⟩, ⟨14, true, (561933/1000000)⟩, ⟨39, true, (334167/500000)⟩, ⟨37, true, (561551/1000000)⟩, ⟨16, false, (38427/125000)⟩, ⟨13, true, (263807/500000)⟩, ⟨35, true, (101717/125000)⟩, ⟨34, true, (747503/1000000)⟩, ⟨24, false, (177059/500000)⟩, ⟨23, true, (156143/1000000)⟩, ⟨79, true, (263977/1000000)⟩, ⟨47, true, (103081/500000)⟩, ⟨257, true, (195329/1000000)⟩, ⟨357, true, (13709/40000)⟩, ⟨367, true, (90511/500000)⟩, ⟨346, true, (343109/1000000)⟩, ⟨168, true, (110561/500000)⟩, ⟨16, true, (8991/31250)⟩, ⟨38, false, (188673/1000000)⟩, ⟨189, true, (241453/1000000)⟩, ⟨149, true, (115851/1000000)⟩, ⟨245, true, (12979/62500)⟩, ⟨45, false, (284383/1000000)⟩, ⟨27, true, (43099/250000)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (313468647/502000000)⟩, ⟨59, false, (70963574283/126002000000)⟩, ⟨58, false, (108439528057/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4757668691/15750250000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 34, 36, 38, 40, 42, 45, 48, 53, 55, 57, 61, 66, 78, 79, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [43, 0, 27, 57, 59, 38, 5], ⟨247, true, (81031/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [44, 1, 28, 58, 18, 49, 4], ⟨478, true, (21133/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,5, false⟩, [44, 35, 57, 36, 17, 46], ⟨56, false, (355473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 36, 58, 37, 29, 5, 57], ⟨236, true, (194403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [46, 37, 59, 38, 31, 50, 49], ⟨679, true, (30709/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 37, 58, 1, 63, 27, 23], ⟨16, true, (18273/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 38, 59, 2, 46, 26, 34], ⟨67, true, (118589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,7, true⟩, [48, 39, 60, 3, 15, 6], ⟨267, true, (170749/1000000)⟩⟩]
def state121 : List Endpoint := [⟨267, true, (170749/1000000)⟩, ⟨67, true, (118589/500000)⟩, ⟨16, true, (18273/62500)⟩, ⟨679, true, (30709/200000)⟩, ⟨236, true, (194403/1000000)⟩, ⟨56, false, (355473/1000000)⟩, ⟨478, true, (21133/62500)⟩, ⟨247, true, (81031/250000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 40, 61, 4, 37, 38, 57], ⟨567, true, (90693/500000)⟩⟩]
def state122 : List Endpoint := [⟨567, true, (90693/500000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((177059/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10]), ((188673/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-747503/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-101717/125000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-334167/500000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-263807/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-696967/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-158271/200000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-731319/1000000),[])]
def factor10 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-300917/500000),[])]
def factor11 : Polynomial := [((-715617/1000000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor12 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-609807/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-15977/31250),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-623733/1000000),[])]
def factor17 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-623733/1000000),[])]
def factor18 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-617039/1000000),[])]
def factor19 : Polynomial := [(-1,[5]), (1,[1, 5]), (-1,[1, 3]), ((8607/10000),[])]
def factor20 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-241453/1000000),[])]
def factor22 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-115851/1000000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-194403/1000000),[])]
def factor25 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((223881/1000000),[])]
def factor26 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-352487/1000000),[])]
def factor28 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-18273/62500),[])]
def factor29 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((38427/125000),[])]
def factor30 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-267107/500000),[])]
def factor32 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-21133/62500),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((205921/500000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor35 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-13709/40000),[])]
def factor37 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-118589/500000),[])]
def factor38 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-170749/1000000),[])]
def factor39 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-90511/500000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-90693/500000),[])]
def factor41 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-30709/200000),[])]
def factor42 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((355473/1000000),[])]
def factor43 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, false, (177059/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((177059/500000):ℚ):ℝ) at he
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
  · have he := hb (⟨38, false, (188673/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,8)) ≤ (((188673/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (747503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((747503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (101717/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((101717/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (334167/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((334167/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (263807/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((263807/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (696967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((696967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (158271/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((158271/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (731319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((731319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (300917/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((300917/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (284383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((284383/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (609807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((609807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (15977/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((15977/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (623733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((623733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (623733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((623733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (617039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((617039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, false, (8607/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((8607/10000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (241453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((241453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (115851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((115851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (194403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((194403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (223881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((223881/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (352487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((352487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (18273/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((18273/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (38427/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((38427/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (267107/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((267107/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (21133/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((21133/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (205921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((205921/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (13709/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((13709/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (118589/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((118589/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (170749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((170749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (90511/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((90511/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (90693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((90693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (30709/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((30709/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, false, (355473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,5,6)) ≤ (((355473/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126531353/502000000),(256793/1000000)), ((148933/1000000),(75531/500000)), ((216999/250000),(43789/50000)), ((857293/1000000),(220/251)), ((853383/1000000),(220/251)), ((857293/1000000),(861373/1000000)), ((98901/200000),(12397/25000)), ((268471/1000000),(270537/1000000)), ((60789/125000),(490193/1000000)), ((752231/1000000),(755223/1000000)), ((197399/200000),1), ((7989/62500),(37869/250000)), ((80499/500000),(173303/1000000)), ((496197/500000),1)]

def box0 : Box := [((126531353/502000000),(155719/500000)), ((148933/1000000),(126017/500000)), ((403557/500000),(220/251)), ((202237/250000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(215101/1000000)), ((31/251),(64385513/251000000)), ((101431/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(155719/500000)⟩, ⟨0,1,false,(126017/500000)⟩, ⟨1,1,true,(148933/1000000)⟩, ⟨2,11,false,(215101/1000000)⟩, ⟨3,2,true,(771719/1000000)⟩, ⟨3,3,true,(202237/250000)⟩, ⟨4,2,true,(15707/20000)⟩, ⟨5,2,true,(403557/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(126017/500000)), ((42247/50000),(220/251)), ((102559/125000),(220/251)), ((328507/500000),(220/251)), ((427007/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((226849/250000),1), ((31/251),(22441/125000)), ((31/251),(64385513/251000000)), ((235199/250000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(235199/250000)⟩, ⟨6,0,false,(54907/200000)⟩, ⟨6,2,true,(42247/50000)⟩, ⟨6,5,true,(427007/500000)⟩, ⟨7,3,true,(102559/125000)⟩, ⟨7,10,true,(181387/200000)⟩, ⟨7,11,false,(22441/125000)⟩, ⟨8,10,true,(226849/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(126017/500000)), ((42247/50000),(220/251)), ((102559/125000),(220/251)), ((807063/1000000),(220/251)), ((427007/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((481899/500000),1), ((31/251),(22441/125000)), ((148933/1000000),(192937/1000000)), ((475199/500000),1)]
def cutGroup2 : List Cut := [⟨9,10,true,(933683/1000000)⟩, ⟨9,13,true,(475199/500000)⟩, ⟨10,10,true,(481899/500000)⟩, ⟨11,4,true,(91593/125000)⟩, ⟨12,12,false,(243023/1000000)⟩, ⟨13,4,true,(807063/1000000)⟩, ⟨13,12,false,(192937/1000000)⟩, ⟨14,12,true,(148933/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(20609/125000)), ((172111/200000),(220/251)), ((857293/1000000),(220/251)), ((807063/1000000),(220/251)), ((857293/1000000),(861373/1000000)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((488517/500000),1), ((7989/62500),(37869/250000)), ((148933/1000000),(192937/1000000)), ((475199/500000),1)]
def cutGroup3 : List Cut := [⟨15,11,true,(7989/62500)⟩, ⟨16,1,false,(20609/125000)⟩, ⟨16,2,true,(172111/200000)⟩, ⟨16,3,true,(857293/1000000)⟩, ⟨17,5,true,(857293/1000000)⟩, ⟨18,10,true,(488517/500000)⟩, ⟨18,11,false,(37869/250000)⟩, ⟨19,5,false,(861373/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(20609/125000)), ((172111/200000),(43789/50000)), ((857293/1000000),(220/251)), ((807063/1000000),(220/251)), ((857293/1000000),(861373/1000000)), ((89223/200000),(135713/250000)), ((13373/50000),(64363/200000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((197399/200000),1), ((7989/62500),(37869/250000)), ((148933/1000000),(192937/1000000)), ((493823/500000),1)]
def cutGroup4 : List Cut := [⟨20,2,false,(43789/50000)⟩, ⟨20,10,true,(197399/200000)⟩, ⟨21,13,true,(239501/250000)⟩, ⟨22,13,true,(121643/125000)⟩, ⟨23,13,true,(493823/500000)⟩, ⟨24,7,true,(13373/50000)⟩, ⟨25,7,false,(64363/200000)⟩, ⟨26,6,false,(135713/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(20609/125000)), ((172111/200000),(43789/50000)), ((857293/1000000),(220/251)), ((807063/1000000),(220/251)), ((857293/1000000),(861373/1000000)), ((479827/1000000),(12397/25000)), ((13373/50000),(283249/1000000)), ((414249/1000000),(274181/500000)), ((367487/500000),(156699/200000)), ((197399/200000),1), ((7989/62500),(37869/250000)), ((148933/1000000),(192937/1000000)), ((493823/500000),1)]
def cutGroup5 : List Cut := [⟨27,6,false,(529183/1000000)⟩, ⟨28,6,true,(479827/1000000)⟩, ⟨29,6,false,(3297/6250)⟩, ⟨30,6,false,(12397/25000)⟩, ⟨30,7,false,(283249/1000000)⟩, ⟨31,9,true,(367487/500000)⟩, ⟨32,8,false,(274181/500000)⟩, ⟨33,8,true,(414249/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(20609/125000)), ((172111/200000),(43789/50000)), ((857293/1000000),(220/251)), ((812181/1000000),(220/251)), ((857293/1000000),(861373/1000000)), ((121463/250000),(12397/25000)), ((13373/50000),(34677/125000)), ((60789/125000),(64211/125000)), ((367487/500000),(755223/1000000)), ((197399/200000),1), ((7989/62500),(37869/250000)), ((80499/500000),(192937/1000000)), ((496197/500000),1)]
def cutGroup6 : List Cut := [⟨34,8,false,(64211/125000)⟩, ⟨35,8,true,(60789/125000)⟩, ⟨35,9,false,(755223/1000000)⟩, ⟨35,12,true,(80499/500000)⟩, ⟨35,13,true,(496197/500000)⟩, ⟨36,4,true,(812181/1000000)⟩, ⟨37,6,true,(121463/250000)⟩, ⟨37,7,false,(34677/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126531353/502000000),(54907/200000)), ((148933/1000000),(75531/500000)), ((216999/250000),(43789/50000)), ((857293/1000000),(220/251)), ((853383/1000000),(220/251)), ((857293/1000000),(861373/1000000)), ((98901/200000),(12397/25000)), ((13373/50000),(270537/1000000)), ((60789/125000),(490193/1000000)), ((752231/1000000),(755223/1000000)), ((197399/200000),1), ((7989/62500),(37869/250000)), ((80499/500000),(192937/1000000)), ((496197/500000),1)]
def cutGroup7 : List Cut := [⟨37,9,true,(745459/1000000)⟩, ⟨38,1,false,(75531/500000)⟩, ⟨38,6,true,(98901/200000)⟩, ⟨38,7,false,(270537/1000000)⟩, ⟨38,8,false,(490193/1000000)⟩, ⟨38,9,true,(752231/1000000)⟩, ⟨39,2,true,(216999/250000)⟩, ⟨40,4,true,(853383/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨41,12,false,(173303/1000000)⟩, ⟨42,0,false,(256793/1000000)⟩, ⟨42,7,true,(268471/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS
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
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  exact coordinate_false p hbox hs hstate122


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(64385513/251000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨0,(126531353/502000000),false⟩)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmmmpmml.bounds_hold p hc hcut0 hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmmlh
