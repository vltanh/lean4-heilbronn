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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmmpmm

/-! The scalar contradiction of the BC/FS route Rpmppmmmpmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmmh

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

def splitBox : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((64385513/251000000),(194763/500000)), ((101431/125000),1)]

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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-51870517887189/251000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((3382627432179/125500000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((70504356921/7843750000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-68005958049/250000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6310460628837/251000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-615723517823013/6300100000000000))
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

def seeds : List Endpoint := [⟨589, false, (8925577563/15750250000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (43129827389/63001000000)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (89191398936823/251000000000000)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (615723517823013/6300100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (14139572433/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (2376318147/20000000000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (528648571/3150050000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (90090745701/200000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨249, true, (752963321/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (51870517887189/251000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (24662218653/200000000000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨39, true, (12976699469573/31375000000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (753922511/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (8925577563/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((8925577563/15750250000))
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
    cap_seed hs (4,8,9) false (18113425449/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((18113425449/31500500000))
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
    cap_seed hs (3,5,9) true (155614487/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((155614487/251000000))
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
    cap_seed hs (3,4,9) true (43129827389/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((43129827389/63001000000))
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
    cap_seed hs (2,7,9) true (89191398936823/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((89191398936823/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51240679699/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51240679699/63001000000))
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
    cap_seed hs (2,5,9) true (155614487/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((155614487/251000000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (1711759357/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((1711759357/3150050000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (6,8,9) true (615723517823013/6300100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
              [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-615723517823013/6300100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,8) true (14139572433/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
              [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14139572433/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (2376318147/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-2376318147/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,1,9) false (528648571/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-528648571/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (53667593189/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-53667593189/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,8,9) true (90090745701/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-90090745701/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (23544818719091/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-23544818719091/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-3404047353557/7843750000000))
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
    floor_seed hs (2,4,9) true (752963321/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-752963321/1575025000))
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
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (51870517887189/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-51870517887189/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (553438527201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-553438527201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (12976699469573/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-12976699469573/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (7348827791/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-7348827791/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (753922511/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-753922511/7875125000))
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
    floor_seed hs (0,2,4) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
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
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 4 7 8 9
def clause : Clause := [[(-1,[478, 129]), (-1,[789, 124]), (1,[489, 127]), (-1,[479, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 3 5 6 9
def clause : Clause := [[(-1,[356, 789]), (-1,[569, 378]), (-1,[369, 578]), (1,[359, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (1,[157, 489]), (-1,[147, 589]), (-1,[457, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,7,8,9⟩
def clause : Clause := [[(-1,[57, 589]), (-1,[58, 579]), (1,[59, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨8,3,4,6,9⟩
def clause : Clause := [[(-1,[348, 689]), (-1,[368, 489]), (1,[389, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 3 4 5 9
def clause : Clause := [[(-1,[345, 179]), (-1,[459, 137]), (-1,[359, 147]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 8 9 0 4 5 7
def clause : Clause := [[(-1,[45, 789]), (-1,[457, 89]), (-1,[57, 489]), (1,[47, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(-1,[35]), (-1,[59]), (1,[39]), (1,[359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,0,2,7,9⟩
def clause : Clause := [[(-1,[25, 579]), (-1,[57, 259]), (1,[59, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨8,3,4,1,6⟩
def clause : Clause := [[(-1,[348, 168]), (1,[138, 468]), (-1,[368, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,3,5,7,8⟩
def clause : Clause := [[(-1,[359, 789]), (1,[379, 589]), (-1,[389, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    signed_clause hs C88.terms (by simpa [C88.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    signed_clause hs C108.terms (by simpa [C108.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    signed_clause hs C118.terms (by
      have h := p.upper_area.1
      norm_num [C118.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 80, 56], ⟨13, true, (309311/1000000)⟩⟩, ⟨.polynomial 1, [81, 79, 36], ⟨18, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [80, 79, 34], ⟨89, true, (397387/1000000)⟩⟩, ⟨.polynomial 3, [77, 71, 59], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [63, 55, 45], ⟨349, true, (454337/1000000)⟩⟩, ⟨.polynomial 4, [14, 56, 46], ⟨347, false, (49859/100000)⟩⟩, ⟨.polynomial 5, [12, 57, 42], ⟨357, false, (433979/1000000)⟩⟩, ⟨.polynomial 6, [49, 48, 38], ⟨489, true, (60963/200000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (60963/200000)⟩, ⟨357, false, (433979/1000000)⟩, ⟨347, false, (49859/100000)⟩, ⟨349, true, (454337/1000000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨89, true, (397387/1000000)⟩, ⟨18, true, (309311/1000000)⟩, ⟨13, true, (309311/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [45, 44, 39], ⟨589, true, (74779/250000)⟩⟩, ⟨.polynomial 8, [98, 87, 95, 92, 33], ⟨36, true, (50653/500000)⟩⟩, ⟨.polynomial 9, [99, 68, 96, 72, 40], ⟨358, true, (48377/500000)⟩⟩, ⟨.polynomial 10, [72, 65, 69, 67, 21], ⟨138, true, (167159/1000000)⟩⟩, ⟨.polynomial 11, [73, 63, 71, 67, 21], ⟨137, true, (31007/200000)⟩⟩, ⟨.polynomial 12, [71, 66, 8, 67, 23], ⟨389, true, (121987/1000000)⟩⟩, ⟨.polynomial 13, [75, 6, 72, 58, 23], ⟨148, true, (30517/100000)⟩⟩, ⟨.polynomial 14, [11, 54, 81, 72, 31], ⟨139, true, (99487/500000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (99487/500000)⟩, ⟨148, true, (30517/100000)⟩, ⟨389, true, (121987/1000000)⟩, ⟨137, true, (31007/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨589, true, (74779/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [87, 55, 82, 66, 32], ⟨149, true, (105187/1000000)⟩⟩, ⟨.polynomial 16, [83, 48, 80, 51, 29], ⟨189, true, (10437/62500)⟩⟩, ⟨.polynomial 17, [13, 49, 4, 59, 21], ⟨379, true, (9321/100000)⟩⟩, ⟨.polynomial 18, [80, 101, 64, 108, 6, 103, 13], ⟨15, true, (31137/100000)⟩⟩, ⟨.polynomial 19, [76, 101, 74, 0, 8, 103, 49], ⟨168, true, (132771/1000000)⟩⟩, ⟨.polynomial 20, [55, 110, 2, 1, 5, 103, 44], ⟨137, true, (207999/1000000)⟩⟩, ⟨.polynomial 21, [55, 106, 63, 105, 65, 104, 45], ⟨467, true, (11617/100000)⟩⟩, ⟨.polynomial 22, [54, 107, 15, 105, 64, 104, 46], ⟨478, true, (89251/500000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (89251/500000)⟩, ⟨467, true, (11617/100000)⟩, ⟨137, true, (207999/1000000)⟩, ⟨168, true, (132771/1000000)⟩, ⟨15, true, (31137/100000)⟩, ⟨379, true, (9321/100000)⟩, ⟨189, true, (10437/62500)⟩, ⟨149, true, (105187/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 4, 6, 106, 58, 105, 47], ⟨178, true, (22073/125000)⟩⟩, ⟨.polynomial 24, [96, 103, 71, 117, 95, 23, 39], ⟨48, true, (60349/200000)⟩⟩, ⟨.polynomial 25, [83, 104, 66, 112, 82, 107, 47], ⟨356, true, (1633/8000)⟩⟩, ⟨.polynomial 25, [84, 105, 67, 113, 83, 108, 34], ⟨18, true, (71427/200000)⟩⟩, ⟨.polynomial 26, [7, 125, 106, 99, 0, 98, 45], ⟨16, true, (90503/500000)⟩⟩, ⟨.polynomial 26, [8, 126, 107, 100, 1, 99, 51], ⟨248, true, (286433/1000000)⟩⟩, ⟨.polynomial 27, [86, 0, 84, 101, 18, 100, 50], ⟨168, true, (9781/62500)⟩⟩, ⟨.polynomial 28, [7, 97, 62, 102, 72, 98, 34], ⟨127, true, (234689/1000000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (234689/1000000)⟩, ⟨168, true, (9781/62500)⟩, ⟨248, true, (286433/1000000)⟩, ⟨16, true, (90503/500000)⟩, ⟨18, true, (71427/200000)⟩, ⟨356, true, (1633/8000)⟩, ⟨48, true, (60349/200000)⟩, ⟨178, true, (22073/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [129, 88, 102, 31, 126, 93, 51], ⟨46, true, (81427/500000)⟩⟩, ⟨.polynomial 30, [0, 21, 111, 94, 7, 89, 61], ⟨468, true, (88173/500000)⟩⟩, ⟨.polynomial 31, [117, 22, 112, 91, 115, 90, 62], ⟨568, true, (5659/25000)⟩⟩, ⟨.polynomial 31, [118, 23, 113, 92, 116, 91, 36], ⟨13, true, (157593/500000)⟩⟩, ⟨.polynomial 32, [19, 110, 102, 96, 105, 92, 54], ⟨369, true, (100449/1000000)⟩⟩, ⟨.polynomial 33, [121, 18, 86, 122, 119, 32, 43], ⟨47, true, (157971/1000000)⟩⟩, ⟨.polynomial 34, [127, 83, 120, 99, 125, 88, 65], ⟨357, true, (26737/125000)⟩⟩, ⟨.polynomial 34, [128, 84, 121, 100, 126, 89, 32], ⟨14, true, (185563/500000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (185563/500000)⟩, ⟨357, true, (26737/125000)⟩, ⟨47, true, (157971/1000000)⟩, ⟨369, true, (100449/1000000)⟩, ⟨13, true, (157593/500000)⟩, ⟨568, true, (5659/25000)⟩, ⟨468, true, (88173/500000)⟩, ⟨46, true, (81427/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨14, true, (185563/500000)⟩, ⟨357, true, (26737/125000)⟩, ⟨47, true, (157971/1000000)⟩, ⟨369, true, (100449/1000000)⟩, ⟨13, true, (157593/500000)⟩, ⟨568, true, (5659/25000)⟩, ⟨468, true, (88173/500000)⟩, ⟨46, true, (81427/500000)⟩, ⟨127, true, (234689/1000000)⟩, ⟨168, true, (9781/62500)⟩, ⟨16, true, (90503/500000)⟩, ⟨356, true, (1633/8000)⟩, ⟨178, true, (22073/125000)⟩, ⟨478, true, (89251/500000)⟩, ⟨467, true, (11617/100000)⟩, ⟨137, true, (207999/1000000)⟩, ⟨15, true, (31137/100000)⟩, ⟨189, true, (10437/62500)⟩, ⟨149, true, (105187/1000000)⟩, ⟨139, true, (99487/500000)⟩, ⟨148, true, (30517/100000)⟩, ⟨389, true, (121987/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨589, true, (74779/250000)⟩, ⟨357, false, (433979/1000000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨89, true, (397387/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (43129827389/63001000000)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (90090745701/200000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (233371/500000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨39, true, (12976699469573/31375000000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (753922511/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 36, 37, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 78, 79, 80, 81, 85, 87, 88, 89, 90, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 35, [91, 20, 87, 67, 90, 63, 51], ⟨578, true, (75903/500000)⟩⟩, ⟨.polynomial 36, [79, 19, 56, 84, 78, 64, 34], ⟨279, true, (35151/200000)⟩⟩, ⟨.polynomial 37, [70, 20, 57, 77, 23, 65, 35], ⟨379, true, (27301/250000)⟩⟩, ⟨.polynomial 38, [108, 8, 89, 91, 106, 72, 56], ⟨268, true, (93637/1000000)⟩⟩, ⟨.polynomial 39, [15, 59, 63, 72, 7, 3, 38], ⟨678, true, (48533/500000)⟩⟩, ⟨.polynomial 40, [101, 62, 21, 2, 9, 63, 40], ⟨79, true, (146967/1000000)⟩⟩, ⟨.polynomial 41, [81, 61, 28, 68, 78, 63, 39], ⟨379, true, (56639/500000)⟩⟩, ⟨.polynomial 42, [7, 62, 70, 35, 9, 24, 38], ⟨17, true, (17017/100000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (17017/100000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (146967/1000000)⟩, ⟨678, true, (48533/500000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨379, true, (27301/250000)⟩, ⟨279, true, (35151/200000)⟩, ⟨578, true, (75903/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 43, [75, 63, 71, 33, 74, 25, 39], ⟨157, true, (298/3125)⟩⟩, ⟨.polynomial 44, [105, 100, 35], ⟨37, true, (36333/100000)⟩⟩, ⟨.polynomial 45, [34, 20, 80], ⟨13, true, (23457/62500)⟩⟩, ⟨.polynomial 46, [13, 3, 74], ⟨14, true, (421141/1000000)⟩⟩, ⟨.polynomial 47, [19, 100, 18], ⟨48, true, (2161/5000)⟩⟩, ⟨.polynomial 48, [15, 7, 75], ⟨49, true, (198969/500000)⟩⟩, ⟨.polynomial 49, [105, 8, 72], ⟨59, true, (332967/1000000)⟩⟩, ⟨.polynomial 50, [97, 11, 21], ⟨248, true, (362983/1000000)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (362983/1000000)⟩, ⟨59, true, (332967/1000000)⟩, ⟨49, true, (198969/500000)⟩, ⟨48, true, (2161/5000)⟩, ⟨14, true, (421141/1000000)⟩, ⟨13, true, (23457/62500)⟩, ⟨37, true, (36333/100000)⟩, ⟨157, true, (298/3125)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 51, [95, 12, 11], ⟨278, true, (283703/1000000)⟩⟩, ⟨.polynomial 52, [90, 10, 79], ⟨349, true, (94923/200000)⟩⟩, ⟨.polynomial 53, [19, 11, 76], ⟨359, true, (210087/500000)⟩⟩, ⟨.polynomial 54, [82, 32, 31], ⟨148, true, (224043/500000)⟩⟩, ⟨.polynomial 55, [34, 82, 76], ⟨469, true, (30217/100000)⟩⟩, ⟨.polynomial 56, [34, 83, 76], ⟨489, true, (182251/500000)⟩⟩, ⟨.polynomial 57, [21, 80, 77], ⟨589, true, (168903/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [75, 93, 33, 47, 116, 99, 90], ⟨456, true, (16517/125000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (16517/125000)⟩, ⟨589, true, (168903/500000)⟩, ⟨489, true, (182251/500000)⟩, ⟨469, true, (30217/100000)⟩, ⟨148, true, (224043/500000)⟩, ⟨359, true, (210087/500000)⟩, ⟨349, true, (94923/200000)⟩, ⟨278, true, (283703/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [75, 87, 16, 26, 119, 96, 46], ⟨378, true, (2209/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [76, 88, 17, 27, 10, 89, 85], ⟨579, true, (122637/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 17, 18, 117, 130, 110, 109], ⟨247, true, (257721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 32, 115, 119, 132, 113, 112], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [75, 2, 22, 119, 125, 104, 10], ⟨347, true, (54379/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [76, 3, 23, 120, 125, 10], ⟨357, true, (230859/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [77, 4, 24, 121, 37, 6, 9], ⟨467, true, (21021/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [78, 5, 25, 122, 18, 96, 9], ⟨478, true, (13501/62500)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (13501/62500)⟩, ⟨467, true, (21021/125000)⟩, ⟨357, true, (230859/1000000)⟩, ⟨347, true, (54379/200000)⟩, ⟨236, true, (26531/200000)⟩, ⟨247, true, (257721/1000000)⟩, ⟨579, true, (122637/1000000)⟩, ⟨378, true, (2209/20000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (13501/62500)⟩, ⟨467, true, (21021/125000)⟩, ⟨357, true, (230859/1000000)⟩, ⟨347, true, (54379/200000)⟩, ⟨236, true, (26531/200000)⟩, ⟨247, true, (257721/1000000)⟩, ⟨579, true, (122637/1000000)⟩, ⟨378, true, (2209/20000)⟩, ⟨589, true, (168903/500000)⟩, ⟨148, true, (224043/500000)⟩, ⟨359, true, (210087/500000)⟩, ⟨278, true, (283703/1000000)⟩, ⟨248, true, (362983/1000000)⟩, ⟨49, true, (198969/500000)⟩, ⟨14, true, (421141/1000000)⟩, ⟨13, true, (23457/62500)⟩, ⟨37, true, (36333/100000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (146967/1000000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨279, true, (35151/200000)⟩, ⟨47, true, (157971/1000000)⟩, ⟨568, true, (5659/25000)⟩, ⟨46, true, (81427/500000)⟩, ⟨127, true, (234689/1000000)⟩, ⟨168, true, (9781/62500)⟩, ⟨356, true, (1633/8000)⟩, ⟨178, true, (22073/125000)⟩, ⟨137, true, (207999/1000000)⟩, ⟨189, true, (10437/62500)⟩, ⟨149, true, (105187/1000000)⟩, ⟨139, true, (99487/500000)⟩, ⟨389, true, (121987/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (43129827389/63001000000)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (90090745701/200000000000)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨39, true, (12976699469573/31375000000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (753922511/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 15, 16, 18, 20, 21, 22, 25, 26, 28, 30, 34, 37, 39, 40, 41, 43, 44, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [55, 6, 18, 89, 88, 8], ⟨578, true, (182713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 77, 83, 5, 101, 94, 91], ⟨56, true, (259199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 78, 84, 6, 101, 17, 16], ⟨16, true, (39747/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 79, 85, 7, 100, 19, 24], ⟨67, true, (145951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [57, 80, 86, 8, 99, 95, 17], ⟨69, true, (53757/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [58, 81, 87, 9, 41, 88], ⟨126, true, (23019/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [59, 82, 88, 10, 86, 37, 36], ⟨169, true, (70169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 80, 1, 11, 19, 82, 16], ⟨468, true, (101207/500000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (101207/500000)⟩, ⟨169, true, (70169/500000)⟩, ⟨126, true, (23019/125000)⟩, ⟨69, true, (53757/250000)⟩, ⟨67, true, (145951/1000000)⟩, ⟨16, true, (39747/200000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨578, true, (182713/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 81, 2, 12, 19, 15, 35], ⟨678, true, (29631/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 82, 3, 13, 29, 26, 72], ⟨679, true, (110319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 83, 4, 14, 89, 42, 39], ⟨689, true, (177317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 78, 35, 16, 96, 86, 44], ⟨378, true, (22961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 79, 40, 15, 86, 83], ⟨157, true, (100021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 80, 41, 16, 23, 81, 77], ⟨579, true, (63857/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [53, 76, 80, 14, 115, 110, 109], ⟨27, true, (1557/12500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [54, 77, 81, 15, 98, 96, 95], ⟨127, true, (303373/1000000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (303373/1000000)⟩, ⟨27, true, (1557/12500)⟩, ⟨579, true, (63857/500000)⟩, ⟨157, true, (100021/1000000)⟩, ⟨378, true, (22961/200000)⟩, ⟨689, true, (177317/1000000)⟩, ⟨679, true, (110319/1000000)⟩, ⟨678, true, (29631/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,4, true⟩, [55, 78, 82, 16, 91, 60], ⟨347, false, (448107/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 44, 16, 4, 43, 90, 89], ⟨367, true, (117207/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [55, 80, 4, 17, 52, 60], ⟨357, false, (356707/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 81, 5, 18, 93, 52, 50], ⟨137, true, (129677/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 82, 6, 19, 85, 45, 13], ⟨167, true, (36387/200000)⟩⟩, ⟨.polynomial 0, [56, 18, 94], ⟨13, true, (393041/1000000)⟩⟩, ⟨.polynomial 58, [57, 18, 4], ⟨37, true, (22779/62500)⟩⟩, ⟨.polynomial 59, [46, 109, 15], ⟨48, true, (114567/250000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (114567/250000)⟩, ⟨37, true, (22779/62500)⟩, ⟨13, true, (393041/1000000)⟩, ⟨167, true, (36387/200000)⟩, ⟨137, true, (129677/500000)⟩, ⟨357, false, (356707/1000000)⟩, ⟨367, true, (117207/1000000)⟩, ⟨347, false, (448107/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨48, true, (114567/250000)⟩, ⟨37, true, (22779/62500)⟩, ⟨13, true, (393041/1000000)⟩, ⟨167, true, (36387/200000)⟩, ⟨137, true, (129677/500000)⟩, ⟨357, false, (356707/1000000)⟩, ⟨347, false, (448107/1000000)⟩, ⟨127, true, (303373/1000000)⟩, ⟨27, true, (1557/12500)⟩, ⟨579, true, (63857/500000)⟩, ⟨378, true, (22961/200000)⟩, ⟨689, true, (177317/1000000)⟩, ⟨679, true, (110319/1000000)⟩, ⟨678, true, (29631/200000)⟩, ⟨468, true, (101207/500000)⟩, ⟨126, true, (23019/125000)⟩, ⟨69, true, (53757/250000)⟩, ⟨67, true, (145951/1000000)⟩, ⟨16, true, (39747/200000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨578, true, (182713/1000000)⟩, ⟨478, true, (13501/62500)⟩, ⟨467, true, (21021/125000)⟩, ⟨357, true, (230859/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨247, true, (257721/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨279, true, (35151/200000)⟩, ⟨568, true, (5659/25000)⟩, ⟨168, true, (9781/62500)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (43129827389/63001000000)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (90090745701/200000000000)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 41, 43, 44, 46, 49, 57, 58, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [19, 78, 29], ⟨58, true, (578559/1000000)⟩⟩, ⟨.polynomial 1, [19, 79, 31], ⟨18, true, (448231/1000000)⟩⟩, ⟨.polynomial 61, [19, 80, 15], ⟨78, true, (193553/500000)⟩⟩, ⟨.polynomial 2, [81, 19, 14], ⟨89, true, (97069/200000)⟩⟩, ⟨.polynomial 3, [28, 19, 71], ⟨123, true, (409807/1000000)⟩⟩, ⟨.polynomial 62, [79, 32, 19], ⟨248, true, (389051/1000000)⟩⟩, ⟨.polynomial 63, [31, 34, 66], ⟨249, true, (131619/250000)⟩⟩, ⟨.polynomial 64, [22, 34, 37], ⟨128, true, (86857/200000)⟩⟩]
def state12 : List Endpoint := [⟨128, true, (86857/200000)⟩, ⟨249, true, (131619/250000)⟩, ⟨248, true, (389051/1000000)⟩, ⟨123, true, (409807/1000000)⟩, ⟨89, true, (97069/200000)⟩, ⟨78, true, (193553/500000)⟩, ⟨18, true, (448231/1000000)⟩, ⟨58, true, (578559/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [31, 34, 17], ⟨359, true, (471851/1000000)⟩⟩, ⟨.polynomial 65, [70, 31, 12], ⟨146, true, (443103/1000000)⟩⟩, ⟨.polynomial 66, [32, 70, 22], ⟨469, true, (371487/1000000)⟩⟩, ⟨.polynomial 6, [32, 71, 68], ⟨489, true, (12563/31250)⟩⟩, ⟨.polynomial 7, [32, 21, 69], ⟨589, true, (403427/1000000)⟩⟩, ⟨.polynomial 8, [95, 91, 94, 32, 64], ⟨36, true, (106763/1000000)⟩⟩, ⟨.polynomial 67, [96, 78, 94, 85, 19], ⟨45, true, (107913/500000)⟩⟩, ⟨.polynomial 68, [97, 24, 95, 6, 20], ⟨59, true, (93797/250000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (93797/250000)⟩, ⟨45, true, (107913/500000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨589, true, (403427/1000000)⟩, ⟨489, true, (12563/31250)⟩, ⟨469, true, (371487/1000000)⟩, ⟨146, true, (443103/1000000)⟩, ⟨359, true, (471851/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [98, 25, 96, 7, 66], ⟨357, true, (246283/1000000)⟩⟩, ⟨.polynomial 69, [97, 4, 16, 26, 67], ⟨578, true, (205019/1000000)⟩⟩, ⟨.polynomial 14, [13, 77, 91, 86, 62], ⟨139, true, (203629/1000000)⟩⟩, ⟨.polynomial 70, [88, 30, 85, 7, 54], ⟨389, true, (64591/500000)⟩⟩, ⟨.polynomial 71, [13, 79, 93, 82, 63], ⟨149, true, (26779/250000)⟩⟩, ⟨.polynomial 72, [94, 8, 93, 80, 64], ⟨189, true, (189649/1000000)⟩⟩, ⟨.polynomial 18, [92, 102, 83, 104, 26, 7, 74], ⟨347, true, (138319/500000)⟩⟩, ⟨.polynomial 18, [93, 103, 84, 105, 27, 8, 29], ⟨15, true, (407443/1000000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (407443/1000000)⟩, ⟨347, true, (138319/500000)⟩, ⟨189, true, (189649/1000000)⟩, ⟨149, true, (26779/250000)⟩, ⟨389, true, (64591/500000)⟩, ⟨139, true, (203629/1000000)⟩, ⟨578, true, (205019/1000000)⟩, ⟨357, true, (246283/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [81, 0, 2, 104, 82, 23, 74], ⟨178, true, (201203/1000000)⟩⟩, ⟨.polynomial 24, [100, 103, 15, 110, 99, 23, 78], ⟨126, true, (25031/125000)⟩⟩, ⟨.polynomial 73, [100, 22, 15, 111, 19, 104, 79], ⟨269, true, (178407/1000000)⟩⟩, ⟨.polynomial 74, [97, 105, 17, 108, 94, 27, 76], ⟨346, true, (12593/62500)⟩⟩, ⟨.polynomial 26, [58, 117, 106, 103, 26, 102, 73], ⟨16, true, (200651/1000000)⟩⟩, ⟨.polynomial 27, [96, 23, 95, 104, 60, 103, 77], ⟨168, true, (170957/1000000)⟩⟩, ⟨.polynomial 29, [119, 97, 104, 32, 116, 100, 77], ⟨46, true, (43663/250000)⟩⟩, ⟨.polynomial 75, [117, 62, 109, 26, 116, 98, 86], ⟨268, true, (24141/250000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (24141/250000)⟩, ⟨46, true, (43663/250000)⟩, ⟨168, true, (170957/1000000)⟩, ⟨16, true, (200651/1000000)⟩, ⟨346, true, (12593/62500)⟩, ⟨269, true, (178407/1000000)⟩, ⟨126, true, (25031/125000)⟩, ⟨178, true, (201203/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [51, 63, 110, 100, 31, 99, 87], ⟨568, true, (241083/1000000)⟩⟩, ⟨.polynomial 32, [12, 57, 106, 5, 26, 100, 79], ⟨369, true, (72/625)⟩⟩, ⟨.polynomial 76, [122, 95, 114, 109, 42, 99, 88], ⟨257, true, (124969/1000000)⟩⟩, ⟨.polynomial 34, [117, 96, 115, 105, 36, 100, 40], ⟨14, true, (481113/1000000)⟩⟩, ⟨.polynomial 37, [46, 15, 93, 106, 16, 97, 72], ⟨379, true, (14179/125000)⟩⟩, ⟨.polynomial 77, [96, 14, 18, 101, 28, 98, 75], ⟨479, true, (3157/31250)⟩⟩, ⟨.polynomial 78, [109, 96, 100, 42, 29, 99, 77], ⟨157, true, (11611/100000)⟩⟩, ⟨.polynomial 40, [121, 97, 15, 2, 41, 48, 77], ⟨79, true, (184729/1000000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (184729/1000000)⟩, ⟨157, true, (11611/100000)⟩, ⟨479, true, (3157/31250)⟩, ⟨379, true, (14179/125000)⟩, ⟨14, true, (481113/1000000)⟩, ⟨257, true, (124969/1000000)⟩, ⟨369, true, (72/625)⟩, ⟨568, true, (241083/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨79, true, (184729/1000000)⟩, ⟨157, true, (11611/100000)⟩, ⟨479, true, (3157/31250)⟩, ⟨14, true, (481113/1000000)⟩, ⟨257, true, (124969/1000000)⟩, ⟨369, true, (72/625)⟩, ⟨568, true, (241083/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43663/250000)⟩, ⟨168, true, (170957/1000000)⟩, ⟨16, true, (200651/1000000)⟩, ⟨346, true, (12593/62500)⟩, ⟨269, true, (178407/1000000)⟩, ⟨126, true, (25031/125000)⟩, ⟨178, true, (201203/1000000)⟩, ⟨347, true, (138319/500000)⟩, ⟨189, true, (189649/1000000)⟩, ⟨149, true, (26779/250000)⟩, ⟨389, true, (64591/500000)⟩, ⟨139, true, (203629/1000000)⟩, ⟨578, true, (205019/1000000)⟩, ⟨357, true, (246283/1000000)⟩, ⟨59, true, (93797/250000)⟩, ⟨45, true, (107913/500000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨489, true, (12563/31250)⟩, ⟨146, true, (443103/1000000)⟩, ⟨128, true, (86857/200000)⟩, ⟨248, true, (389051/1000000)⟩, ⟨89, true, (97069/200000)⟩, ⟨78, true, (193553/500000)⟩, ⟨137, true, (129677/500000)⟩, ⟨357, false, (356707/1000000)⟩, ⟨127, true, (303373/1000000)⟩, ⟨27, true, (1557/12500)⟩, ⟨579, true, (63857/500000)⟩, ⟨378, true, (22961/200000)⟩, ⟨679, true, (110319/1000000)⟩, ⟨468, true, (101207/500000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨478, true, (13501/62500)⟩, ⟨467, true, (21021/125000)⟩, ⟨236, true, (26531/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 34, 36, 37, 44, 45, 47, 48, 49, 50, 52, 54, 59, 61, 62, 64, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 79, [83, 67, 27, 2, 28, 68, 48], ⟨279, true, (93731/500000)⟩⟩, ⟨.polynomial 41, [80, 68, 44, 3, 79, 69, 49], ⟨379, true, (115059/1000000)⟩⟩, ⟨.polynomial 80, [25, 69, 75, 31, 90, 27, 47], ⟨47, true, (181043/1000000)⟩⟩, ⟨.polynomial 42, [6, 70, 73, 32, 0, 19, 49], ⟨17, true, (108009/500000)⟩⟩, ⟨.polynomial 44, [94, 92, 36], ⟨37, true, (220301/500000)⟩⟩, ⟨.polynomial 81, [95, 27, 54], ⟨39, true, (459519/1000000)⟩⟩, ⟨.polynomial 46, [3, 2, 76], ⟨14, true, (490061/1000000)⟩⟩, ⟨.polynomial 47, [15, 93, 45], ⟨48, true, (235033/500000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (235033/500000)⟩, ⟨14, true, (490061/1000000)⟩, ⟨39, true, (459519/1000000)⟩, ⟨37, true, (220301/500000)⟩, ⟨17, true, (108009/500000)⟩, ⟨47, true, (181043/1000000)⟩, ⟨379, true, (115059/1000000)⟩, ⟨279, true, (93731/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [5, 8, 10], ⟨49, true, (116699/250000)⟩⟩, ⟨.polynomial 82, [97, 5, 10], ⟨15, true, (53141/125000)⟩⟩, ⟨.polynomial 83, [49, 96, 16], ⟨58, true, (296641/500000)⟩⟩, ⟨.polynomial 49, [99, 11, 46], ⟨59, true, (405443/1000000)⟩⟩, ⟨.polynomial 84, [22, 98, 21], ⟨18, true, (14519/31250)⟩⟩, ⟨.polynomial 85, [55, 95, 24], ⟨234, true, (427143/1000000)⟩⟩, ⟨.polynomial 50, [96, 21, 52], ⟨248, true, (195989/500000)⟩⟩, ⟨.polynomial 86, [19, 48, 16], ⟨125, true, (136113/250000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (136113/250000)⟩, ⟨248, true, (195989/500000)⟩, ⟨234, true, (427143/1000000)⟩, ⟨18, true, (14519/31250)⟩, ⟨59, true, (405443/1000000)⟩, ⟨58, true, (296641/500000)⟩, ⟨15, true, (53141/125000)⟩, ⟨49, true, (116699/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 87, [29, 23, 25], ⟨128, true, (467769/1000000)⟩⟩, ⟨.polynomial 52, [32, 15, 19], ⟨349, true, (492721/1000000)⟩⟩, ⟨.polynomial 53, [39, 16, 53], ⟨359, true, (15283/31250)⟩⟩, ⟨.polynomial 54, [89, 59, 33], ⟨148, true, (510219/1000000)⟩⟩, ⟨.polynomial 55, [61, 22, 57], ⟨469, true, (379511/1000000)⟩⟩, ⟨.polynomial 56, [61, 23, 88], ⟨489, true, (10251/25000)⟩⟩, ⟨.polynomial 57, [42, 57, 89], ⟨589, true, (425733/1000000)⟩⟩, ⟨.polynomial 88, [13], ⟨13, true, (53141/125000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (53141/125000)⟩, ⟨589, true, (425733/1000000)⟩, ⟨489, true, (10251/25000)⟩, ⟨469, true, (379511/1000000)⟩, ⟨148, true, (510219/1000000)⟩, ⟨359, true, (15283/31250)⟩, ⟨349, true, (492721/1000000)⟩, ⟨128, true, (467769/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [89, 100, 34, 48, 47, 104, 98], ⟨456, true, (68257/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 101, 35, 49, 17, 103, 5], ⟨468, true, (26703/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 102, 36, 50, 56, 62, 40], ⟨678, true, (167151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 103, 37, 51, 56, 45, 43], ⟨689, true, (3783/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [92, 98, 24, 25, 16, 99, 97], ⟨579, true, (131589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [92, 3, 115, 37, 127, 15, 114], ⟨236, true, (134269/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [92, 31, 26, 118, 127, 114, 113], ⟨247, true, (32297/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [91, 2, 31, 119, 122, 111, 13], ⟨347, true, (281439/1000000)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (281439/1000000)⟩, ⟨247, true, (32297/125000)⟩, ⟨236, true, (134269/1000000)⟩, ⟨579, true, (131589/1000000)⟩, ⟨689, true, (3783/20000)⟩, ⟨678, true, (167151/1000000)⟩, ⟨468, true, (26703/125000)⟩, ⟨456, true, (68257/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [92, 3, 32, 120, 122, 13], ⟨357, true, (1017/4000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [93, 4, 33, 121, 41, 8, 12], ⟨467, true, (23417/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [94, 5, 34, 122, 26, 106, 12], ⟨478, true, (238567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [95, 6, 35, 123, 24, 12], ⟨578, true, (216527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [95, 45, 122, 46, 36, 104, 103], ⟨679, true, (4553/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [95, 48, 119, 7, 133, 127, 60], ⟨56, true, (26733/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [96, 49, 120, 8, 133, 14, 31], ⟨16, true, (220579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [97, 50, 121, 9, 73, 34, 36], ⟨67, true, (22573/125000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (22573/125000)⟩, ⟨16, true, (220579/1000000)⟩, ⟨56, true, (26733/100000)⟩, ⟨679, true, (4553/40000)⟩, ⟨578, true, (216527/1000000)⟩, ⟨478, true, (238567/1000000)⟩, ⟨467, true, (23417/125000)⟩, ⟨357, true, (1017/4000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨67, true, (22573/125000)⟩, ⟨16, true, (220579/1000000)⟩, ⟨56, true, (26733/100000)⟩, ⟨679, true, (4553/40000)⟩, ⟨578, true, (216527/1000000)⟩, ⟨478, true, (238567/1000000)⟩, ⟨467, true, (23417/125000)⟩, ⟨357, true, (1017/4000)⟩, ⟨347, true, (281439/1000000)⟩, ⟨247, true, (32297/125000)⟩, ⟨236, true, (134269/1000000)⟩, ⟨689, true, (3783/20000)⟩, ⟨678, true, (167151/1000000)⟩, ⟨13, true, (53141/125000)⟩, ⟨148, true, (510219/1000000)⟩, ⟨359, true, (15283/31250)⟩, ⟨128, true, (467769/1000000)⟩, ⟨125, true, (136113/250000)⟩, ⟨248, true, (195989/500000)⟩, ⟨18, true, (14519/31250)⟩, ⟨15, true, (53141/125000)⟩, ⟨49, true, (116699/250000)⟩, ⟨39, true, (459519/1000000)⟩, ⟨37, true, (220301/500000)⟩, ⟨379, true, (115059/1000000)⟩, ⟨279, true, (93731/500000)⟩, ⟨79, true, (184729/1000000)⟩, ⟨157, true, (11611/100000)⟩, ⟨479, true, (3157/31250)⟩, ⟨369, true, (72/625)⟩, ⟨568, true, (241083/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨168, true, (170957/1000000)⟩, ⟨346, true, (12593/62500)⟩, ⟨269, true, (178407/1000000)⟩, ⟨126, true, (25031/125000)⟩, ⟨178, true, (201203/1000000)⟩, ⟨189, true, (189649/1000000)⟩, ⟨149, true, (26779/250000)⟩, ⟨139, true, (203629/1000000)⟩, ⟨146, true, (443103/1000000)⟩, ⟨137, true, (129677/500000)⟩, ⟨127, true, (303373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 20, 21, 23, 24, 25, 27, 30, 31, 34, 35, 38, 39, 40, 41, 42, 45, 46, 47, 49, 51, 52, 53, 54, 56, 57, 59, 66, 71, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [58, 33, 82, 10, 91, 22, 21], ⟨69, true, (47239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [58, 77, 36, 11, 19, 79, 15], ⟨468, true, (27501/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 72, 44, 11, 86, 80, 45], ⟨378, true, (5743/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [58, 1, 34, 85, 84, 41, 40], ⟨169, true, (145577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 74, 45, 12, 19, 75, 73], ⟨579, true, (135023/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [51, 72, 33, 10, 101, 97, 96], ⟨27, true, (124887/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 73, 34, 11, 46, 38, 2], ⟨167, true, (39631/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [52, 74, 2, 11, 27, 26, 93], ⟨17, true, (118023/500000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (118023/500000)⟩, ⟨167, true, (39631/200000)⟩, ⟨27, true, (124887/1000000)⟩, ⟨579, true, (135023/1000000)⟩, ⟨169, true, (145577/1000000)⟩, ⟨378, true, (5743/50000)⟩, ⟨468, true, (27501/125000)⟩, ⟨69, true, (47239/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [53, 75, 3, 12, 25, 24, 89], ⟨127, true, (312921/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [54, 76, 4, 13, 53, 58], ⟨357, false, (347463/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 77, 5, 14, 87, 53, 49], ⟨137, true, (263031/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 5,8, false⟩, [56, 78, 6, 15, 56], ⟨578, false, (21167/62500)⟩⟩, ⟨.polynomial 89, [99, 4, 39], ⟨15, true, (111289/250000)⟩⟩, ⟨.polynomial 60, [15, 98, 43], ⟨58, true, (601413/1000000)⟩⟩, ⟨.polynomial 90, [101, 40, 9], ⟨59, true, (25797/62500)⟩⟩, ⟨.polynomial 1, [16, 100, 47], ⟨18, true, (60567/125000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (60567/125000)⟩, ⟨59, true, (25797/62500)⟩, ⟨58, true, (601413/1000000)⟩, ⟨15, true, (111289/250000)⟩, ⟨578, false, (21167/62500)⟩, ⟨137, true, (263031/1000000)⟩, ⟨357, false, (347463/1000000)⟩, ⟨127, true, (312921/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [16, 101, 28], ⟨78, true, (88147/200000)⟩⟩, ⟨.polynomial 2, [102, 16, 28], ⟨89, true, (103669/200000)⟩⟩, ⟨.polynomial 3, [28, 53, 94], ⟨123, true, (427517/1000000)⟩⟩, ⟨.polynomial 91, [29, 53, 48], ⟨239, true, (106969/250000)⟩⟩, ⟨.polynomial 92, [29, 11, 90], ⟨124, true, (664297/1000000)⟩⟩, ⟨.polynomial 62, [103, 52, 19], ⟨248, true, (102393/250000)⟩⟩, ⟨.polynomial 63, [31, 47, 50], ⟨249, true, (273431/500000)⟩⟩, ⟨.polynomial 93, [54, 57, 34], ⟨289, true, (464121/1000000)⟩⟩]
def state24 : List Endpoint := [⟨289, true, (464121/1000000)⟩, ⟨249, true, (273431/500000)⟩, ⟨248, true, (102393/250000)⟩, ⟨124, true, (664297/1000000)⟩, ⟨239, true, (106969/250000)⟩, ⟨123, true, (427517/1000000)⟩, ⟨89, true, (103669/200000)⟩, ⟨78, true, (88147/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 5, [31, 48, 19], ⟨359, true, (126083/250000)⟩⟩, ⟨.polynomial 65, [95, 31, 18], ⟨146, true, (478491/1000000)⟩⟩, ⟨.polynomial 94, [96, 31, 62], ⟨148, true, (53277/100000)⟩⟩, ⟨.polynomial 66, [33, 55, 30], ⟨469, true, (80437/200000)⟩⟩, ⟨.polynomial 6, [33, 56, 95], ⟨489, true, (432591/1000000)⟩⟩, ⟨.polynomial 7, [33, 24, 96], ⟨589, true, (8891/20000)⟩⟩, ⟨.polynomial 8, [119, 115, 118, 32, 91], ⟨36, true, (13471/125000)⟩⟩, ⟨.polynomial 67, [120, 104, 118, 111, 21], ⟨45, true, (3462/15625)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (3462/15625)⟩, ⟨36, true, (13471/125000)⟩, ⟨589, true, (8891/20000)⟩, ⟨489, true, (432591/1000000)⟩, ⟨469, true, (80437/200000)⟩, ⟨148, true, (53277/100000)⟩, ⟨146, true, (478491/1000000)⟩, ⟨359, true, (126083/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (3462/15625)⟩, ⟨36, true, (13471/125000)⟩, ⟨589, true, (8891/20000)⟩, ⟨489, true, (432591/1000000)⟩, ⟨469, true, (80437/200000)⟩, ⟨148, true, (53277/100000)⟩, ⟨146, true, (478491/1000000)⟩, ⟨359, true, (126083/250000)⟩, ⟨289, true, (464121/1000000)⟩, ⟨249, true, (273431/500000)⟩, ⟨248, true, (102393/250000)⟩, ⟨124, true, (664297/1000000)⟩, ⟨239, true, (106969/250000)⟩, ⟨123, true, (427517/1000000)⟩, ⟨89, true, (103669/200000)⟩, ⟨78, true, (88147/200000)⟩, ⟨18, true, (60567/125000)⟩, ⟨59, true, (25797/62500)⟩, ⟨58, true, (601413/1000000)⟩, ⟨15, true, (111289/250000)⟩, ⟨578, false, (21167/62500)⟩, ⟨137, true, (263031/1000000)⟩, ⟨357, false, (347463/1000000)⟩, ⟨127, true, (312921/1000000)⟩, ⟨27, true, (124887/1000000)⟩, ⟨579, true, (135023/1000000)⟩, ⟨378, true, (5743/50000)⟩, ⟨468, true, (27501/125000)⟩, ⟨16, true, (220579/1000000)⟩, ⟨56, true, (26733/100000)⟩, ⟨679, true, (4553/40000)⟩, ⟨478, true, (238567/1000000)⟩, ⟨467, true, (23417/125000)⟩, ⟨347, true, (281439/1000000)⟩, ⟨236, true, (134269/1000000)⟩, ⟨689, true, (3783/20000)⟩, ⟨13, true, (53141/125000)⟩, ⟨128, true, (467769/1000000)⟩, ⟨37, true, (220301/500000)⟩, ⟨379, true, (115059/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 38, 40, 42, 43, 45, 48, 55, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [86, 25, 84, 7, 57], ⟨357, true, (52263/200000)⟩⟩, ⟨.polynomial 69, [85, 3, 19, 26, 58], ⟨578, true, (225517/1000000)⟩⟩, ⟨.polynomial 95, [40, 72, 86, 35, 24], ⟨47, true, (193257/1000000)⟩⟩, ⟨.polynomial 96, [41, 28, 87, 42, 25], ⟨79, true, (50503/250000)⟩⟩, ⟨.polynomial 97, [3, 68, 30, 29, 24], ⟨379, true, (2351/20000)⟩⟩, ⟨.polynomial 70, [80, 40, 77, 8, 49], ⟨389, true, (69319/500000)⟩⟩, ⟨.polynomial 98, [18, 72, 84, 13, 57], ⟨139, true, (54199/250000)⟩⟩, ⟨.polynomial 71, [16, 73, 85, 75, 58], ⟨149, true, (55087/500000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (55087/500000)⟩, ⟨139, true, (54199/250000)⟩, ⟨389, true, (69319/500000)⟩, ⟨379, true, (2351/20000)⟩, ⟨79, true, (50503/250000)⟩, ⟨47, true, (193257/1000000)⟩, ⟨578, true, (225517/1000000)⟩, ⟨357, true, (52263/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [86, 10, 16, 74, 59], ⟨189, true, (204143/1000000)⟩⟩, ⟨.polynomial 23, [73, 28, 0, 93, 74, 27, 66], ⟨178, true, (214049/1000000)⟩⟩, ⟨.polynomial 24, [21, 92, 16, 99, 89, 26, 70], ⟨126, true, (105361/500000)⟩⟩, ⟨.polynomial 73, [90, 25, 15, 100, 20, 93, 71], ⟨269, true, (189417/1000000)⟩⟩, ⟨.polynomial 27, [85, 22, 84, 23, 52, 91, 67], ⟨168, true, (87437/500000)⟩⟩, ⟨.polynomial 29, [106, 86, 92, 49, 103, 89, 67], ⟨46, true, (89587/500000)⟩⟩, ⟨.polynomial 75, [104, 54, 96, 27, 103, 87, 76], ⟨268, true, (4953/50000)⟩⟩, ⟨.polynomial 31, [44, 55, 97, 89, 33, 88, 77], ⟨568, true, (246363/1000000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (246363/1000000)⟩, ⟨268, true, (4953/50000)⟩, ⟨46, true, (89587/500000)⟩, ⟨168, true, (87437/500000)⟩, ⟨269, true, (189417/1000000)⟩, ⟨126, true, (105361/500000)⟩, ⟨178, true, (214049/1000000)⟩, ⟨189, true, (204143/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 99, [27, 88, 21, 50, 26, 89, 66], ⟨346, true, (210743/1000000)⟩⟩, ⟨.polynomial 32, [9, 51, 95, 0, 26, 90, 70], ⟨369, true, (12001/100000)⟩⟩, ⟨.polynomial 76, [110, 85, 102, 29, 42, 89, 79], ⟨257, true, (62961/500000)⟩⟩, ⟨.polynomial 34, [105, 86, 103, 95, 57, 90, 41], ⟨14, true, (32561/62500)⟩⟩, ⟨.polynomial 77, [86, 53, 13, 90, 27, 87, 67], ⟨479, true, (13297/125000)⟩⟩, ⟨.polynomial 79, [32, 85, 58, 0, 31, 86, 66], ⟨279, true, (198713/1000000)⟩⟩, ⟨.polynomial 42, [2, 86, 89, 36, 19, 13, 65], ⟨17, true, (118351/500000)⟩⟩, ⟨.polynomial 43, [94, 87, 90, 25, 93, 14, 66], ⟨157, true, (12489/100000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (12489/100000)⟩, ⟨17, true, (118351/500000)⟩, ⟨279, true, (198713/1000000)⟩, ⟨479, true, (13297/125000)⟩, ⟨14, true, (32561/62500)⟩, ⟨257, true, (62961/500000)⟩, ⟨369, true, (12001/100000)⟩, ⟨346, true, (210743/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [110, 108, 46], ⟨37, true, (224923/500000)⟩⟩, ⟨.polynomial 81, [111, 42, 71], ⟨39, true, (497083/1000000)⟩⟩, ⟨.polynomial 46, [23, 3, 93], ⟨14, true, (522959/1000000)⟩⟩, ⟨.polynomial 47, [13, 109, 54], ⟨48, true, (246091/500000)⟩⟩, ⟨.polynomial 48, [25, 24, 7], ⟨49, true, (100329/200000)⟩⟩, ⟨.polynomial 82, [113, 6, 5], ⟨15, true, (7103/15625)⟩⟩, ⟨.polynomial 83, [59, 112, 14], ⟨58, true, (606693/1000000)⟩⟩, ⟨.polynomial 84, [59, 113, 18], ⟨18, true, (488453/1000000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (488453/1000000)⟩, ⟨58, true, (606693/1000000)⟩, ⟨15, true, (7103/15625)⟩, ⟨49, true, (100329/200000)⟩, ⟨48, true, (246091/500000)⟩, ⟨14, true, (522959/1000000)⟩, ⟨39, true, (497083/1000000)⟩, ⟨37, true, (224923/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 85, [66, 111, 15], ⟨234, true, (109503/250000)⟩⟩, ⟨.polynomial 50, [112, 18, 60], ⟨248, true, (103017/250000)⟩⟩, ⟨.polynomial 86, [15, 57, 10], ⟨125, true, (563733/1000000)⟩⟩, ⟨.polynomial 87, [24, 20, 22], ⟨128, true, (30291/62500)⟩⟩, ⟨.polynomial 52, [69, 31, 15], ⟨349, true, (101073/200000)⟩⟩, ⟨.polynomial 53, [36, 32, 62], ⟨359, true, (16059/31250)⟩⟩, ⟨.polynomial 54, [105, 69, 28], ⟨148, true, (34101/62500)⟩⟩, ⟨.polynomial 55, [71, 18, 69], ⟨469, true, (407537/1000000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (407537/1000000)⟩, ⟨148, true, (34101/62500)⟩, ⟨359, true, (16059/31250)⟩, ⟨349, true, (101073/200000)⟩, ⟨128, true, (30291/62500)⟩, ⟨125, true, (563733/1000000)⟩, ⟨248, true, (103017/250000)⟩, ⟨234, true, (109503/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [71, 19, 104], ⟨489, true, (437943/1000000)⟩⟩, ⟨.polynomial 57, [39, 66, 105], ⟨589, true, (22677/50000)⟩⟩, ⟨.polynomial 88, [12], ⟨13, true, (7103/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [105, 116, 71, 44, 43, 120, 114], ⟨456, true, (34331/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [106, 117, 72, 45, 16, 119, 5], ⟨468, true, (44631/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [107, 118, 73, 46, 60, 71, 35], ⟨678, true, (7079/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [108, 119, 74, 47, 60, 40, 37], ⟨689, true, (202839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [107, 2, 129, 33, 141, 14, 128], ⟨236, true, (135611/1000000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (135611/1000000)⟩, ⟨689, true, (202839/1000000)⟩, ⟨678, true, (7079/40000)⟩, ⟨468, true, (44631/200000)⟩, ⟨456, true, (34331/250000)⟩, ⟨13, true, (7103/15625)⟩, ⟨589, true, (22677/50000)⟩, ⟨489, true, (437943/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨236, true, (135611/1000000)⟩, ⟨689, true, (202839/1000000)⟩, ⟨678, true, (7079/40000)⟩, ⟨456, true, (34331/250000)⟩, ⟨13, true, (7103/15625)⟩, ⟨589, true, (22677/50000)⟩, ⟨489, true, (437943/1000000)⟩, ⟨469, true, (407537/1000000)⟩, ⟨148, true, (34101/62500)⟩, ⟨359, true, (16059/31250)⟩, ⟨349, true, (101073/200000)⟩, ⟨128, true, (30291/62500)⟩, ⟨125, true, (563733/1000000)⟩, ⟨248, true, (103017/250000)⟩, ⟨18, true, (488453/1000000)⟩, ⟨58, true, (606693/1000000)⟩, ⟨15, true, (7103/15625)⟩, ⟨49, true, (100329/200000)⟩, ⟨48, true, (246091/500000)⟩, ⟨14, true, (522959/1000000)⟩, ⟨39, true, (497083/1000000)⟩, ⟨37, true, (224923/500000)⟩, ⟨157, true, (12489/100000)⟩, ⟨17, true, (118351/500000)⟩, ⟨279, true, (198713/1000000)⟩, ⟨479, true, (13297/125000)⟩, ⟨369, true, (12001/100000)⟩, ⟨346, true, (210743/1000000)⟩, ⟨568, true, (246363/1000000)⟩, ⟨268, true, (4953/50000)⟩, ⟨46, true, (89587/500000)⟩, ⟨168, true, (87437/500000)⟩, ⟨269, true, (189417/1000000)⟩, ⟨126, true, (105361/500000)⟩, ⟨178, true, (214049/1000000)⟩, ⟨189, true, (204143/1000000)⟩, ⟨149, true, (55087/500000)⟩, ⟨139, true, (54199/250000)⟩, ⟨389, true, (69319/500000)⟩, ⟨79, true, (50503/250000)⟩, ⟨47, true, (193257/1000000)⟩, ⟨45, true, (3462/15625)⟩, ⟨146, true, (478491/1000000)⟩, ⟨124, true, (664297/1000000)⟩, ⟨137, true, (263031/1000000)⟩, ⟨127, true, (312921/1000000)⟩, ⟨27, true, (124887/1000000)⟩, ⟨579, true, (135023/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 48, 54, 59, 69, 71, 72, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 22, 23, 92, 101, 88, 43], ⟨247, true, (129849/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [66, 48, 40, 93, 96, 86, 11], ⟨347, true, (71519/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [67, 49, 41, 94, 96, 11], ⟨357, true, (262951/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [68, 50, 42, 95, 33, 6, 10], ⟨467, true, (193967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [69, 51, 43, 96, 22, 81, 10], ⟨478, true, (251221/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [70, 52, 44, 97, 20, 10], ⟨578, true, (228367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 33, 93, 6, 106, 100, 47], ⟨56, true, (67141/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [70, 34, 94, 7, 106, 11, 26], ⟨16, true, (116149/500000)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (116149/500000)⟩, ⟨56, true, (67141/250000)⟩, ⟨578, true, (228367/1000000)⟩, ⟨478, true, (251221/1000000)⟩, ⟨467, true, (193967/1000000)⟩, ⟨357, true, (262951/1000000)⟩, ⟨347, true, (71519/250000)⟩, ⟨247, true, (129849/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 35, 95, 8, 54, 29, 48], ⟨67, true, (7389/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [72, 36, 96, 9, 105, 29, 26], ⟨69, true, (249361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [72, 91, 43, 10, 23, 93, 18], ⟨468, true, (230961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 86, 56, 10, 100, 94, 59], ⟨378, true, (28743/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [72, 1, 41, 99, 98, 48, 47], ⟨169, true, (150513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 88, 57, 11, 22, 89, 87], ⟨579, true, (68829/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [65, 86, 39, 9, 115, 111, 110], ⟨27, true, (12507/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 87, 40, 10, 57, 46, 2], ⟨167, true, (3251/15625)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (3251/15625)⟩, ⟨27, true, (12507/100000)⟩, ⟨579, true, (68829/500000)⟩, ⟨169, true, (150513/1000000)⟩, ⟨378, true, (28743/250000)⟩, ⟨468, true, (230961/1000000)⟩, ⟨69, true, (249361/1000000)⟩, ⟨67, true, (7389/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [66, 88, 2, 10, 32, 30, 107], ⟨17, true, (248401/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [67, 89, 3, 11, 29, 28, 103], ⟨127, true, (32149/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [68, 90, 4, 12, 67, 72], ⟨357, false, (34413/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 91, 5, 13, 101, 67, 56], ⟨137, true, (269099/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [70, 92, 6, 14, 29, 58], ⟨379, true, (118011/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 5,8, false⟩, [71, 93, 7, 15, 71], ⟨578, false, (336037/1000000)⟩⟩, ⟨.polynomial 100, [62, 5, 97], ⟨14, true, (267329/500000)⟩⟩, ⟨.polynomial 89, [115, 6, 45], ⟨15, true, (466291/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (466291/1000000)⟩, ⟨14, true, (267329/500000)⟩, ⟨578, false, (336037/1000000)⟩, ⟨379, true, (118011/1000000)⟩, ⟨137, true, (269099/1000000)⟩, ⟨357, false, (34413/100000)⟩, ⟨127, true, (32149/100000)⟩, ⟨17, true, (248401/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨15, true, (466291/1000000)⟩, ⟨14, true, (267329/500000)⟩, ⟨578, false, (336037/1000000)⟩, ⟨379, true, (118011/1000000)⟩, ⟨137, true, (269099/1000000)⟩, ⟨357, false, (34413/100000)⟩, ⟨127, true, (32149/100000)⟩, ⟨167, true, (3251/15625)⟩, ⟨27, true, (12507/100000)⟩, ⟨579, true, (68829/500000)⟩, ⟨378, true, (28743/250000)⟩, ⟨468, true, (230961/1000000)⟩, ⟨69, true, (249361/1000000)⟩, ⟨67, true, (7389/40000)⟩, ⟨16, true, (116149/500000)⟩, ⟨56, true, (67141/250000)⟩, ⟨578, true, (228367/1000000)⟩, ⟨478, true, (251221/1000000)⟩, ⟨467, true, (193967/1000000)⟩, ⟨357, true, (262951/1000000)⟩, ⟨347, true, (71519/250000)⟩, ⟨247, true, (129849/500000)⟩, ⟨236, true, (135611/1000000)⟩, ⟨689, true, (202839/1000000)⟩, ⟨678, true, (7079/40000)⟩, ⟨13, true, (7103/15625)⟩, ⟨128, true, (30291/62500)⟩, ⟨49, true, (100329/200000)⟩, ⟨39, true, (497083/1000000)⟩, ⟨279, true, (198713/1000000)⟩, ⟨479, true, (13297/125000)⟩, ⟨369, true, (12001/100000)⟩, ⟨568, true, (246363/1000000)⟩, ⟨268, true, (4953/50000)⟩, ⟨168, true, (87437/500000)⟩, ⟨269, true, (189417/1000000)⟩, ⟨126, true, (105361/500000)⟩, ⟨178, true, (214049/1000000)⟩, ⟨79, true, (50503/250000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 35, 41, 44, 48, 49, 50, 52, 53, 55, 56, 57, 58, 63, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [15, 79, 32], ⟨58, true, (607927/1000000)⟩⟩, ⟨.polynomial 90, [82, 39, 10], ⟨59, true, (43267/100000)⟩⟩, ⟨.polynomial 1, [16, 81, 36], ⟨18, true, (125043/250000)⟩⟩, ⟨.polynomial 61, [16, 82, 27], ⟨78, true, (4547/10000)⟩⟩, ⟨.polynomial 2, [83, 16, 27], ⟨89, true, (1363/2500)⟩⟩, ⟨.polynomial 3, [27, 41, 75], ⟨123, true, (439333/1000000)⟩⟩, ⟨.polynomial 91, [28, 41, 37], ⟨239, true, (222519/500000)⟩⟩, ⟨.polynomial 92, [28, 13, 71], ⟨124, true, (168547/250000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (168547/250000)⟩, ⟨239, true, (222519/500000)⟩, ⟨123, true, (439333/1000000)⟩, ⟨89, true, (1363/2500)⟩, ⟨78, true, (4547/10000)⟩, ⟨18, true, (125043/250000)⟩, ⟨59, true, (43267/100000)⟩, ⟨58, true, (607927/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [84, 41, 19], ⟨248, true, (423021/1000000)⟩⟩, ⟨.polynomial 63, [30, 38, 39], ⟨249, true, (564787/1000000)⟩⟩, ⟨.polynomial 93, [43, 45, 33], ⟨289, true, (122829/250000)⟩⟩, ⟨.polynomial 4, [31, 14, 41], ⟨349, true, (510463/1000000)⟩⟩, ⟨.polynomial 5, [31, 15, 21], ⟨359, true, (25931/50000)⟩⟩, ⟨.polynomial 65, [77, 31, 20], ⟨146, true, (495031/1000000)⟩⟩, ⟨.polynomial 94, [78, 31, 51], ⟨148, true, (55827/100000)⟩⟩, ⟨.polynomial 6, [32, 45, 76], ⟨489, true, (450597/1000000)⟩⟩]
def state36 : List Endpoint := [⟨489, true, (450597/1000000)⟩, ⟨148, true, (55827/100000)⟩, ⟨146, true, (495031/1000000)⟩, ⟨359, true, (25931/50000)⟩, ⟨349, true, (510463/1000000)⟩, ⟨289, true, (122829/250000)⟩, ⟨249, true, (564787/1000000)⟩, ⟨248, true, (423021/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 7, [32, 25, 77], ⟨589, true, (18361/40000)⟩⟩, ⟨.polynomial 8, [100, 96, 99, 32, 72], ⟨36, true, (1349/12500)⟩⟩, ⟨.polynomial 12, [90, 49, 6, 87, 64], ⟨389, true, (35129/250000)⟩⟩, ⟨.polynomial 67, [102, 86, 100, 93, 24], ⟨45, true, (111857/500000)⟩⟩, ⟨.polynomial 68, [103, 29, 101, 7, 74], ⟨357, true, (33397/125000)⟩⟩, ⟨.polynomial 69, [102, 4, 20, 30, 75], ⟨578, true, (232561/1000000)⟩⟩, ⟨.polynomial 101, [103, 83, 18, 31, 24], ⟨79, true, (106003/500000)⟩⟩, ⟨.polynomial 97, [2, 84, 33, 32, 25], ⟨379, true, (1513/12500)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (1513/12500)⟩, ⟨79, true, (106003/500000)⟩, ⟨578, true, (232561/1000000)⟩, ⟨357, true, (33397/125000)⟩, ⟨45, true, (111857/500000)⟩, ⟨389, true, (35129/250000)⟩, ⟨36, true, (1349/12500)⟩, ⟨589, true, (18361/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 102, [96, 7, 5, 90, 65], ⟨358, true, (19393/200000)⟩⟩, ⟨.polynomial 70, [97, 48, 94, 9, 67], ⟨389, true, (72853/500000)⟩⟩, ⟨.polynomial 98, [19, 89, 101, 13, 75], ⟨139, true, (111847/500000)⟩⟩, ⟨.polynomial 71, [17, 90, 102, 92, 76], ⟨149, true, (112863/1000000)⟩⟩, ⟨.polynomial 72, [103, 11, 17, 91, 77], ⟨189, true, (212603/1000000)⟩⟩, ⟨.polynomial 23, [90, 29, 0, 110, 91, 28, 83], ⟨178, true, (220229/1000000)⟩⟩, ⟨.polynomial 24, [22, 109, 16, 116, 106, 27, 87], ⟨126, true, (108127/500000)⟩⟩, ⟨.polynomial 27, [101, 22, 100, 23, 70, 107, 83], ⟨168, true, (178163/1000000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (178163/1000000)⟩, ⟨126, true, (108127/500000)⟩, ⟨178, true, (220229/1000000)⟩, ⟨189, true, (212603/1000000)⟩, ⟨149, true, (112863/1000000)⟩, ⟨139, true, (111847/500000)⟩, ⟨389, true, (72853/500000)⟩, ⟨358, true, (19393/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 103, [106, 119, 12, 54, 115, 108, 92], ⟨256, true, (65823/500000)⟩⟩, ⟨.polynomial 104, [21, 120, 60, 55, 61, 109, 93], ⟨269, true, (198381/1000000)⟩⟩, ⟨.polynomial 29, [124, 104, 110, 59, 121, 107, 85], ⟨46, true, (91663/500000)⟩⟩, ⟨.polynomial 75, [122, 74, 114, 29, 121, 105, 94], ⟨268, true, (4029/40000)⟩⟩, ⟨.polynomial 31, [51, 75, 115, 107, 35, 106, 95], ⟨568, true, (247593/1000000)⟩⟩, ⟨.polynomial 99, [29, 106, 22, 59, 28, 107, 85], ⟨346, true, (218543/1000000)⟩⟩, ⟨.polynomial 32, [10, 60, 113, 0, 28, 108, 88], ⟨369, true, (62083/500000)⟩⟩, ⟨.polynomial 76, [128, 103, 120, 31, 47, 107, 97], ⟨257, true, (127173/1000000)⟩⟩]
def state39 : List Endpoint := [⟨257, true, (127173/1000000)⟩, ⟨369, true, (62083/500000)⟩, ⟨346, true, (218543/1000000)⟩, ⟨568, true, (247593/1000000)⟩, ⟨268, true, (4029/40000)⟩, ⟨46, true, (91663/500000)⟩, ⟨269, true, (198381/1000000)⟩, ⟨256, true, (65823/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨257, true, (127173/1000000)⟩, ⟨369, true, (62083/500000)⟩, ⟨346, true, (218543/1000000)⟩, ⟨568, true, (247593/1000000)⟩, ⟨268, true, (4029/40000)⟩, ⟨46, true, (91663/500000)⟩, ⟨269, true, (198381/1000000)⟩, ⟨256, true, (65823/500000)⟩, ⟨168, true, (178163/1000000)⟩, ⟨126, true, (108127/500000)⟩, ⟨178, true, (220229/1000000)⟩, ⟨189, true, (212603/1000000)⟩, ⟨139, true, (111847/500000)⟩, ⟨389, true, (72853/500000)⟩, ⟨358, true, (19393/200000)⟩, ⟨379, true, (1513/12500)⟩, ⟨79, true, (106003/500000)⟩, ⟨578, true, (232561/1000000)⟩, ⟨357, true, (33397/125000)⟩, ⟨45, true, (111857/500000)⟩, ⟨36, true, (1349/12500)⟩, ⟨589, true, (18361/40000)⟩, ⟨489, true, (450597/1000000)⟩, ⟨359, true, (25931/50000)⟩, ⟨248, true, (423021/1000000)⟩, ⟨124, true, (168547/250000)⟩, ⟨89, true, (1363/2500)⟩, ⟨59, true, (43267/100000)⟩, ⟨14, true, (267329/500000)⟩, ⟨137, true, (269099/1000000)⟩, ⟨357, false, (34413/100000)⟩, ⟨127, true, (32149/100000)⟩, ⟨579, true, (68829/500000)⟩, ⟨468, true, (230961/1000000)⟩, ⟨16, true, (116149/500000)⟩, ⟨56, true, (67141/250000)⟩, ⟨478, true, (251221/1000000)⟩, ⟨347, true, (71519/250000)⟩, ⟨236, true, (135611/1000000)⟩, ⟨128, true, (30291/62500)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 31, 32, 35, 38, 41, 44, 45, 46, 49, 51, 54, 55, 57, 60, 62, 66, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 77, [62, 37, 12, 66, 23, 63, 46], ⟨479, true, (27279/250000)⟩⟩, ⟨.polynomial 79, [26, 61, 40, 0, 25, 62, 45], ⟨279, true, (41149/200000)⟩⟩, ⟨.polynomial 80, [21, 62, 68, 28, 82, 24, 43], ⟨47, true, (200133/1000000)⟩⟩, ⟨.polynomial 42, [31, 63, 66, 29, 0, 14, 45], ⟨17, true, (62161/250000)⟩⟩, ⟨.polynomial 43, [71, 64, 67, 25, 70, 15, 46], ⟨157, true, (128599/1000000)⟩⟩, ⟨.polynomial 44, [87, 85, 35], ⟨37, true, (453179/1000000)⟩⟩, ⟨.polynomial 81, [88, 33, 51], ⟨39, true, (517001/1000000)⟩⟩, ⟨.polynomial 46, [4, 3, 70], ⟨14, true, (541777/1000000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (541777/1000000)⟩, ⟨39, true, (517001/1000000)⟩, ⟨37, true, (453179/1000000)⟩, ⟨157, true, (128599/1000000)⟩, ⟨17, true, (62161/250000)⟩, ⟨47, true, (200133/1000000)⟩, ⟨279, true, (41149/200000)⟩, ⟨479, true, (27279/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [13, 86, 41], ⟨48, true, (507287/1000000)⟩⟩, ⟨.polynomial 48, [6, 25, 8], ⟨49, true, (104251/200000)⟩⟩, ⟨.polynomial 82, [90, 6, 5], ⟨15, true, (470243/1000000)⟩⟩, ⟨.polynomial 83, [46, 89, 14], ⟨58, true, (609157/1000000)⟩⟩, ⟨.polynomial 84, [46, 90, 20], ⟨18, true, (503461/1000000)⟩⟩, ⟨.polynomial 85, [51, 88, 15], ⟨234, true, (223577/500000)⟩⟩, ⟨.polynomial 50, [89, 18, 47], ⟨248, true, (212343/500000)⟩⟩, ⟨.polynomial 86, [15, 46, 10], ⟨125, true, (288631/500000)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (288631/500000)⟩, ⟨248, true, (212343/500000)⟩, ⟨234, true, (223577/500000)⟩, ⟨18, true, (503461/1000000)⟩, ⟨58, true, (609157/1000000)⟩, ⟨15, true, (470243/1000000)⟩, ⟨49, true, (104251/200000)⟩, ⟨48, true, (507287/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 105, [23, 20, 19], ⟨258, true, (119991/250000)⟩⟩, ⟨.polynomial 106, [17, 15, 49], ⟨259, true, (29411/62500)⟩⟩, ⟨.polynomial 87, [27, 22, 26], ⟨128, true, (247571/500000)⟩⟩, ⟨.polynomial 52, [56, 34, 18], ⟨349, true, (64529/125000)⟩⟩, ⟨.polynomial 53, [38, 35, 52], ⟨359, true, (262937/500000)⟩⟩, ⟨.polynomial 54, [84, 57, 31], ⟨148, true, (11289/20000)⟩⟩, ⟨.polynomial 56, [58, 21, 82], ⟨489, true, (453337/1000000)⟩⟩, ⟨.polynomial 107, [18, 40, 33], ⟨158, true, (581389/1000000)⟩⟩]
def state42 : List Endpoint := [⟨158, true, (581389/1000000)⟩, ⟨489, true, (453337/1000000)⟩, ⟨148, true, (11289/20000)⟩, ⟨359, true, (262937/500000)⟩, ⟨349, true, (64529/125000)⟩, ⟨128, true, (247571/500000)⟩, ⟨259, true, (29411/62500)⟩, ⟨258, true, (119991/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [41, 56, 84], ⟨589, true, (463219/1000000)⟩⟩, ⟨.polynomial 108, [11], ⟨123, true, (223577/500000)⟩⟩, ⟨.polynomial 88, [15], ⟨13, true, (470243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 96, 61, 47, 53, 40, 38], ⟨689, true, (106469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [85, 61, 106, 33, 118, 14, 105], ⟨236, true, (6837/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [85, 24, 25, 109, 118, 105, 54], ⟨247, true, (130631/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [84, 62, 46, 110, 118, 12], ⟨257, true, (64257/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [85, 63, 47, 111, 114, 104, 11], ⟨347, true, (289833/1000000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (289833/1000000)⟩, ⟨257, true, (64257/500000)⟩, ⟨247, true, (130631/500000)⟩, ⟨236, true, (6837/50000)⟩, ⟨689, true, (106469/500000)⟩, ⟨13, true, (470243/1000000)⟩, ⟨123, true, (223577/500000)⟩, ⟨589, true, (463219/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [86, 64, 48, 112, 114, 11], ⟨357, true, (268417/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [87, 65, 49, 113, 24, 98, 10], ⟨478, true, (259617/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [88, 66, 50, 114, 22, 9], ⟨578, true, (23359/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [87, 37, 110, 6, 123, 117, 54], ⟨56, true, (33633/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [88, 38, 111, 7, 123, 9, 28], ⟨16, true, (239137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [89, 39, 112, 8, 121, 30, 27], ⟨69, true, (256889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [89, 107, 47, 9, 23, 109, 16], ⟨468, true, (47483/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [90, 108, 48, 10, 22, 53, 15], ⟨568, true, (251299/1000000)⟩⟩]
def state44 : List Endpoint := [⟨568, true, (251299/1000000)⟩, ⟨468, true, (47483/200000)⟩, ⟨69, true, (256889/1000000)⟩, ⟨16, true, (239137/1000000)⟩, ⟨56, true, (33633/125000)⟩, ⟨578, true, (23359/100000)⟩, ⟨478, true, (259617/1000000)⟩, ⟨357, true, (268417/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨568, true, (251299/1000000)⟩, ⟨468, true, (47483/200000)⟩, ⟨69, true, (256889/1000000)⟩, ⟨16, true, (239137/1000000)⟩, ⟨56, true, (33633/125000)⟩, ⟨578, true, (23359/100000)⟩, ⟨478, true, (259617/1000000)⟩, ⟨357, true, (268417/1000000)⟩, ⟨347, true, (289833/1000000)⟩, ⟨257, true, (64257/500000)⟩, ⟨247, true, (130631/500000)⟩, ⟨236, true, (6837/50000)⟩, ⟨689, true, (106469/500000)⟩, ⟨13, true, (470243/1000000)⟩, ⟨123, true, (223577/500000)⟩, ⟨359, true, (262937/500000)⟩, ⟨128, true, (247571/500000)⟩, ⟨125, true, (288631/500000)⟩, ⟨18, true, (503461/1000000)⟩, ⟨15, true, (470243/1000000)⟩, ⟨49, true, (104251/200000)⟩, ⟨39, true, (517001/1000000)⟩, ⟨37, true, (453179/1000000)⟩, ⟨157, true, (128599/1000000)⟩, ⟨47, true, (200133/1000000)⟩, ⟨279, true, (41149/200000)⟩, ⟨479, true, (27279/250000)⟩, ⟨369, true, (62083/500000)⟩, ⟨268, true, (4029/40000)⟩, ⟨269, true, (198381/1000000)⟩, ⟨168, true, (178163/1000000)⟩, ⟨178, true, (220229/1000000)⟩, ⟨139, true, (111847/500000)⟩, ⟨389, true, (72853/500000)⟩, ⟨358, true, (19393/200000)⟩, ⟨79, true, (106003/500000)⟩, ⟨137, true, (269099/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 21, 24, 27, 29, 30, 33, 34, 35, 37, 38, 39, 41, 44, 46, 48, 50, 52, 53, 54, 56, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 60, 36, 8, 15, 61, 59], ⟨579, true, (138929/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [39, 58, 0, 6, 20, 19, 77], ⟨17, true, (15971/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [40, 59, 1, 7, 19, 18, 73], ⟨127, true, (81737/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [41, 60, 2, 8, 37, 45], ⟨357, false, (342471/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 61, 3, 9, 71, 41, 36], ⟨137, true, (681/2500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [43, 62, 4, 10, 20, 38], ⟨379, true, (122021/1000000)⟩⟩, ⟨.polynomial 100, [30, 4, 66], ⟨14, true, (548669/1000000)⟩⟩, ⟨.polynomial 89, [84, 5, 30], ⟨15, true, (95427/200000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (95427/200000)⟩, ⟨14, true, (548669/1000000)⟩, ⟨379, true, (122021/1000000)⟩, ⟨137, true, (681/2500)⟩, ⟨357, false, (342471/1000000)⟩, ⟨127, true, (81737/250000)⟩, ⟨17, true, (15971/62500)⟩, ⟨579, true, (138929/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [12, 83, 8], ⟨58, true, (613363/1000000)⟩⟩, ⟨.polynomial 90, [86, 44, 8], ⟨59, true, (88787/200000)⟩⟩, ⟨.polynomial 2, [85, 12, 22], ⟨89, true, (562827/1000000)⟩⟩, ⟨.polynomial 91, [22, 40, 38], ⟨239, true, (459287/1000000)⟩⟩, ⟨.polynomial 92, [22, 9, 72], ⟨124, true, (68121/100000)⟩⟩, ⟨.polynomial 62, [85, 41, 14], ⟨248, true, (21557/50000)⟩⟩, ⟨.polynomial 63, [24, 39, 40], ⟨249, true, (576123/1000000)⟩⟩, ⟨.polynomial 109, [24, 40, 14], ⟨259, true, (118297/250000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (118297/250000)⟩, ⟨249, true, (576123/1000000)⟩, ⟨248, true, (21557/50000)⟩, ⟨124, true, (68121/100000)⟩, ⟨239, true, (459287/1000000)⟩, ⟨89, true, (562827/1000000)⟩, ⟨59, true, (88787/200000)⟩, ⟨58, true, (613363/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 93, [44, 45, 28], ⟨289, true, (128011/250000)⟩⟩, ⟨.polynomial 4, [25, 11, 43], ⟨349, true, (52097/100000)⟩⟩, ⟨.polynomial 5, [25, 12, 17], ⟨359, true, (529367/1000000)⟩⟩, ⟨.polynomial 94, [79, 25, 50], ⟨148, true, (286423/500000)⟩⟩, ⟨.polynomial 6, [26, 46, 77], ⟨489, true, (461733/1000000)⟩⟩, ⟨.polynomial 7, [26, 20, 78], ⟨589, true, (465519/1000000)⟩⟩, ⟨.polynomial 8, [101, 97, 100, 26, 74], ⟨36, true, (53991/500000)⟩⟩, ⟨.polynomial 110, [107, 22, 100, 7, 74], ⟨257, true, (32351/250000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (32351/250000)⟩, ⟨36, true, (53991/500000)⟩, ⟨589, true, (465519/1000000)⟩, ⟨489, true, (461733/1000000)⟩, ⟨148, true, (286423/500000)⟩, ⟨359, true, (529367/1000000)⟩, ⟨349, true, (52097/100000)⟩, ⟨289, true, (128011/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 67, [103, 87, 101, 94, 20], ⟨45, true, (112399/500000)⟩⟩, ⟨.polynomial 68, [104, 24, 102, 6, 76], ⟨357, true, (135331/500000)⟩⟩, ⟨.polynomial 69, [103, 4, 17, 25, 77], ⟨578, true, (59121/250000)⟩⟩, ⟨.polynomial 96, [49, 26, 104, 21, 23], ⟨79, true, (8679/40000)⟩⟩, ⟨.polynomial 102, [96, 6, 61, 90, 67], ⟨358, true, (19771/200000)⟩⟩, ⟨.polynomial 111, [97, 59, 94, 9, 69], ⟨138, true, (167463/1000000)⟩⟩, ⟨.polynomial 70, [98, 42, 95, 9, 70], ⟨389, true, (150441/1000000)⟩⟩, ⟨.polynomial 98, [19, 90, 102, 12, 77], ⟨139, true, (57271/250000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (57271/250000)⟩, ⟨389, true, (150441/1000000)⟩, ⟨138, true, (167463/1000000)⟩, ⟨358, true, (19771/200000)⟩, ⟨79, true, (8679/40000)⟩, ⟨578, true, (59121/250000)⟩, ⟨357, true, (135331/500000)⟩, ⟨45, true, (112399/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨139, true, (57271/250000)⟩, ⟨389, true, (150441/1000000)⟩, ⟨138, true, (167463/1000000)⟩, ⟨358, true, (19771/200000)⟩, ⟨79, true, (8679/40000)⟩, ⟨578, true, (59121/250000)⟩, ⟨357, true, (135331/500000)⟩, ⟨45, true, (112399/500000)⟩, ⟨257, true, (32351/250000)⟩, ⟨36, true, (53991/500000)⟩, ⟨589, true, (465519/1000000)⟩, ⟨489, true, (461733/1000000)⟩, ⟨148, true, (286423/500000)⟩, ⟨359, true, (529367/1000000)⟩, ⟨349, true, (52097/100000)⟩, ⟨289, true, (128011/250000)⟩, ⟨249, true, (576123/1000000)⟩, ⟨248, true, (21557/50000)⟩, ⟨124, true, (68121/100000)⟩, ⟨89, true, (562827/1000000)⟩, ⟨59, true, (88787/200000)⟩, ⟨58, true, (613363/1000000)⟩, ⟨15, true, (95427/200000)⟩, ⟨14, true, (548669/1000000)⟩, ⟨137, true, (681/2500)⟩, ⟨127, true, (81737/250000)⟩, ⟨579, true, (138929/1000000)⟩, ⟨568, true, (251299/1000000)⟩, ⟨468, true, (47483/200000)⟩, ⟨16, true, (239137/1000000)⟩, ⟨478, true, (259617/1000000)⟩, ⟨347, true, (289833/1000000)⟩, ⟨236, true, (6837/50000)⟩, ⟨13, true, (470243/1000000)⟩, ⟨123, true, (223577/500000)⟩, ⟨128, true, (247571/500000)⟩, ⟨49, true, (104251/200000)⟩, ⟨39, true, (517001/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 35, 38, 40, 43, 45, 46, 48, 52, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 71, [16, 59, 70, 61, 46], ⟨149, true, (114563/1000000)⟩⟩, ⟨.polynomial 72, [71, 11, 16, 60, 47], ⟨189, true, (217677/1000000)⟩⟩, ⟨.polynomial 112, [15, 59, 3, 28, 40], ⟨379, true, (24751/200000)⟩⟩, ⟨.polynomial 23, [60, 25, 1, 79, 61, 24, 54], ⟨178, true, (55971/250000)⟩⟩, ⟨.polynomial 27, [70, 21, 69, 22, 6, 75, 53], ⟨168, true, (9017/50000)⟩⟩, ⟨.polynomial 103, [74, 86, 12, 37, 83, 76, 61], ⟨256, true, (66069/500000)⟩⟩, ⟨.polynomial 113, [74, 87, 29, 38, 39, 77, 62], ⟨126, true, (220619/1000000)⟩⟩, ⟨.polynomial 104, [21, 88, 43, 39, 44, 78, 63], ⟨269, true, (51459/250000)⟩⟩]
def state49 : List Endpoint := [⟨269, true, (51459/250000)⟩, ⟨126, true, (220619/1000000)⟩, ⟨256, true, (66069/500000)⟩, ⟨168, true, (9017/50000)⟩, ⟨178, true, (55971/250000)⟩, ⟨379, true, (24751/200000)⟩, ⟨189, true, (217677/1000000)⟩, ⟨149, true, (114563/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 29, [92, 74, 79, 41, 89, 76, 56], ⟨46, true, (185531/1000000)⟩⟩, ⟨.polynomial 75, [90, 11, 83, 43, 89, 75, 64], ⟨268, true, (10187/100000)⟩⟩, ⟨.polynomial 99, [28, 75, 22, 42, 27, 76, 55], ⟨346, true, (223499/1000000)⟩⟩, ⟨.polynomial 32, [10, 43, 81, 0, 27, 77, 58], ⟨369, true, (3171/25000)⟩⟩, ⟨.polynomial 77, [71, 43, 12, 75, 25, 72, 55], ⟨479, true, (111227/1000000)⟩⟩, ⟨.polynomial 79, [31, 70, 48, 0, 30, 71, 54], ⟨279, true, (210523/1000000)⟩⟩, ⟨.polynomial 80, [21, 71, 77, 33, 90, 25, 52], ⟨47, true, (205031/1000000)⟩⟩, ⟨.polynomial 42, [38, 72, 75, 34, 0, 13, 54], ⟨17, true, (257381/1000000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (257381/1000000)⟩, ⟨47, true, (205031/1000000)⟩, ⟨279, true, (210523/1000000)⟩, ⟨479, true, (111227/1000000)⟩, ⟨369, true, (3171/25000)⟩, ⟨346, true, (223499/1000000)⟩, ⟨268, true, (10187/100000)⟩, ⟨46, true, (185531/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 43, [80, 73, 76, 26, 79, 14, 55], ⟨157, true, (13047/100000)⟩⟩, ⟨.polynomial 114, [26, 8, 6], ⟨34, true, (129253/250000)⟩⟩, ⟨.polynomial 81, [96, 38, 60], ⟨39, true, (264133/500000)⟩⟩, ⟨.polynomial 46, [4, 3, 79], ⟨14, true, (138853/250000)⟩⟩, ⟨.polynomial 47, [11, 94, 48], ⟨48, true, (257973/500000)⟩⟩, ⟨.polynomial 48, [6, 25, 8], ⟨49, true, (533233/1000000)⟩⟩, ⟨.polynomial 82, [98, 6, 5], ⟨15, true, (480851/1000000)⟩⟩, ⟨.polynomial 84, [52, 97, 18], ⟨18, true, (512477/1000000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (512477/1000000)⟩, ⟨15, true, (480851/1000000)⟩, ⟨49, true, (533233/1000000)⟩, ⟨48, true, (257973/500000)⟩, ⟨14, true, (138853/250000)⟩, ⟨39, true, (264133/500000)⟩, ⟨34, true, (129253/250000)⟩, ⟨157, true, (13047/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 85, [56, 95, 13], ⟨234, true, (453239/1000000)⟩⟩, ⟨.polynomial 50, [96, 15, 53], ⟨248, true, (86457/200000)⟩⟩, ⟨.polynomial 86, [34, 51, 9], ⟨125, true, (293411/500000)⟩⟩, ⟨.polynomial 105, [21, 17, 54], ⟨258, true, (485307/1000000)⟩⟩, ⟨.polynomial 106, [36, 14, 54], ⟨259, true, (59857/125000)⟩⟩, ⟨.polynomial 87, [22, 19, 24], ⟨128, true, (502829/1000000)⟩⟩, ⟨.polynomial 52, [61, 27, 17], ⟨349, true, (104963/200000)⟩⟩, ⟨.polynomial 115, [37, 55, 14], ⟨135, true, (168383/250000)⟩⟩]
def state52 : List Endpoint := [⟨135, true, (168383/250000)⟩, ⟨349, true, (104963/200000)⟩, ⟨128, true, (502829/1000000)⟩, ⟨259, true, (59857/125000)⟩, ⟨258, true, (485307/1000000)⟩, ⟨125, true, (293411/500000)⟩, ⟨248, true, (86457/200000)⟩, ⟨234, true, (453239/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 53, [38, 29, 58], ⟨359, true, (266673/500000)⟩⟩, ⟨.polynomial 54, [93, 63, 29], ⟨148, true, (576501/1000000)⟩⟩, ⟨.polynomial 56, [64, 21, 91], ⟨489, true, (115961/250000)⟩⟩, ⟨.polynomial 107, [18, 40, 31], ⟨158, true, (295419/500000)⟩⟩, ⟨.polynomial 57, [41, 62, 93], ⟨589, true, (468413/1000000)⟩⟩, ⟨.polynomial 108, [12], ⟨123, true, (453239/1000000)⟩⟩, ⟨.polynomial 88, [15], ⟨13, true, (480851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [94, 105, 68, 48, 58, 40, 37], ⟨689, true, (219551/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (219551/1000000)⟩, ⟨13, true, (480851/1000000)⟩, ⟨123, true, (453239/1000000)⟩, ⟨589, true, (468413/1000000)⟩, ⟨158, true, (295419/500000)⟩, ⟨489, true, (115961/250000)⟩, ⟨148, true, (576501/1000000)⟩, ⟨359, true, (266673/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨689, true, (219551/1000000)⟩, ⟨13, true, (480851/1000000)⟩, ⟨123, true, (453239/1000000)⟩, ⟨589, true, (468413/1000000)⟩, ⟨158, true, (295419/500000)⟩, ⟨489, true, (115961/250000)⟩, ⟨148, true, (576501/1000000)⟩, ⟨359, true, (266673/500000)⟩, ⟨135, true, (168383/250000)⟩, ⟨349, true, (104963/200000)⟩, ⟨128, true, (502829/1000000)⟩, ⟨259, true, (59857/125000)⟩, ⟨258, true, (485307/1000000)⟩, ⟨125, true, (293411/500000)⟩, ⟨248, true, (86457/200000)⟩, ⟨234, true, (453239/1000000)⟩, ⟨18, true, (512477/1000000)⟩, ⟨15, true, (480851/1000000)⟩, ⟨49, true, (533233/1000000)⟩, ⟨48, true, (257973/500000)⟩, ⟨14, true, (138853/250000)⟩, ⟨39, true, (264133/500000)⟩, ⟨34, true, (129253/250000)⟩, ⟨157, true, (13047/100000)⟩, ⟨17, true, (257381/1000000)⟩, ⟨47, true, (205031/1000000)⟩, ⟨279, true, (210523/1000000)⟩, ⟨479, true, (111227/1000000)⟩, ⟨369, true, (3171/25000)⟩, ⟨346, true, (223499/1000000)⟩, ⟨268, true, (10187/100000)⟩, ⟨46, true, (185531/1000000)⟩, ⟨269, true, (51459/250000)⟩, ⟨126, true, (220619/1000000)⟩, ⟨168, true, (9017/50000)⟩, ⟨178, true, (55971/250000)⟩, ⟨139, true, (57271/250000)⟩, ⟨389, true, (150441/1000000)⟩, ⟨138, true, (167463/1000000)⟩, ⟨358, true, (19771/200000)⟩, ⟨79, true, (8679/40000)⟩, ⟨45, true, (112399/500000)⟩, ⟨124, true, (68121/100000)⟩, ⟨58, true, (613363/1000000)⟩, ⟨137, true, (681/2500)⟩, ⟨579, true, (138929/1000000)⟩, ⟨468, true, (47483/200000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 42, 43, 44, 47, 58, 61, 64, 66, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [63, 46, 82, 31, 93, 15, 81], ⟨236, true, (34373/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 24, 25, 85, 93, 81, 43], ⟨247, true, (262377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [62, 47, 42, 86, 93, 13], ⟨257, true, (65187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [63, 48, 43, 87, 25, 80, 12], ⟨347, true, (292791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [64, 49, 44, 88, 90, 11], ⟨357, true, (271343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [65, 50, 45, 89, 24, 76, 10], ⟨478, true, (132299/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [66, 51, 46, 90, 49, 9], ⟨578, true, (236979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 36, 86, 6, 98, 93, 48], ⟨56, true, (269329/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (269329/1000000)⟩, ⟨578, true, (236979/1000000)⟩, ⟨478, true, (132299/500000)⟩, ⟨357, true, (271343/1000000)⟩, ⟨347, true, (292791/1000000)⟩, ⟨257, true, (65187/500000)⟩, ⟨247, true, (262377/1000000)⟩, ⟨236, true, (34373/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 37, 87, 7, 98, 9, 28], ⟨16, true, (15249/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [67, 38, 88, 8, 96, 30, 27], ⟨69, true, (261433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 85, 43, 9, 24, 86, 16], ⟨468, true, (120767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 86, 44, 10, 23, 50, 15], ⟨568, true, (127901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 81, 56, 8, 19, 82, 80], ⟨579, true, (69861/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [60, 79, 0, 6, 30, 29, 96], ⟨17, true, (130037/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [61, 80, 1, 7, 27, 24, 92], ⟨127, true, (165421/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [62, 81, 2, 8, 54, 66], ⟨357, false, (341001/1000000)⟩⟩]
def state55 : List Endpoint := [⟨357, false, (341001/1000000)⟩, ⟨127, true, (165421/500000)⟩, ⟨17, true, (130037/500000)⟩, ⟨579, true, (69861/500000)⟩, ⟨568, true, (127901/500000)⟩, ⟨468, true, (120767/500000)⟩, ⟨69, true, (261433/1000000)⟩, ⟨16, true, (15249/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 82, 3, 9, 24, 54, 52], ⟨137, true, (138141/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [64, 83, 4, 10, 24, 54], ⟨379, true, (124619/1000000)⟩⟩, ⟨.polynomial 100, [43, 4, 87], ⟨14, true, (111621/200000)⟩⟩, ⟨.polynomial 89, [103, 5, 42], ⟨15, true, (60443/125000)⟩⟩, ⟨.polynomial 60, [12, 102, 8], ⟨58, true, (618131/1000000)⟩⟩, ⟨.polynomial 90, [105, 61, 8], ⟨59, true, (449697/1000000)⟩⟩, ⟨.polynomial 2, [104, 12, 22], ⟨89, true, (17937/31250)⟩⟩, ⟨.polynomial 91, [22, 55, 51], ⟨239, true, (58771/125000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (58771/125000)⟩, ⟨89, true, (17937/31250)⟩, ⟨59, true, (449697/1000000)⟩, ⟨58, true, (618131/1000000)⟩, ⟨15, true, (60443/125000)⟩, ⟨14, true, (111621/200000)⟩, ⟨379, true, (124619/1000000)⟩, ⟨137, true, (138141/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨239, true, (58771/125000)⟩, ⟨89, true, (17937/31250)⟩, ⟨59, true, (449697/1000000)⟩, ⟨58, true, (618131/1000000)⟩, ⟨15, true, (60443/125000)⟩, ⟨14, true, (111621/200000)⟩, ⟨379, true, (124619/1000000)⟩, ⟨137, true, (138141/500000)⟩, ⟨357, false, (341001/1000000)⟩, ⟨127, true, (165421/500000)⟩, ⟨579, true, (69861/500000)⟩, ⟨568, true, (127901/500000)⟩, ⟨468, true, (120767/500000)⟩, ⟨16, true, (15249/62500)⟩, ⟨56, true, (269329/1000000)⟩, ⟨578, true, (236979/1000000)⟩, ⟨478, true, (132299/500000)⟩, ⟨357, true, (271343/1000000)⟩, ⟨347, true, (292791/1000000)⟩, ⟨257, true, (65187/500000)⟩, ⟨247, true, (262377/1000000)⟩, ⟨236, true, (34373/250000)⟩, ⟨689, true, (219551/1000000)⟩, ⟨13, true, (480851/1000000)⟩, ⟨123, true, (453239/1000000)⟩, ⟨128, true, (502829/1000000)⟩, ⟨49, true, (533233/1000000)⟩, ⟨39, true, (264133/500000)⟩, ⟨279, true, (210523/1000000)⟩, ⟨479, true, (111227/1000000)⟩, ⟨268, true, (10187/100000)⟩, ⟨269, true, (51459/250000)⟩, ⟨168, true, (9017/50000)⟩, ⟨178, true, (55971/250000)⟩, ⟨389, true, (150441/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 34, 42, 45, 50, 51, 54, 56, 58, 59, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 92, [20, 9, 57], ⟨124, true, (686219/1000000)⟩⟩, ⟨.polynomial 62, [68, 31, 13], ⟨248, true, (109101/250000)⟩⟩, ⟨.polynomial 63, [22, 30, 31], ⟨249, true, (584127/1000000)⟩⟩, ⟨.polynomial 109, [22, 31, 13], ⟨259, true, (480619/1000000)⟩⟩, ⟨.polynomial 93, [34, 35, 26], ⟨289, true, (527257/1000000)⟩⟩, ⟨.polynomial 116, [23, 12, 62], ⟨134, true, (662073/1000000)⟩⟩, ⟨.polynomial 4, [24, 12, 35], ⟨349, true, (528637/1000000)⟩⟩, ⟨.polynomial 5, [24, 13, 17], ⟨359, true, (133921/250000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (133921/250000)⟩, ⟨349, true, (528637/1000000)⟩, ⟨134, true, (662073/1000000)⟩, ⟨289, true, (527257/1000000)⟩, ⟨259, true, (480619/1000000)⟩, ⟨249, true, (584127/1000000)⟩, ⟨248, true, (109101/250000)⟩, ⟨124, true, (686219/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [65, 24, 41], ⟨148, true, (290741/500000)⟩⟩, ⟨.polynomial 6, [25, 38, 63], ⟨489, true, (18753/40000)⟩⟩, ⟨.polynomial 7, [25, 20, 64], ⟨589, true, (469701/1000000)⟩⟩, ⟨.polynomial 8, [85, 81, 84, 25, 60], ⟨36, true, (21603/200000)⟩⟩, ⟨.polynomial 110, [91, 22, 84, 8, 60], ⟨257, true, (16369/125000)⟩⟩, ⟨.polynomial 67, [87, 73, 85, 78, 21], ⟨45, true, (225767/1000000)⟩⟩, ⟨.polynomial 68, [88, 24, 86, 6, 62], ⟨357, true, (272771/1000000)⟩⟩, ⟨.polynomial 69, [87, 4, 18, 25, 63], ⟨578, true, (5983/25000)⟩⟩]
def state58 : List Endpoint := [⟨578, true, (5983/25000)⟩, ⟨357, true, (272771/1000000)⟩, ⟨45, true, (225767/1000000)⟩, ⟨257, true, (16369/125000)⟩, ⟨36, true, (21603/200000)⟩, ⟨589, true, (469701/1000000)⟩, ⟨489, true, (18753/40000)⟩, ⟨148, true, (290741/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 102, [80, 5, 50, 75, 52], ⟨358, true, (100297/1000000)⟩⟩, ⟨.polynomial 111, [81, 49, 79, 8, 54], ⟨138, true, (84937/500000)⟩⟩, ⟨.polynomial 70, [82, 40, 80, 8, 55], ⟨389, true, (153497/1000000)⟩⟩, ⟨.polynomial 98, [19, 75, 85, 11, 62], ⟨139, true, (58157/250000)⟩⟩, ⟨.polynomial 71, [17, 76, 86, 78, 63], ⟨149, true, (28941/250000)⟩⟩, ⟨.polynomial 72, [87, 10, 16, 77, 64], ⟨189, true, (27653/125000)⟩⟩, ⟨.polynomial 112, [14, 76, 3, 32, 57], ⟨379, true, (31439/250000)⟩⟩, ⟨.polynomial 23, [77, 27, 1, 95, 78, 26, 71], ⟨178, true, (56601/250000)⟩⟩]
def state59 : List Endpoint := [⟨178, true, (56601/250000)⟩, ⟨379, true, (31439/250000)⟩, ⟨189, true, (27653/125000)⟩, ⟨149, true, (28941/250000)⟩, ⟨139, true, (58157/250000)⟩, ⟨389, true, (153497/1000000)⟩, ⟨138, true, (84937/500000)⟩, ⟨358, true, (100297/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [87, 22, 86, 23, 6, 91, 70], ⟨168, true, (182127/1000000)⟩⟩, ⟨.polynomial 103, [90, 102, 11, 46, 99, 92, 78], ⟨256, true, (132509/1000000)⟩⟩, ⟨.polynomial 113, [20, 103, 31, 47, 49, 93, 79], ⟨126, true, (28063/125000)⟩⟩, ⟨.polynomial 104, [20, 104, 53, 48, 54, 94, 80], ⟨269, true, (3289/15625)⟩⟩, ⟨.polynomial 29, [108, 91, 95, 51, 105, 22, 73], ⟨46, true, (187739/1000000)⟩⟩, ⟨.polynomial 75, [106, 11, 99, 53, 105, 92, 81], ⟨268, true, (103067/1000000)⟩⟩, ⟨.polynomial 99, [29, 92, 21, 51, 28, 93, 72], ⟨346, true, (28333/125000)⟩⟩, ⟨.polynomial 32, [10, 52, 97, 0, 28, 94, 75], ⟨369, true, (128653/1000000)⟩⟩]
def state60 : List Endpoint := [⟨369, true, (128653/1000000)⟩, ⟨346, true, (28333/125000)⟩, ⟨268, true, (103067/1000000)⟩, ⟨46, true, (187739/1000000)⟩, ⟨269, true, (3289/15625)⟩, ⟨126, true, (28063/125000)⟩, ⟨256, true, (132509/1000000)⟩, ⟨168, true, (182127/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [88, 50, 12, 92, 24, 89, 72], ⟨479, true, (112587/1000000)⟩⟩, ⟨.polynomial 40, [107, 88, 37, 10, 56, 43, 73], ⟨79, true, (220759/1000000)⟩⟩, ⟨.polynomial 79, [33, 88, 59, 1, 32, 89, 72], ⟨279, true, (42767/200000)⟩⟩, ⟨.polynomial 80, [21, 89, 95, 36, 107, 25, 70], ⟨47, true, (41637/200000)⟩⟩, ⟨.polynomial 42, [41, 90, 93, 37, 0, 14, 72], ⟨17, true, (26319/100000)⟩⟩, ⟨.polynomial 43, [98, 91, 94, 26, 97, 15, 73], ⟨157, true, (3293/25000)⟩⟩, ⟨.polynomial 114, [26, 9, 7], ⟨34, true, (261209/500000)⟩⟩, ⟨.polynomial 81, [113, 41, 78], ⟨39, true, (133507/250000)⟩⟩]
def state61 : List Endpoint := [⟨39, true, (133507/250000)⟩, ⟨34, true, (261209/500000)⟩, ⟨157, true, (3293/25000)⟩, ⟨17, true, (26319/100000)⟩, ⟨47, true, (41637/200000)⟩, ⟨279, true, (42767/200000)⟩, ⟨79, true, (220759/1000000)⟩, ⟨479, true, (112587/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨39, true, (133507/250000)⟩, ⟨34, true, (261209/500000)⟩, ⟨157, true, (3293/25000)⟩, ⟨17, true, (26319/100000)⟩, ⟨47, true, (41637/200000)⟩, ⟨279, true, (42767/200000)⟩, ⟨79, true, (220759/1000000)⟩, ⟨479, true, (112587/1000000)⟩, ⟨369, true, (128653/1000000)⟩, ⟨346, true, (28333/125000)⟩, ⟨268, true, (103067/1000000)⟩, ⟨46, true, (187739/1000000)⟩, ⟨269, true, (3289/15625)⟩, ⟨126, true, (28063/125000)⟩, ⟨256, true, (132509/1000000)⟩, ⟨168, true, (182127/1000000)⟩, ⟨178, true, (56601/250000)⟩, ⟨379, true, (31439/250000)⟩, ⟨189, true, (27653/125000)⟩, ⟨139, true, (58157/250000)⟩, ⟨389, true, (153497/1000000)⟩, ⟨138, true, (84937/500000)⟩, ⟨358, true, (100297/1000000)⟩, ⟨578, true, (5983/25000)⟩, ⟨357, true, (272771/1000000)⟩, ⟨45, true, (225767/1000000)⟩, ⟨257, true, (16369/125000)⟩, ⟨36, true, (21603/200000)⟩, ⟨124, true, (686219/1000000)⟩, ⟨89, true, (17937/31250)⟩, ⟨58, true, (618131/1000000)⟩, ⟨137, true, (138141/500000)⟩, ⟨127, true, (165421/500000)⟩, ⟨579, true, (69861/500000)⟩, ⟨568, true, (127901/500000)⟩, ⟨468, true, (120767/500000)⟩, ⟨16, true, (15249/62500)⟩, ⟨478, true, (132299/500000)⟩, ⟨347, true, (292791/1000000)⟩, ⟨236, true, (34373/250000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 41, 43, 47, 49, 50, 51, 52, 53, 56, 58, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 46, [4, 3, 62], ⟨14, true, (903/1600)⟩⟩, ⟨.polynomial 47, [12, 76, 36], ⟨48, true, (522273/1000000)⟩⟩, ⟨.polynomial 48, [6, 8, 9], ⟨49, true, (541531/1000000)⟩⟩, ⟨.polynomial 82, [80, 6, 5], ⟨15, true, (48791/100000)⟩⟩, ⟨.polynomial 84, [40, 79, 19], ⟨18, true, (519111/1000000)⟩⟩, ⟨.polynomial 85, [44, 77, 14], ⟨234, true, (114289/250000)⟩⟩, ⟨.polynomial 50, [78, 16, 41], ⟨248, true, (437601/1000000)⟩⟩, ⟨.polynomial 86, [33, 39, 9], ⟨125, true, (296757/500000)⟩⟩]
def state62 : List Endpoint := [⟨125, true, (296757/500000)⟩, ⟨248, true, (437601/1000000)⟩, ⟨234, true, (114289/250000)⟩, ⟨18, true, (519111/1000000)⟩, ⟨15, true, (48791/100000)⟩, ⟨49, true, (541531/1000000)⟩, ⟨48, true, (522273/1000000)⟩, ⟨14, true, (903/1600)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 105, [22, 18, 42], ⟨258, true, (245689/500000)⟩⟩, ⟨.polynomial 106, [35, 14, 42], ⟨259, true, (484509/1000000)⟩⟩, ⟨.polynomial 87, [23, 20, 25], ⟨128, true, (254849/500000)⟩⟩, ⟨.polynomial 52, [49, 28, 18], ⟨349, true, (265567/500000)⟩⟩, ⟨.polynomial 115, [36, 43, 14], ⟨135, true, (680773/1000000)⟩⟩, ⟨.polynomial 53, [37, 30, 46], ⟨359, true, (538249/1000000)⟩⟩, ⟨.polynomial 54, [76, 51, 30], ⟨148, true, (292001/500000)⟩⟩, ⟨.polynomial 56, [52, 22, 74], ⟨489, true, (94037/200000)⟩⟩]
def state63 : List Endpoint := [⟨489, true, (94037/200000)⟩, ⟨148, true, (292001/500000)⟩, ⟨359, true, (538249/1000000)⟩, ⟨135, true, (680773/1000000)⟩, ⟨349, true, (265567/500000)⟩, ⟨128, true, (254849/500000)⟩, ⟨259, true, (484509/1000000)⟩, ⟨258, true, (245689/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 107, [18, 39, 32], ⟨158, true, (149361/250000)⟩⟩, ⟨.polynomial 57, [40, 50, 76], ⟨589, true, (236021/500000)⟩⟩, ⟨.polynomial 108, [12], ⟨123, true, (114289/250000)⟩⟩, ⟨.polynomial 88, [15], ⟨13, true, (48791/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 88, 56, 47, 49, 40, 38], ⟨689, true, (27979/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [77, 56, 96, 32, 107, 15, 95], ⟨236, true, (17247/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 24, 25, 99, 107, 95, 50], ⟨247, true, (52633/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [76, 56, 29, 100, 107, 13], ⟨257, true, (65809/500000)⟩⟩]
def state64 : List Endpoint := [⟨257, true, (65809/500000)⟩, ⟨247, true, (52633/200000)⟩, ⟨236, true, (17247/125000)⟩, ⟨689, true, (27979/125000)⟩, ⟨13, true, (48791/100000)⟩, ⟨123, true, (114289/250000)⟩, ⟨589, true, (236021/500000)⟩, ⟨158, true, (149361/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [77, 57, 30, 101, 25, 94, 12], ⟨347, true, (295837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [78, 58, 31, 102, 104, 11], ⟨357, true, (27321/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [79, 59, 32, 103, 24, 90, 10], ⟨478, true, (267927/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [80, 60, 33, 104, 57, 9], ⟨578, true, (239721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [79, 37, 100, 6, 112, 107, 53], ⟨56, true, (269557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [80, 38, 101, 7, 112, 9, 28], ⟨16, true, (247191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [81, 39, 102, 8, 110, 30, 27], ⟨69, true, (52857/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [81, 99, 44, 9, 24, 100, 16], ⟨468, true, (122103/500000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (122103/500000)⟩, ⟨69, true, (52857/200000)⟩, ⟨16, true, (247191/1000000)⟩, ⟨56, true, (269557/1000000)⟩, ⟨578, true, (239721/1000000)⟩, ⟨478, true, (267927/1000000)⟩, ⟨357, true, (27321/100000)⟩, ⟨347, true, (295837/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨468, true, (122103/500000)⟩, ⟨69, true, (52857/200000)⟩, ⟨16, true, (247191/1000000)⟩, ⟨56, true, (269557/1000000)⟩, ⟨578, true, (239721/1000000)⟩, ⟨478, true, (267927/1000000)⟩, ⟨357, true, (27321/100000)⟩, ⟨347, true, (295837/1000000)⟩, ⟨257, true, (65809/500000)⟩, ⟨247, true, (52633/200000)⟩, ⟨236, true, (17247/125000)⟩, ⟨689, true, (27979/125000)⟩, ⟨13, true, (48791/100000)⟩, ⟨123, true, (114289/250000)⟩, ⟨158, true, (149361/250000)⟩, ⟨359, true, (538249/1000000)⟩, ⟨135, true, (680773/1000000)⟩, ⟨128, true, (254849/500000)⟩, ⟨258, true, (245689/500000)⟩, ⟨125, true, (296757/500000)⟩, ⟨18, true, (519111/1000000)⟩, ⟨15, true, (48791/100000)⟩, ⟨49, true, (541531/1000000)⟩, ⟨39, true, (133507/250000)⟩, ⟨157, true, (3293/25000)⟩, ⟨47, true, (41637/200000)⟩, ⟨279, true, (42767/200000)⟩, ⟨79, true, (220759/1000000)⟩, ⟨479, true, (112587/1000000)⟩, ⟨369, true, (128653/1000000)⟩, ⟨268, true, (103067/1000000)⟩, ⟨269, true, (3289/15625)⟩, ⟨126, true, (28063/125000)⟩, ⟨168, true, (182127/1000000)⟩, ⟨178, true, (56601/250000)⟩, ⟨139, true, (58157/250000)⟩, ⟨389, true, (153497/1000000)⟩, ⟨138, true, (84937/500000)⟩, ⟨358, true, (100297/1000000)⟩, ⟨137, true, (138141/500000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 21, 23, 24, 27, 28, 29, 32, 34, 36, 37, 38, 39, 40, 42, 44, 45, 47, 48, 51, 52, 53, 54, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [50, 68, 32, 10, 18, 38, 14], ⟨568, true, (259337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 63, 40, 8, 16, 64, 62], ⟨579, true, (70121/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [42, 61, 0, 6, 23, 22, 78], ⟨17, true, (263259/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [43, 62, 1, 7, 22, 20, 74], ⟨127, true, (333929/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [44, 63, 2, 8, 42, 48], ⟨357, false, (67997/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 64, 3, 9, 21, 42, 40], ⟨137, true, (280263/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [46, 65, 4, 10, 21, 42], ⟨379, true, (63159/500000)⟩⟩, ⟨.polynomial 100, [32, 4, 69], ⟨14, true, (141111/250000)⟩⟩]
def state66 : List Endpoint := [⟨14, true, (141111/250000)⟩, ⟨379, true, (63159/500000)⟩, ⟨137, true, (280263/1000000)⟩, ⟨357, false, (67997/200000)⟩, ⟨127, true, (333929/1000000)⟩, ⟨17, true, (263259/1000000)⟩, ⟨579, true, (70121/500000)⟩, ⟨568, true, (259337/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 89, [85, 5, 32], ⟨15, true, (487979/1000000)⟩⟩, ⟨.polynomial 60, [12, 84, 8], ⟨58, true, (310947/500000)⟩⟩, ⟨.polynomial 90, [87, 37, 8], ⟨59, true, (454001/1000000)⟩⟩, ⟨.polynomial 2, [86, 12, 22], ⟨89, true, (581117/1000000)⟩⟩, ⟨.polynomial 91, [22, 43, 41], ⟨239, true, (3817/8000)⟩⟩, ⟨.polynomial 92, [22, 9, 75], ⟨124, true, (345047/500000)⟩⟩, ⟨.polynomial 62, [86, 44, 14], ⟨248, true, (440273/1000000)⟩⟩, ⟨.polynomial 63, [24, 41, 43], ⟨249, true, (589587/1000000)⟩⟩]
def state67 : List Endpoint := [⟨249, true, (589587/1000000)⟩, ⟨248, true, (440273/1000000)⟩, ⟨124, true, (345047/500000)⟩, ⟨239, true, (3817/8000)⟩, ⟨89, true, (581117/1000000)⟩, ⟨59, true, (454001/1000000)⟩, ⟨58, true, (310947/500000)⟩, ⟨15, true, (487979/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 109, [24, 42, 14], ⟨259, true, (97139/200000)⟩⟩, ⟨.polynomial 93, [47, 48, 28], ⟨289, true, (107479/200000)⟩⟩, ⟨.polynomial 116, [25, 12, 80], ⟨134, true, (6691/10000)⟩⟩, ⟨.polynomial 4, [26, 12, 47], ⟨349, true, (267371/500000)⟩⟩, ⟨.polynomial 5, [26, 13, 18], ⟨359, true, (53977/100000)⟩⟩, ⟨.polynomial 94, [83, 26, 55], ⟨148, true, (587331/1000000)⟩⟩, ⟨.polynomial 6, [27, 50, 81], ⟨489, true, (236757/500000)⟩⟩, ⟨.polynomial 7, [27, 21, 82], ⟨589, true, (472963/1000000)⟩⟩]
def state68 : List Endpoint := [⟨589, true, (472963/1000000)⟩, ⟨489, true, (236757/500000)⟩, ⟨148, true, (587331/1000000)⟩, ⟨359, true, (53977/100000)⟩, ⟨349, true, (267371/500000)⟩, ⟨134, true, (6691/10000)⟩, ⟨289, true, (107479/200000)⟩, ⟨259, true, (97139/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 8, [103, 99, 102, 27, 78], ⟨36, true, (108043/1000000)⟩⟩, ⟨.polynomial 110, [109, 23, 102, 8, 78], ⟨257, true, (66001/500000)⟩⟩, ⟨.polynomial 67, [105, 91, 103, 96, 21], ⟨45, true, (226441/1000000)⟩⟩, ⟨.polynomial 68, [106, 25, 104, 6, 80], ⟨357, true, (54829/200000)⟩⟩, ⟨.polynomial 69, [105, 4, 18, 26, 81], ⟨578, true, (241441/1000000)⟩⟩, ⟨.polynomial 102, [98, 5, 65, 93, 70], ⟨358, true, (101319/1000000)⟩⟩, ⟨.polynomial 111, [99, 63, 97, 8, 72], ⟨138, true, (171577/1000000)⟩⟩, ⟨.polynomial 70, [100, 42, 98, 8, 73], ⟨389, true, (155497/1000000)⟩⟩]
def state69 : List Endpoint := [⟨389, true, (155497/1000000)⟩, ⟨138, true, (171577/1000000)⟩, ⟨358, true, (101319/1000000)⟩, ⟨578, true, (241441/1000000)⟩, ⟨357, true, (54829/200000)⟩, ⟨45, true, (226441/1000000)⟩, ⟨257, true, (66001/500000)⟩, ⟨36, true, (108043/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨389, true, (155497/1000000)⟩, ⟨138, true, (171577/1000000)⟩, ⟨358, true, (101319/1000000)⟩, ⟨578, true, (241441/1000000)⟩, ⟨357, true, (54829/200000)⟩, ⟨45, true, (226441/1000000)⟩, ⟨257, true, (66001/500000)⟩, ⟨36, true, (108043/1000000)⟩, ⟨589, true, (472963/1000000)⟩, ⟨489, true, (236757/500000)⟩, ⟨148, true, (587331/1000000)⟩, ⟨359, true, (53977/100000)⟩, ⟨349, true, (267371/500000)⟩, ⟨134, true, (6691/10000)⟩, ⟨289, true, (107479/200000)⟩, ⟨249, true, (589587/1000000)⟩, ⟨248, true, (440273/1000000)⟩, ⟨124, true, (345047/500000)⟩, ⟨239, true, (3817/8000)⟩, ⟨89, true, (581117/1000000)⟩, ⟨59, true, (454001/1000000)⟩, ⟨58, true, (310947/500000)⟩, ⟨15, true, (487979/1000000)⟩, ⟨14, true, (141111/250000)⟩, ⟨137, true, (280263/1000000)⟩, ⟨127, true, (333929/1000000)⟩, ⟨579, true, (70121/500000)⟩, ⟨568, true, (259337/1000000)⟩, ⟨468, true, (122103/500000)⟩, ⟨16, true, (247191/1000000)⟩, ⟨478, true, (267927/1000000)⟩, ⟨347, true, (295837/1000000)⟩, ⟨236, true, (17247/125000)⟩, ⟨13, true, (48791/100000)⟩, ⟨123, true, (114289/250000)⟩, ⟨128, true, (254849/500000)⟩, ⟨49, true, (541531/1000000)⟩, ⟨39, true, (133507/250000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 34, 37, 39, 42, 44, 45, 49, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 98, [18, 59, 69, 11, 46], ⟨139, true, (58727/250000)⟩⟩, ⟨.polynomial 71, [16, 60, 70, 62, 47], ⟨149, true, (116583/1000000)⟩⟩, ⟨.polynomial 72, [71, 10, 16, 61, 48], ⟨189, true, (55933/250000)⟩⟩, ⟨.polynomial 112, [14, 60, 3, 29, 41], ⟨379, true, (63531/500000)⟩⟩, ⟨.polynomial 23, [61, 26, 1, 78, 62, 25, 55], ⟨178, true, (57059/250000)⟩⟩, ⟨.polynomial 27, [71, 21, 70, 22, 6, 75, 54], ⟨168, true, (91729/500000)⟩⟩, ⟨.polynomial 103, [74, 85, 11, 38, 82, 76, 62], ⟨256, true, (132757/1000000)⟩⟩, ⟨.polynomial 113, [20, 86, 30, 39, 40, 77, 63], ⟨126, true, (45503/200000)⟩⟩]
def state70 : List Endpoint := [⟨126, true, (45503/200000)⟩, ⟨256, true, (132757/1000000)⟩, ⟨168, true, (91729/500000)⟩, ⟨178, true, (57059/250000)⟩, ⟨379, true, (63531/500000)⟩, ⟨189, true, (55933/250000)⟩, ⟨149, true, (116583/1000000)⟩, ⟨139, true, (58727/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 104, [20, 87, 44, 40, 45, 78, 64], ⟨269, true, (213571/1000000)⟩⟩, ⟨.polynomial 29, [91, 75, 79, 42, 88, 22, 57], ⟨46, true, (47431/250000)⟩⟩, ⟨.polynomial 75, [89, 11, 83, 44, 88, 76, 65], ⟨268, true, (103859/1000000)⟩⟩, ⟨.polynomial 99, [28, 76, 21, 43, 27, 77, 56], ⟨346, true, (228887/1000000)⟩⟩, ⟨.polynomial 32, [10, 44, 81, 0, 27, 78, 59], ⟨369, true, (129901/1000000)⟩⟩, ⟨.polynomial 77, [72, 44, 12, 76, 24, 73, 56], ⟨479, true, (56793/500000)⟩⟩, ⟨.polynomial 40, [90, 72, 36, 10, 47, 40, 57], ⟨79, true, (111769/500000)⟩⟩, ⟨.polynomial 79, [32, 72, 50, 1, 31, 73, 56], ⟨279, true, (43299/200000)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (43299/200000)⟩, ⟨79, true, (111769/500000)⟩, ⟨479, true, (56793/500000)⟩, ⟨369, true, (129901/1000000)⟩, ⟨346, true, (228887/1000000)⟩, ⟨268, true, (103859/1000000)⟩, ⟨46, true, (47431/250000)⟩, ⟨269, true, (213571/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 80, [21, 73, 79, 35, 90, 25, 54], ⟨47, true, (52559/250000)⟩⟩, ⟨.polynomial 42, [40, 74, 77, 36, 0, 14, 56], ⟨17, true, (10683/40000)⟩⟩, ⟨.polynomial 43, [82, 75, 78, 26, 81, 15, 57], ⟨157, true, (132653/1000000)⟩⟩, ⟨.polynomial 114, [26, 9, 7], ⟨34, true, (263327/500000)⟩⟩, ⟨.polynomial 81, [96, 40, 62], ⟨39, true, (134583/250000)⟩⟩, ⟨.polynomial 46, [4, 3, 81], ⟨14, true, (570311/1000000)⟩⟩, ⟨.polynomial 47, [12, 95, 50], ⟨48, true, (52693/100000)⟩⟩, ⟨.polynomial 48, [6, 8, 9], ⟨49, true, (3421/6250)⟩⟩]
def state72 : List Endpoint := [⟨49, true, (3421/6250)⟩, ⟨48, true, (52693/100000)⟩, ⟨14, true, (570311/1000000)⟩, ⟨39, true, (134583/250000)⟩, ⟨34, true, (263327/500000)⟩, ⟨157, true, (132653/1000000)⟩, ⟨17, true, (10683/40000)⟩, ⟨47, true, (52559/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 82, [98, 6, 5], ⟨15, true, (61591/125000)⟩⟩, ⟨.polynomial 85, [57, 95, 13], ⟨234, true, (459863/1000000)⟩⟩, ⟨.polynomial 50, [96, 15, 54], ⟨248, true, (88213/200000)⟩⟩, ⟨.polynomial 86, [33, 52, 8], ⟨125, true, (74823/125000)⟩⟩, ⟨.polynomial 105, [21, 17, 55], ⟨258, true, (495953/1000000)⟩⟩, ⟨.polynomial 106, [35, 13, 55], ⟨259, true, (488739/1000000)⟩⟩, ⟨.polynomial 87, [22, 19, 24], ⟨128, true, (32177/62500)⟩⟩, ⟨.polynomial 52, [62, 27, 17], ⟨349, true, (107297/200000)⟩⟩]
def state73 : List Endpoint := [⟨349, true, (107297/200000)⟩, ⟨128, true, (32177/62500)⟩, ⟨259, true, (488739/1000000)⟩, ⟨258, true, (495953/1000000)⟩, ⟨125, true, (74823/125000)⟩, ⟨248, true, (88213/200000)⟩, ⟨234, true, (459863/1000000)⟩, ⟨15, true, (61591/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 115, [36, 56, 13], ⟨135, true, (687061/1000000)⟩⟩, ⟨.polynomial 53, [37, 29, 59], ⟨359, true, (541449/1000000)⟩⟩, ⟨.polynomial 54, [94, 64, 29], ⟨148, true, (589163/1000000)⟩⟩, ⟨.polynomial 56, [65, 21, 92], ⟨489, true, (474513/1000000)⟩⟩, ⟨.polynomial 107, [17, 39, 31], ⟨158, true, (60233/100000)⟩⟩, ⟨.polynomial 57, [40, 63, 94], ⟨589, true, (474683/1000000)⟩⟩, ⟨.polynomial 108, [12], ⟨123, true, (459863/1000000)⟩⟩, ⟨.polynomial 88, [14], ⟨13, true, (61591/125000)⟩⟩]
def state74 : List Endpoint := [⟨13, true, (61591/125000)⟩, ⟨123, true, (459863/1000000)⟩, ⟨589, true, (474683/1000000)⟩, ⟨158, true, (60233/100000)⟩, ⟨489, true, (474513/1000000)⟩, ⟨148, true, (589163/1000000)⟩, ⟨359, true, (541449/1000000)⟩, ⟨135, true, (687061/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 106, 69, 47, 59, 40, 37], ⟨689, true, (113321/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [95, 69, 114, 31, 124, 15, 113], ⟨236, true, (13831/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [95, 23, 24, 116, 124, 113, 59], ⟨247, true, (263767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [94, 69, 28, 117, 124, 13], ⟨257, true, (132523/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [95, 70, 29, 118, 24, 112, 12], ⟨347, true, (74557/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [96, 71, 30, 119, 121, 11], ⟨357, true, (4288/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [97, 72, 31, 120, 23, 108, 10], ⟨478, true, (270281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [98, 73, 32, 121, 68, 9], ⟨578, true, (30217/125000)⟩⟩]
def state75 : List Endpoint := [⟨578, true, (30217/125000)⟩, ⟨478, true, (270281/1000000)⟩, ⟨357, true, (4288/15625)⟩, ⟨347, true, (74557/250000)⟩, ⟨257, true, (132523/1000000)⟩, ⟨247, true, (263767/1000000)⟩, ⟨236, true, (13831/100000)⟩, ⟨689, true, (113321/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨578, true, (30217/125000)⟩, ⟨478, true, (270281/1000000)⟩, ⟨357, true, (4288/15625)⟩, ⟨347, true, (74557/250000)⟩, ⟨257, true, (132523/1000000)⟩, ⟨247, true, (263767/1000000)⟩, ⟨236, true, (13831/100000)⟩, ⟨689, true, (113321/500000)⟩, ⟨13, true, (61591/125000)⟩, ⟨123, true, (459863/1000000)⟩, ⟨158, true, (60233/100000)⟩, ⟨148, true, (589163/1000000)⟩, ⟨359, true, (541449/1000000)⟩, ⟨135, true, (687061/1000000)⟩, ⟨128, true, (32177/62500)⟩, ⟨258, true, (495953/1000000)⟩, ⟨125, true, (74823/125000)⟩, ⟨248, true, (88213/200000)⟩, ⟨15, true, (61591/125000)⟩, ⟨49, true, (3421/6250)⟩, ⟨14, true, (570311/1000000)⟩, ⟨39, true, (134583/250000)⟩, ⟨279, true, (43299/200000)⟩, ⟨79, true, (111769/500000)⟩, ⟨479, true, (56793/500000)⟩, ⟨369, true, (129901/1000000)⟩, ⟨346, true, (228887/1000000)⟩, ⟨268, true, (103859/1000000)⟩, ⟨269, true, (213571/1000000)⟩, ⟨126, true, (45503/200000)⟩, ⟨168, true, (91729/500000)⟩, ⟨178, true, (57059/250000)⟩, ⟨139, true, (58727/250000)⟩, ⟨389, true, (155497/1000000)⟩, ⟨138, true, (171577/1000000)⟩, ⟨358, true, (101319/1000000)⟩, ⟨45, true, (226441/1000000)⟩, ⟨137, true, (280263/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 21, 23, 24, 26, 27, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 47, 48, 49, 50, 53, 72, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 26, 70, 6, 81, 76, 36], ⟨56, true, (269717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 27, 71, 7, 81, 9, 21], ⟨16, true, (249353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [51, 28, 72, 8, 79, 23, 21], ⟨69, true, (33291/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 69, 32, 9, 20, 70, 14], ⟨468, true, (30753/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 70, 33, 10, 19, 39, 14], ⟨568, true, (261921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 65, 42, 8, 17, 66, 64], ⟨579, true, (70291/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [44, 63, 0, 6, 22, 20, 75], ⟨127, true, (84057/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [45, 64, 1, 7, 42, 49], ⟨357, false, (339299/1000000)⟩⟩]
def state76 : List Endpoint := [⟨357, false, (339299/1000000)⟩, ⟨127, true, (84057/250000)⟩, ⟨579, true, (70291/500000)⟩, ⟨568, true, (261921/1000000)⟩, ⟨468, true, (30753/125000)⟩, ⟨69, true, (33291/125000)⟩, ⟨16, true, (249353/1000000)⟩, ⟨56, true, (269717/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 65, 2, 8, 21, 42, 40], ⟨137, true, (70797/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [47, 66, 3, 9, 21, 42], ⟨379, true, (127431/1000000)⟩⟩, ⟨.polynomial 60, [9, 83, 5], ⟨58, true, (312319/500000)⟩⟩, ⟨.polynomial 90, [85, 34, 5], ⟨59, true, (2857/6250)⟩⟩, ⟨.polynomial 2, [85, 9, 19], ⟨89, true, (58597/100000)⟩⟩, ⟨.polynomial 91, [19, 41, 38], ⟨239, true, (240891/500000)⟩⟩, ⟨.polynomial 92, [19, 7, 74], ⟨124, true, (138599/200000)⟩⟩, ⟨.polynomial 62, [85, 42, 11], ⟨248, true, (442883/1000000)⟩⟩]
def state77 : List Endpoint := [⟨248, true, (442883/1000000)⟩, ⟨124, true, (138599/200000)⟩, ⟨239, true, (240891/500000)⟩, ⟨89, true, (58597/100000)⟩, ⟨59, true, (2857/6250)⟩, ⟨58, true, (312319/500000)⟩, ⟨379, true, (127431/1000000)⟩, ⟨137, true, (70797/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 63, [21, 38, 40], ⟨249, true, (74231/125000)⟩⟩, ⟨.polynomial 109, [21, 39, 11], ⟨259, true, (306/625)⟩⟩, ⟨.polynomial 93, [45, 46, 25], ⟨289, true, (68009/125000)⟩⟩, ⟨.polynomial 116, [22, 10, 79], ⟨134, true, (42151/62500)⟩⟩, ⟨.polynomial 4, [23, 10, 44], ⟨349, true, (107849/200000)⟩⟩, ⟨.polynomial 5, [23, 11, 15], ⟨359, true, (108489/200000)⟩⟩, ⟨.polynomial 94, [82, 23, 53], ⟨148, true, (591517/1000000)⟩⟩, ⟨.polynomial 6, [24, 47, 80], ⟨489, true, (476867/1000000)⟩⟩]
def state78 : List Endpoint := [⟨489, true, (476867/1000000)⟩, ⟨148, true, (591517/1000000)⟩, ⟨359, true, (108489/200000)⟩, ⟨349, true, (107849/200000)⟩, ⟨134, true, (42151/62500)⟩, ⟨289, true, (68009/125000)⟩, ⟨259, true, (306/625)⟩, ⟨249, true, (74231/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 7, [24, 18, 81], ⟨589, true, (237659/500000)⟩⟩, ⟨.polynomial 8, [101, 98, 100, 24, 77], ⟨36, true, (108063/1000000)⟩⟩, ⟨.polynomial 110, [107, 20, 100, 8, 77], ⟨257, true, (132789/1000000)⟩⟩, ⟨.polynomial 67, [103, 90, 101, 95, 19], ⟨45, true, (226899/1000000)⟩⟩, ⟨.polynomial 68, [104, 22, 102, 6, 79], ⟨357, true, (275043/1000000)⟩⟩, ⟨.polynomial 69, [103, 4, 18, 23, 80], ⟨578, true, (242943/1000000)⟩⟩, ⟨.polynomial 102, [97, 5, 63, 92, 69], ⟨358, true, (102023/1000000)⟩⟩, ⟨.polynomial 111, [98, 61, 96, 8, 71], ⟨138, true, (172807/1000000)⟩⟩]
def state79 : List Endpoint := [⟨138, true, (172807/1000000)⟩, ⟨358, true, (102023/1000000)⟩, ⟨578, true, (242943/1000000)⟩, ⟨357, true, (275043/1000000)⟩, ⟨45, true, (226899/1000000)⟩, ⟨257, true, (132789/1000000)⟩, ⟨36, true, (108063/1000000)⟩, ⟨589, true, (237659/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨138, true, (172807/1000000)⟩, ⟨358, true, (102023/1000000)⟩, ⟨578, true, (242943/1000000)⟩, ⟨357, true, (275043/1000000)⟩, ⟨45, true, (226899/1000000)⟩, ⟨257, true, (132789/1000000)⟩, ⟨36, true, (108063/1000000)⟩, ⟨589, true, (237659/500000)⟩, ⟨489, true, (476867/1000000)⟩, ⟨148, true, (591517/1000000)⟩, ⟨359, true, (108489/200000)⟩, ⟨349, true, (107849/200000)⟩, ⟨134, true, (42151/62500)⟩, ⟨289, true, (68009/125000)⟩, ⟨249, true, (74231/125000)⟩, ⟨248, true, (442883/1000000)⟩, ⟨124, true, (138599/200000)⟩, ⟨239, true, (240891/500000)⟩, ⟨89, true, (58597/100000)⟩, ⟨59, true, (2857/6250)⟩, ⟨58, true, (312319/500000)⟩, ⟨137, true, (70797/250000)⟩, ⟨127, true, (84057/250000)⟩, ⟨579, true, (70291/500000)⟩, ⟨568, true, (261921/1000000)⟩, ⟨468, true, (30753/125000)⟩, ⟨16, true, (249353/1000000)⟩, ⟨478, true, (270281/1000000)⟩, ⟨347, true, (74557/250000)⟩, ⟨236, true, (13831/100000)⟩, ⟨689, true, (113321/500000)⟩, ⟨13, true, (61591/125000)⟩, ⟨123, true, (459863/1000000)⟩, ⟨128, true, (32177/62500)⟩, ⟨15, true, (61591/125000)⟩, ⟨49, true, (3421/6250)⟩, ⟨14, true, (570311/1000000)⟩, ⟨39, true, (134583/250000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 33, 35, 38, 39, 40, 41, 46, 50, 51, 52, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 70, [67, 30, 65, 8, 40], ⟨389, true, (156871/1000000)⟩⟩, ⟨.polynomial 98, [18, 60, 70, 11, 47], ⟨139, true, (3694/15625)⟩⟩, ⟨.polynomial 71, [16, 61, 71, 63, 48], ⟨149, true, (58611/500000)⟩⟩, ⟨.polynomial 72, [72, 10, 16, 62, 49], ⟨189, true, (225447/1000000)⟩⟩, ⟨.polynomial 112, [14, 61, 3, 27, 42], ⟨379, true, (1999/15625)⟩⟩, ⟨.polynomial 23, [62, 39, 1, 79, 63, 25, 56], ⟨178, true, (57453/250000)⟩⟩, ⟨.polynomial 27, [72, 21, 71, 22, 6, 76, 55], ⟨168, true, (23051/125000)⟩⟩, ⟨.polynomial 103, [75, 86, 11, 36, 83, 77, 63], ⟨256, true, (132927/1000000)⟩⟩]
def state80 : List Endpoint := [⟨256, true, (132927/1000000)⟩, ⟨168, true, (23051/125000)⟩, ⟨178, true, (57453/250000)⟩, ⟨379, true, (1999/15625)⟩, ⟨189, true, (225447/1000000)⟩, ⟨149, true, (58611/500000)⟩, ⟨139, true, (3694/15625)⟩, ⟨389, true, (156871/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 113, [20, 87, 44, 37, 39, 78, 64], ⟨126, true, (114949/500000)⟩⟩, ⟨.polynomial 104, [20, 88, 44, 38, 46, 79, 65], ⟨269, true, (107893/500000)⟩⟩, ⟨.polynomial 29, [92, 76, 80, 41, 89, 22, 58], ⟨46, true, (11947/62500)⟩⟩, ⟨.polynomial 75, [90, 11, 84, 43, 89, 77, 66], ⟨268, true, (104413/1000000)⟩⟩, ⟨.polynomial 99, [28, 77, 21, 41, 27, 78, 57], ⟨346, true, (230471/1000000)⟩⟩, ⟨.polynomial 32, [10, 42, 82, 0, 27, 79, 60], ⟨369, true, (65419/500000)⟩⟩, ⟨.polynomial 77, [73, 42, 12, 77, 24, 74, 57], ⟨479, true, (28571/250000)⟩⟩, ⟨.polynomial 40, [91, 73, 49, 10, 46, 38, 58], ⟨79, true, (225679/1000000)⟩⟩]
def state81 : List Endpoint := [⟨79, true, (225679/1000000)⟩, ⟨479, true, (28571/250000)⟩, ⟨369, true, (65419/500000)⟩, ⟨346, true, (230471/1000000)⟩, ⟨268, true, (104413/1000000)⟩, ⟨46, true, (11947/62500)⟩, ⟨269, true, (107893/500000)⟩, ⟨126, true, (114949/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 79, [32, 73, 49, 1, 31, 74, 57], ⟨279, true, (54607/250000)⟩⟩, ⟨.polynomial 80, [21, 74, 80, 35, 91, 25, 55], ⟨47, true, (105829/500000)⟩⟩, ⟨.polynomial 42, [54, 75, 78, 36, 0, 14, 57], ⟨17, true, (269993/1000000)⟩⟩, ⟨.polynomial 43, [83, 76, 79, 26, 82, 15, 58], ⟨157, true, (2083/15625)⟩⟩, ⟨.polynomial 114, [26, 9, 7], ⟨34, true, (264843/500000)⟩⟩, ⟨.polynomial 81, [97, 40, 63], ⟨39, true, (541451/1000000)⟩⟩, ⟨.polynomial 46, [4, 3, 82], ⟨14, true, (574651/1000000)⟩⟩, ⟨.polynomial 47, [12, 96, 48], ⟨48, true, (8284/15625)⟩⟩]
def state82 : List Endpoint := [⟨48, true, (8284/15625)⟩, ⟨14, true, (574651/1000000)⟩, ⟨39, true, (541451/1000000)⟩, ⟨34, true, (264843/500000)⟩, ⟨157, true, (2083/15625)⟩, ⟨17, true, (269993/1000000)⟩, ⟨47, true, (105829/500000)⟩, ⟨279, true, (54607/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 48, [6, 8, 9], ⟨49, true, (551621/1000000)⟩⟩, ⟨.polynomial 82, [99, 6, 5], ⟨15, true, (99261/200000)⟩⟩, ⟨.polynomial 85, [55, 96, 13], ⟨234, true, (461781/1000000)⟩⟩, ⟨.polynomial 50, [97, 15, 52], ⟨248, true, (443437/1000000)⟩⟩, ⟨.polynomial 86, [33, 50, 8], ⟨125, true, (602329/1000000)⟩⟩, ⟨.polynomial 105, [21, 17, 53], ⟨258, true, (499261/1000000)⟩⟩, ⟨.polynomial 106, [35, 13, 53], ⟨259, true, (491799/1000000)⟩⟩, ⟨.polynomial 87, [22, 19, 24], ⟨128, true, (518719/1000000)⟩⟩]
def state83 : List Endpoint := [⟨128, true, (518719/1000000)⟩, ⟨259, true, (491799/1000000)⟩, ⟨258, true, (499261/1000000)⟩, ⟨125, true, (602329/1000000)⟩, ⟨248, true, (443437/1000000)⟩, ⟨234, true, (461781/1000000)⟩, ⟨15, true, (99261/200000)⟩, ⟨49, true, (551621/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 52, [60, 27, 17], ⟨349, true, (16889/31250)⟩⟩, ⟨.polynomial 115, [36, 54, 13], ⟨135, true, (691543/1000000)⟩⟩, ⟨.polynomial 53, [37, 29, 57], ⟨359, true, (543561/1000000)⟩⟩, ⟨.polynomial 54, [95, 62, 29], ⟨148, true, (593093/1000000)⟩⟩, ⟨.polynomial 56, [63, 21, 93], ⟨489, true, (95513/200000)⟩⟩, ⟨.polynomial 107, [17, 39, 31], ⟨158, true, (606067/1000000)⟩⟩, ⟨.polynomial 57, [40, 61, 95], ⟨589, true, (19061/40000)⟩⟩, ⟨.polynomial 108, [12], ⟨123, true, (461781/1000000)⟩⟩]
def state84 : List Endpoint := [⟨123, true, (461781/1000000)⟩, ⟨589, true, (19061/40000)⟩, ⟨158, true, (606067/1000000)⟩, ⟨489, true, (95513/200000)⟩, ⟨148, true, (593093/1000000)⟩, ⟨359, true, (543561/1000000)⟩, ⟨135, true, (691543/1000000)⟩, ⟨349, true, (16889/31250)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨123, true, (461781/1000000)⟩, ⟨589, true, (19061/40000)⟩, ⟨158, true, (606067/1000000)⟩, ⟨489, true, (95513/200000)⟩, ⟨148, true, (593093/1000000)⟩, ⟨359, true, (543561/1000000)⟩, ⟨135, true, (691543/1000000)⟩, ⟨349, true, (16889/31250)⟩, ⟨128, true, (518719/1000000)⟩, ⟨259, true, (491799/1000000)⟩, ⟨258, true, (499261/1000000)⟩, ⟨125, true, (602329/1000000)⟩, ⟨248, true, (443437/1000000)⟩, ⟨234, true, (461781/1000000)⟩, ⟨15, true, (99261/200000)⟩, ⟨49, true, (551621/1000000)⟩, ⟨48, true, (8284/15625)⟩, ⟨14, true, (574651/1000000)⟩, ⟨39, true, (541451/1000000)⟩, ⟨34, true, (264843/500000)⟩, ⟨157, true, (2083/15625)⟩, ⟨17, true, (269993/1000000)⟩, ⟨279, true, (54607/250000)⟩, ⟨79, true, (225679/1000000)⟩, ⟨479, true, (28571/250000)⟩, ⟨369, true, (65419/500000)⟩, ⟨346, true, (230471/1000000)⟩, ⟨268, true, (104413/1000000)⟩, ⟨46, true, (11947/62500)⟩, ⟨269, true, (107893/500000)⟩, ⟨126, true, (114949/500000)⟩, ⟨168, true, (23051/125000)⟩, ⟨178, true, (57453/250000)⟩, ⟨189, true, (225447/1000000)⟩, ⟨139, true, (3694/15625)⟩, ⟨389, true, (156871/1000000)⟩, ⟨138, true, (172807/1000000)⟩, ⟨358, true, (102023/1000000)⟩, ⟨45, true, (226899/1000000)⟩, ⟨36, true, (108063/1000000)⟩, ⟨124, true, (138599/200000)⟩, ⟨89, true, (58597/100000)⟩, ⟨58, true, (312319/500000)⟩, ⟨137, true, (70797/250000)⟩, ⟨579, true, (70291/500000)⟩, ⟨468, true, (30753/125000)⟩, ⟨16, true, (249353/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 38, 39, 40, 41, 44, 46, 56, 58, 60, 61, 63, 65, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 88, [14], ⟨13, true, (99261/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [65, 75, 47, 40, 42, 36, 34], ⟨689, true, (57141/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [65, 47, 83, 30, 93, 15, 82], ⟨236, true, (138547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 23, 24, 85, 93, 82, 43], ⟨247, true, (264217/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [64, 48, 27, 86, 93, 13], ⟨257, true, (26633/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [65, 49, 28, 87, 24, 81, 12], ⟨347, true, (299943/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [66, 50, 29, 88, 90, 11], ⟨357, true, (137617/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [67, 51, 30, 89, 23, 78, 10], ⟨478, true, (135957/500000)⟩⟩]
def state85 : List Endpoint := [⟨478, true, (135957/500000)⟩, ⟨357, true, (137617/500000)⟩, ⟨347, true, (299943/1000000)⟩, ⟨257, true, (26633/200000)⟩, ⟨247, true, (264217/1000000)⟩, ⟨236, true, (138547/1000000)⟩, ⟨689, true, (57141/250000)⟩, ⟨13, true, (99261/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [68, 52, 31, 90, 50, 9], ⟨578, true, (4863/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 35, 87, 6, 98, 93, 47], ⟨56, true, (134913/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 36, 88, 7, 98, 9, 27], ⟨16, true, (250939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [69, 37, 89, 8, 96, 29, 26], ⟨69, true, (267817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [69, 86, 42, 9, 24, 87, 16], ⟨468, true, (247361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 87, 43, 10, 23, 50, 15], ⟨568, true, (4122/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 83, 57, 8, 19, 84, 82], ⟨579, true, (70403/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [62, 81, 0, 6, 26, 23, 92], ⟨127, true, (168969/500000)⟩⟩]
def state86 : List Endpoint := [⟨127, true, (168969/500000)⟩, ⟨579, true, (70403/500000)⟩, ⟨568, true, (4122/15625)⟩, ⟨468, true, (247361/1000000)⟩, ⟨69, true, (267817/1000000)⟩, ⟨16, true, (250939/1000000)⟩, ⟨56, true, (134913/500000)⟩, ⟨578, true, (4863/20000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [63, 82, 1, 7, 53, 67], ⟨357, false, (338839/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 83, 2, 8, 23, 53, 51], ⟨137, true, (285229/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [65, 84, 3, 9, 23, 53], ⟨379, true, (128181/1000000)⟩⟩, ⟨.polynomial 60, [9, 100, 5], ⟨58, true, (313317/500000)⟩⟩, ⟨.polynomial 90, [102, 43, 5], ⟨59, true, (91897/200000)⟩⟩, ⟨.polynomial 2, [102, 9, 19], ⟨89, true, (589381/1000000)⟩⟩, ⟨.polynomial 91, [19, 51, 47], ⟨239, true, (485171/1000000)⟩⟩, ⟨.polynomial 92, [19, 7, 92], ⟨124, true, (139031/200000)⟩⟩]
def state87 : List Endpoint := [⟨124, true, (139031/200000)⟩, ⟨239, true, (485171/1000000)⟩, ⟨89, true, (589381/1000000)⟩, ⟨59, true, (91897/200000)⟩, ⟨58, true, (313317/500000)⟩, ⟨379, true, (128181/1000000)⟩, ⟨137, true, (285229/1000000)⟩, ⟨357, false, (338839/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨124, true, (139031/200000)⟩, ⟨239, true, (485171/1000000)⟩, ⟨89, true, (589381/1000000)⟩, ⟨59, true, (91897/200000)⟩, ⟨58, true, (313317/500000)⟩, ⟨379, true, (128181/1000000)⟩, ⟨137, true, (285229/1000000)⟩, ⟨357, false, (338839/1000000)⟩, ⟨127, true, (168969/500000)⟩, ⟨579, true, (70403/500000)⟩, ⟨568, true, (4122/15625)⟩, ⟨468, true, (247361/1000000)⟩, ⟨16, true, (250939/1000000)⟩, ⟨56, true, (134913/500000)⟩, ⟨578, true, (4863/20000)⟩, ⟨478, true, (135957/500000)⟩, ⟨357, true, (137617/500000)⟩, ⟨347, true, (299943/1000000)⟩, ⟨257, true, (26633/200000)⟩, ⟨247, true, (264217/1000000)⟩, ⟨236, true, (138547/1000000)⟩, ⟨689, true, (57141/250000)⟩, ⟨13, true, (99261/200000)⟩, ⟨123, true, (461781/1000000)⟩, ⟨128, true, (518719/1000000)⟩, ⟨15, true, (99261/200000)⟩, ⟨49, true, (551621/1000000)⟩, ⟨14, true, (574651/1000000)⟩, ⟨39, true, (541451/1000000)⟩, ⟨279, true, (54607/250000)⟩, ⟨479, true, (28571/250000)⟩, ⟨268, true, (104413/1000000)⟩, ⟨269, true, (107893/500000)⟩, ⟨168, true, (23051/125000)⟩, ⟨178, true, (57453/250000)⟩, ⟨389, true, (156871/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 38, 39, 41, 42, 46, 48, 51, 53, 55, 56, 59, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 62, [66, 31, 11], ⟨248, true, (222387/500000)⟩⟩, ⟨.polynomial 63, [20, 30, 31], ⟨249, true, (596929/1000000)⟩⟩, ⟨.polynomial 109, [20, 31, 11], ⟨259, true, (492399/1000000)⟩⟩, ⟨.polynomial 93, [34, 35, 24], ⟨289, true, (548763/1000000)⟩⟩, ⟨.polynomial 116, [21, 10, 61], ⟨134, true, (169543/250000)⟩⟩, ⟨.polynomial 4, [22, 10, 35], ⟨349, true, (67801/125000)⟩⟩, ⟨.polynomial 5, [22, 11, 15], ⟨359, true, (544221/1000000)⟩⟩, ⟨.polynomial 94, [64, 22, 41], ⟨148, true, (297363/500000)⟩⟩]
def state88 : List Endpoint := [⟨148, true, (297363/500000)⟩, ⟨359, true, (544221/1000000)⟩, ⟨349, true, (67801/125000)⟩, ⟨134, true, (169543/250000)⟩, ⟨289, true, (548763/1000000)⟩, ⟨259, true, (492399/1000000)⟩, ⟨249, true, (596929/1000000)⟩, ⟨248, true, (222387/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 6, [23, 38, 62], ⟨489, true, (239599/500000)⟩⟩, ⟨.polynomial 7, [23, 18, 63], ⟨589, true, (119239/250000)⟩⟩, ⟨.polynomial 8, [82, 79, 81, 23, 59], ⟨36, true, (27019/250000)⟩⟩, ⟨.polynomial 110, [88, 20, 81, 8, 59], ⟨257, true, (66673/500000)⟩⟩, ⟨.polynomial 67, [84, 72, 82, 76, 19], ⟨45, true, (227207/1000000)⟩⟩, ⟨.polynomial 68, [85, 22, 83, 6, 61], ⟨357, true, (275637/1000000)⟩⟩, ⟨.polynomial 117, [1, 70, 39, 72, 62], ⟨145, true, (123823/1000000)⟩⟩, ⟨.polynomial 69, [85, 5, 19, 24, 63], ⟨578, true, (121999/500000)⟩⟩]
def state89 : List Endpoint := [⟨578, true, (121999/500000)⟩, ⟨145, true, (123823/1000000)⟩, ⟨357, true, (275637/1000000)⟩, ⟨45, true, (227207/1000000)⟩, ⟨257, true, (66673/500000)⟩, ⟨36, true, (27019/250000)⟩, ⟨589, true, (119239/250000)⟩, ⟨489, true, (239599/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 102, [79, 6, 51, 75, 53], ⟨358, true, (102511/1000000)⟩⟩, ⟨.polynomial 111, [80, 50, 78, 9, 55], ⟨138, true, (34747/200000)⟩⟩, ⟨.polynomial 70, [81, 39, 79, 9, 56], ⟨389, true, (7891/50000)⟩⟩, ⟨.polynomial 98, [20, 75, 84, 12, 62], ⟨139, true, (237461/1000000)⟩⟩, ⟨.polynomial 71, [18, 76, 85, 78, 63], ⟨149, true, (29421/250000)⟩⟩, ⟨.polynomial 72, [86, 11, 17, 77, 64], ⟨189, true, (113323/500000)⟩⟩, ⟨.polynomial 112, [15, 76, 3, 31, 58], ⟨379, true, (5141/40000)⟩⟩, ⟨.polynomial 23, [77, 48, 1, 93, 78, 27, 71], ⟨178, true, (230971/1000000)⟩⟩]
def state90 : List Endpoint := [⟨178, true, (230971/1000000)⟩, ⟨379, true, (5141/40000)⟩, ⟨189, true, (113323/500000)⟩, ⟨149, true, (29421/250000)⟩, ⟨139, true, (237461/1000000)⟩, ⟨389, true, (7891/50000)⟩, ⟨138, true, (34747/200000)⟩, ⟨358, true, (102511/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 27, [86, 23, 85, 24, 6, 90, 70], ⟨168, true, (18511/100000)⟩⟩, ⟨.polynomial 103, [89, 100, 12, 45, 97, 91, 78], ⟨256, true, (66523/500000)⟩⟩, ⟨.polynomial 113, [21, 101, 53, 46, 48, 92, 79], ⟨126, true, (231637/1000000)⟩⟩, ⟨.polynomial 104, [21, 102, 53, 47, 55, 93, 80], ⟨269, true, (108693/500000)⟩⟩, ⟨.polynomial 29, [106, 90, 94, 50, 103, 23, 73], ⟨46, true, (38437/200000)⟩⟩, ⟨.polynomial 75, [104, 11, 98, 52, 103, 91, 81], ⟨268, true, (52407/500000)⟩⟩, ⟨.polynomial 99, [30, 91, 22, 50, 29, 92, 72], ⟨346, true, (231653/1000000)⟩⟩, ⟨.polynomial 32, [10, 51, 96, 0, 29, 93, 75], ⟨369, true, (131523/1000000)⟩⟩]
def state91 : List Endpoint := [⟨369, true, (131523/1000000)⟩, ⟨346, true, (231653/1000000)⟩, ⟨268, true, (52407/500000)⟩, ⟨46, true, (38437/200000)⟩, ⟨269, true, (108693/500000)⟩, ⟨126, true, (231637/1000000)⟩, ⟨256, true, (66523/500000)⟩, ⟨168, true, (18511/100000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 77, [88, 49, 12, 92, 25, 89, 73], ⟨479, true, (22953/200000)⟩⟩, ⟨.polynomial 40, [105, 88, 58, 10, 55, 42, 74], ⟨79, true, (56809/250000)⟩⟩, ⟨.polynomial 79, [34, 88, 58, 1, 33, 89, 73], ⟨279, true, (219849/1000000)⟩⟩, ⟨.polynomial 80, [22, 89, 95, 37, 105, 26, 71], ⟨47, true, (4253/20000)⟩⟩, ⟨.polynomial 42, [63, 90, 93, 38, 0, 14, 73], ⟨17, true, (272079/1000000)⟩⟩, ⟨.polynomial 43, [22, 91, 94, 27, 97, 15, 74], ⟨157, true, (66911/500000)⟩⟩, ⟨.polynomial 114, [27, 9, 7], ⟨34, true, (265957/500000)⟩⟩, ⟨.polynomial 81, [111, 42, 79], ⟨39, true, (67977/125000)⟩⟩]
def state92 : List Endpoint := [⟨39, true, (67977/125000)⟩, ⟨34, true, (265957/500000)⟩, ⟨157, true, (66911/500000)⟩, ⟨17, true, (272079/1000000)⟩, ⟨47, true, (4253/20000)⟩, ⟨279, true, (219849/1000000)⟩, ⟨79, true, (56809/250000)⟩, ⟨479, true, (22953/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨39, true, (67977/125000)⟩, ⟨34, true, (265957/500000)⟩, ⟨157, true, (66911/500000)⟩, ⟨17, true, (272079/1000000)⟩, ⟨47, true, (4253/20000)⟩, ⟨279, true, (219849/1000000)⟩, ⟨79, true, (56809/250000)⟩, ⟨479, true, (22953/200000)⟩, ⟨369, true, (131523/1000000)⟩, ⟨346, true, (231653/1000000)⟩, ⟨268, true, (52407/500000)⟩, ⟨46, true, (38437/200000)⟩, ⟨269, true, (108693/500000)⟩, ⟨126, true, (231637/1000000)⟩, ⟨256, true, (66523/500000)⟩, ⟨168, true, (18511/100000)⟩, ⟨178, true, (230971/1000000)⟩, ⟨379, true, (5141/40000)⟩, ⟨189, true, (113323/500000)⟩, ⟨139, true, (237461/1000000)⟩, ⟨389, true, (7891/50000)⟩, ⟨138, true, (34747/200000)⟩, ⟨358, true, (102511/1000000)⟩, ⟨578, true, (121999/500000)⟩, ⟨145, true, (123823/1000000)⟩, ⟨357, true, (275637/1000000)⟩, ⟨45, true, (227207/1000000)⟩, ⟨257, true, (66673/500000)⟩, ⟨36, true, (27019/250000)⟩, ⟨124, true, (139031/200000)⟩, ⟨89, true, (589381/1000000)⟩, ⟨58, true, (313317/500000)⟩, ⟨137, true, (285229/1000000)⟩, ⟨127, true, (168969/500000)⟩, ⟨579, true, (70403/500000)⟩, ⟨568, true, (4122/15625)⟩, ⟨468, true, (247361/1000000)⟩, ⟨16, true, (250939/1000000)⟩, ⟨478, true, (135957/500000)⟩, ⟨347, true, (299943/1000000)⟩, ⟨236, true, (138547/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨29, true, (7348827791/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 40, 42, 44, 46, 48, 49, 50, 51, 52, 55, 57, 60, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 46, [4, 3, 59], ⟨14, true, (577729/1000000)⟩⟩, ⟨.polynomial 47, [12, 72, 37], ⟨48, true, (266273/500000)⟩⟩, ⟨.polynomial 48, [6, 8, 9], ⟨49, true, (554651/1000000)⟩⟩, ⟨.polynomial 82, [75, 6, 5], ⟨15, true, (498901/1000000)⟩⟩, ⟨.polynomial 85, [44, 72, 13], ⟨234, true, (579/1250)⟩⟩, ⟨.polynomial 50, [73, 15, 41], ⟨248, true, (17807/40000)⟩⟩, ⟨.polynomial 86, [33, 39, 8], ⟨125, true, (302553/500000)⟩⟩, ⟨.polynomial 105, [21, 17, 42], ⟨258, true, (125417/250000)⟩⟩]
def state93 : List Endpoint := [⟨258, true, (125417/250000)⟩, ⟨125, true, (302553/500000)⟩, ⟨248, true, (17807/40000)⟩, ⟨234, true, (579/1250)⟩, ⟨15, true, (498901/1000000)⟩, ⟨49, true, (554651/1000000)⟩, ⟨48, true, (266273/500000)⟩, ⟨14, true, (577729/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 87, [21, 18, 23], ⟨128, true, (521561/1000000)⟩⟩, ⟨.polynomial 52, [48, 26, 16], ⟨349, true, (543233/1000000)⟩⟩, ⟨.polynomial 115, [35, 42, 12], ⟨135, true, (21709/31250)⟩⟩, ⟨.polynomial 53, [36, 28, 45], ⟨359, true, (68121/125000)⟩⟩, ⟨.polynomial 54, [71, 50, 28], ⟨148, true, (119177/200000)⟩⟩, ⟨.polynomial 56, [51, 20, 69], ⟨489, true, (479679/1000000)⟩⟩, ⟨.polynomial 107, [16, 37, 30], ⟨158, true, (608791/1000000)⟩⟩, ⟨.polynomial 57, [38, 49, 71], ⟨589, true, (119451/250000)⟩⟩]
def state94 : List Endpoint := [⟨589, true, (119451/250000)⟩, ⟨158, true, (608791/1000000)⟩, ⟨489, true, (479679/1000000)⟩, ⟨148, true, (119177/200000)⟩, ⟨359, true, (68121/125000)⟩, ⟨135, true, (21709/31250)⟩, ⟨349, true, (543233/1000000)⟩, ⟨128, true, (521561/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 88, [12], ⟨13, true, (498901/1000000)⟩⟩, ⟨.polynomial 118, [41], ⟨134, false, (876177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 82, 55, 46, 48, 38, 36], ⟨689, true, (114951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 55, 90, 30, 99, 14, 89], ⟨236, true, (69361/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 22, 23, 92, 99, 89, 49], ⟨247, true, (33069/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [72, 55, 27, 93, 22, 87, 11], ⟨347, true, (75291/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [73, 56, 28, 94, 96, 10], ⟨357, true, (55153/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [74, 57, 29, 95, 21, 84, 9], ⟨478, true, (273071/1000000)⟩⟩]
def state95 : List Endpoint := [⟨478, true, (273071/1000000)⟩, ⟨357, true, (55153/200000)⟩, ⟨347, true, (75291/250000)⟩, ⟨247, true, (33069/125000)⟩, ⟨236, true, (69361/500000)⟩, ⟨689, true, (114951/500000)⟩, ⟨134, false, (876177/1000000)⟩, ⟨13, true, (498901/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [75, 58, 30, 96, 55, 8], ⟨578, true, (15259/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 34, 93, 5, 103, 99, 51], ⟨56, true, (269901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [75, 35, 94, 6, 103, 9, 25], ⟨16, true, (3151/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [76, 36, 95, 7, 102, 27, 24], ⟨69, true, (134451/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [76, 92, 41, 8, 22, 93, 15], ⟨468, true, (9933/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [77, 93, 42, 9, 21, 51, 14], ⟨568, true, (26517/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [12, 89, 62, 8, 18, 90, 88], ⟨579, true, (140973/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [72, 87, 0, 6, 24, 22, 98], ⟨127, true, (169599/500000)⟩⟩]
def state96 : List Endpoint := [⟨127, true, (169599/500000)⟩, ⟨579, true, (140973/1000000)⟩, ⟨568, true, (26517/100000)⟩, ⟨468, true, (9933/40000)⟩, ⟨69, true, (134451/500000)⟩, ⟨16, true, (3151/12500)⟩, ⟨56, true, (269901/1000000)⟩, ⟨578, true, (15259/62500)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨127, true, (169599/500000)⟩, ⟨579, true, (140973/1000000)⟩, ⟨568, true, (26517/100000)⟩, ⟨468, true, (9933/40000)⟩, ⟨69, true, (134451/500000)⟩, ⟨16, true, (3151/12500)⟩, ⟨56, true, (269901/1000000)⟩, ⟨578, true, (15259/62500)⟩, ⟨478, true, (273071/1000000)⟩, ⟨357, true, (55153/200000)⟩, ⟨347, true, (75291/250000)⟩, ⟨247, true, (33069/125000)⟩, ⟨236, true, (69361/500000)⟩, ⟨689, true, (114951/500000)⟩, ⟨13, true, (498901/1000000)⟩, ⟨359, true, (68121/125000)⟩, ⟨135, true, (21709/31250)⟩, ⟨15, true, (498901/1000000)⟩, ⟨14, true, (577729/1000000)⟩, ⟨279, true, (219849/1000000)⟩, ⟨479, true, (22953/200000)⟩, ⟨369, true, (131523/1000000)⟩, ⟨268, true, (52407/500000)⟩, ⟨269, true, (108693/500000)⟩, ⟨168, true, (18511/100000)⟩, ⟨178, true, (230971/1000000)⟩, ⟨139, true, (237461/1000000)⟩, ⟨389, true, (7891/50000)⟩, ⟨138, true, (34747/200000)⟩, ⟨358, true, (102511/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨468, false, (20936853/50200000)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (51240679699/63001000000)⟩, ⟨259, false, (155614487/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (23544818719091/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 28, 31, 37, 39, 40, 42, 44, 47, 48, 51, 52, 53, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [30, 42, 1, 7, 29, 33], ⟨357, false, (67701/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [31, 43, 2, 8, 17, 29, 27], ⟨137, true, (143341/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [32, 44, 3, 9, 17, 29], ⟨379, true, (64347/500000)⟩⟩, ⟨.polynomial 60, [9, 59, 5], ⟨58, true, (628071/1000000)⟩⟩, ⟨.polynomial 2, [60, 8, 17], ⟨89, true, (147951/250000)⟩⟩, ⟨.polynomial 91, [17, 28, 26], ⟨239, true, (487631/1000000)⟩⟩, ⟨.polynomial 92, [17, 6, 51], ⟨124, true, (2787/4000)⟩⟩, ⟨.polynomial 62, [61, 29, 10], ⟨248, true, (446139/1000000)⟩⟩]
def state97 : List Endpoint := [⟨248, true, (446139/1000000)⟩, ⟨124, true, (2787/4000)⟩, ⟨239, true, (487631/1000000)⟩, ⟨89, true, (147951/250000)⟩, ⟨58, true, (628071/1000000)⟩, ⟨379, true, (64347/500000)⟩, ⟨137, true, (143341/500000)⟩, ⟨357, false, (67701/200000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 63, [19, 27, 28], ⟨249, true, (299583/500000)⟩⟩, ⟨.polynomial 93, [31, 32, 22], ⟨289, true, (276051/500000)⟩⟩, ⟨.polynomial 116, [20, 8, 55], ⟨134, true, (340423/500000)⟩⟩, ⟨.polynomial 5, [20, 8, 12], ⟨359, true, (68179/125000)⟩⟩, ⟨.polynomial 94, [57, 20, 37], ⟨148, true, (298521/500000)⟩⟩, ⟨.polynomial 6, [21, 33, 55], ⟨489, true, (120209/250000)⟩⟩, ⟨.polynomial 7, [21, 15, 56], ⟨589, true, (478117/1000000)⟩⟩, ⟨.polynomial 8, [74, 71, 73, 21, 56], ⟨36, true, (21617/200000)⟩⟩]
def state98 : List Endpoint := [⟨36, true, (21617/200000)⟩, ⟨589, true, (478117/1000000)⟩, ⟨489, true, (120209/250000)⟩, ⟨148, true, (298521/500000)⟩, ⟨359, true, (68179/125000)⟩, ⟨134, true, (340423/500000)⟩, ⟨289, true, (276051/500000)⟩, ⟨249, true, (299583/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 67, [75, 64, 73, 68, 15], ⟨45, true, (227431/1000000)⟩⟩, ⟨.polynomial 68, [76, 18, 74, 5, 57], ⟨357, true, (276061/1000000)⟩⟩, ⟨.polynomial 117, [1, 62, 35, 64, 58], ⟨145, true, (62153/500000)⟩⟩, ⟨.polynomial 69, [76, 4, 15, 20, 59], ⟨578, true, (122381/500000)⟩⟩, ⟨.polynomial 102, [71, 5, 47, 67, 51], ⟨358, true, (25713/250000)⟩⟩, ⟨.polynomial 111, [72, 45, 70, 8, 53], ⟨138, true, (21801/125000)⟩⟩, ⟨.polynomial 70, [73, 35, 71, 8, 54], ⟨389, true, (158483/1000000)⟩⟩, ⟨.polynomial 98, [17, 67, 76, 11, 59], ⟨139, true, (238197/1000000)⟩⟩]
def state99 : List Endpoint := [⟨139, true, (238197/1000000)⟩, ⟨389, true, (158483/1000000)⟩, ⟨138, true, (21801/125000)⟩, ⟨358, true, (25713/250000)⟩, ⟨578, true, (122381/500000)⟩, ⟨145, true, (62153/500000)⟩, ⟨357, true, (276061/1000000)⟩, ⟨45, true, (227431/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 71, [15, 68, 77, 70, 60], ⟨149, true, (5901/50000)⟩⟩, ⟨.polynomial 72, [78, 10, 15, 69, 61], ⟨189, true, (113749/500000)⟩⟩, ⟨.polynomial 112, [14, 68, 3, 27, 56], ⟨379, true, (25787/200000)⟩⟩, ⟨.polynomial 27, [77, 19, 76, 20, 5, 81, 65], ⟨168, true, (92811/500000)⟩⟩, ⟨.polynomial 29, [90, 78, 82, 42, 88, 17, 65], ⟨46, true, (192927/1000000)⟩⟩, ⟨.polynomial 99, [22, 78, 16, 41, 21, 79, 64], ⟨346, true, (116257/500000)⟩⟩, ⟨.polynomial 77, [74, 40, 6, 78, 18, 75, 64], ⟨479, true, (115101/1000000)⟩⟩, ⟨.polynomial 40, [90, 74, 48, 4, 45, 32, 65], ⟨79, true, (114181/500000)⟩⟩]
def state100 : List Endpoint := [⟨79, true, (114181/500000)⟩, ⟨479, true, (115101/1000000)⟩, ⟨346, true, (116257/500000)⟩, ⟨46, true, (192927/1000000)⟩, ⟨168, true, (92811/500000)⟩, ⟨379, true, (25787/200000)⟩, ⟨189, true, (113749/500000)⟩, ⟨149, true, (5901/50000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨79, true, (114181/500000)⟩, ⟨479, true, (115101/1000000)⟩, ⟨346, true, (116257/500000)⟩, ⟨46, true, (192927/1000000)⟩, ⟨168, true, (92811/500000)⟩, ⟨379, true, (25787/200000)⟩, ⟨189, true, (113749/500000)⟩, ⟨149, true, (5901/50000)⟩, ⟨139, true, (238197/1000000)⟩, ⟨389, true, (158483/1000000)⟩, ⟨138, true, (21801/125000)⟩, ⟨358, true, (25713/250000)⟩, ⟨578, true, (122381/500000)⟩, ⟨145, true, (62153/500000)⟩, ⟨357, true, (276061/1000000)⟩, ⟨45, true, (227431/1000000)⟩, ⟨36, true, (21617/200000)⟩, ⟨589, true, (478117/1000000)⟩, ⟨489, true, (120209/250000)⟩, ⟨89, true, (147951/250000)⟩, ⟨58, true, (628071/1000000)⟩, ⟨137, true, (143341/500000)⟩, ⟨579, true, (140973/1000000)⟩, ⟨468, true, (9933/40000)⟩, ⟨16, true, (3151/12500)⟩, ⟨478, true, (273071/1000000)⟩, ⟨347, true, (75291/250000)⟩, ⟨14, true, (577729/1000000)⟩, ⟨589, false, (8925577563/15750250000)⟩, ⟨489, false, (18113425449/31500500000)⟩, ⟨359, false, (155614487/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1711759357/3150050000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 27, 28, 30, 33, 35, 37, 40, 42, 50, 62, 63, 65, 71, 72, 74, 75, 76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 89, 93, 95] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 80, [15, 33, 38, 19, 45, 18, 28], ⟨47, true, (106677/500000)⟩⟩, ⟨.polynomial 42, [28, 34, 37, 20, 0, 7, 30], ⟨17, true, (136781/500000)⟩⟩, ⟨.polynomial 43, [15, 35, 38, 19, 40, 8, 31], ⟨157, true, (5369/40000)⟩⟩, ⟨.polynomial 114, [19, 6, 5], ⟨34, true, (266763/500000)⟩⟩, ⟨.polynomial 46, [3, 2, 40], ⟨14, true, (144979/250000)⟩⟩, ⟨.polynomial 47, [8, 49, 28], ⟨48, true, (133563/250000)⟩⟩, ⟨.polynomial 48, [5, 6, 7], ⟨49, true, (556817/1000000)⟩⟩, ⟨.polynomial 82, [52, 5, 4], ⟨15, true, (500787/1000000)⟩⟩]
def state101 : List Endpoint := [⟨15, true, (500787/1000000)⟩, ⟨49, true, (556817/1000000)⟩, ⟨48, true, (133563/250000)⟩, ⟨14, true, (144979/250000)⟩, ⟨34, true, (266763/500000)⟩, ⟨157, true, (5369/40000)⟩, ⟨17, true, (136781/500000)⟩, ⟨47, true, (106677/500000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 49, [53, 8, 30], ⟨59, true, (92467/200000)⟩⟩, ⟨.polynomial 52, [35, 14, 10], ⟨349, true, (1363/2500)⟩⟩, ⟨.polynomial 115, [24, 31, 7], ⟨135, true, (87121/125000)⟩⟩, ⟨.polynomial 53, [25, 16, 33], ⟨359, true, (545969/1000000)⟩⟩, ⟨.polynomial 56, [37, 13, 45], ⟨489, true, (120293/250000)⟩⟩, ⟨.polynomial 57, [25, 35, 46], ⟨589, true, (95747/200000)⟩⟩, ⟨.polynomial 88, [6], ⟨13, true, (500787/1000000)⟩⟩, ⟨.polynomial 118, [28], ⟨134, false, (437847/500000)⟩⟩]
def state102 : List Endpoint := [⟨134, false, (437847/500000)⟩, ⟨13, true, (500787/1000000)⟩, ⟨589, true, (95747/200000)⟩, ⟨489, true, (120293/250000)⟩, ⟨359, true, (545969/1000000)⟩, ⟨135, true, (87121/125000)⟩, ⟨349, true, (1363/2500)⟩, ⟨59, true, (92467/200000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [48, 38, 16, 61, 12, 57, 6], ⟨347, true, (75511/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [49, 39, 17, 62, 37, 3], ⟨578, true, (61217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [49, 22, 62, 42, 18, 52, 51], ⟨679, true, (3949/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [3, 55, 40, 2, 7, 56, 54], ⟨579, true, (28221/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,5, true⟩, [48, 53, 0, 2, 31, 50], ⟨357, false, (84563/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 54, 1, 3, 10, 31, 29], ⟨137, true, (17983/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,9, true⟩, [50, 55, 2, 4, 10, 31], ⟨379, true, (6453/50000)⟩⟩]
def state103 : List Endpoint := [⟨379, true, (6453/50000)⟩, ⟨137, true, (17983/62500)⟩, ⟨357, false, (84563/250000)⟩, ⟨579, true, (28221/200000)⟩, ⟨679, true, (3949/31250)⟩, ⟨578, true, (61217/250000)⟩, ⟨347, true, (75511/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-500787/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-133563/250000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-556817/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-144979/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-92467/200000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-545969/1000000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-120293/250000),[])]
def factor7 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-95747/200000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-28221/200000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-136781/500000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-17983/62500),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((84563/250000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-3949/31250),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-6453/50000),[])]
def factor20 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-115101/1000000),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-5901/50000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (500787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((500787/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (133563/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((133563/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (556817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((556817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (144979/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((144979/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (92467/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((92467/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (545969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((545969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (120293/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((120293/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (95747/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((95747/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (28221/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((28221/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (136781/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((136781/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (17983/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((17983/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (84563/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((84563/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (3949/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((3949/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (6453/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((6453/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (115101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((115101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨149, true, (5901/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((5901/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((125171/1000000),(159197/1000000)), ((128521/1000000),(46631/200000)), ((821727/1000000),(87029/100000)), ((815761/1000000),(103627/125000)), ((845731/1000000),(871501/1000000)), ((815761/1000000),(164087/200000)), ((230949/500000),(67461/125000)), ((27257/125000),(146913/500000)), ((509627/1000000),(261213/500000)), ((92629/125000),(752313/1000000)), ((478793/500000),(249747/250000)), ((125171/1000000),(162993/1000000)), ((64385513/251000000),(272497/1000000)), ((933781/1000000),(937181/1000000))]

def box0 : Box := [((31/251),(3973/15625)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((657757/1000000),(220/251)), ((328507/500000),(220/251)), ((703421/1000000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(342243/1000000)), ((64385513/251000000),(194763/500000)), ((408683/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(152571/500000)⟩, ⟨0,5,true,(347429/500000)⟩, ⟨1,3,true,(657757/1000000)⟩, ⟨1,11,false,(342243/1000000)⟩, ⟨2,13,true,(408683/500000)⟩, ⟨3,0,false,(296579/1000000)⟩, ⟨3,5,true,(703421/1000000)⟩, ⟨4,0,false,(3973/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(3973/15625)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((362627/500000),(220/251)), ((794941/1000000),(220/251)), ((703421/1000000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(123123/500000)), ((64385513/251000000),(165263/500000)), ((56719/62500),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(391999/500000)⟩, ⟨4,12,false,(87253/250000)⟩, ⟨4,13,true,(56719/62500)⟩, ⟨5,4,true,(794941/1000000)⟩, ⟨5,12,false,(165263/500000)⟩, ⟨6,3,true,(362627/500000)⟩, ⟨6,11,false,(124867/500000)⟩, ⟨7,11,false,(123123/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(3973/15625)), ((31/251),(266629/1000000)), ((745387/1000000),(220/251)), ((362627/500000),(868421/1000000)), ((794941/1000000),(220/251)), ((703421/1000000),(169999/200000)), ((89223/200000),(543827/1000000)), ((43301/200000),(311263/1000000)), ((376553/1000000),(110777/200000)), ((566731/1000000),(193101/250000)), ((175409/200000),1), ((31/251),(123123/500000)), ((64385513/251000000),(165263/500000)), ((56719/62500),1)]
def cutGroup2 : List Cut := [⟨8,3,false,(868421/1000000)⟩, ⟨9,5,false,(169999/200000)⟩, ⟨10,2,true,(745387/1000000)⟩, ⟨10,6,false,(543827/1000000)⟩, ⟨10,7,false,(311263/1000000)⟩, ⟨11,9,false,(193101/250000)⟩, ⟨12,8,true,(376553/1000000)⟩, ⟨13,9,true,(566731/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(3973/15625)), ((31/251),(249673/1000000)), ((745387/1000000),(220/251)), ((362627/500000),(868421/1000000)), ((794941/1000000),(220/251)), ((703421/1000000),(169999/200000)), ((224557/500000),(543827/1000000)), ((43301/200000),(155173/500000)), ((472879/1000000),(537591/1000000)), ((702489/1000000),(767201/1000000)), ((175409/200000),1), ((31/251),(123123/500000)), ((64385513/251000000),(165263/500000)), ((56719/62500),1)]
def cutGroup3 : List Cut := [⟨14,8,true,(217609/500000)⟩, ⟨15,8,true,(472879/1000000)⟩, ⟨16,9,false,(767201/1000000)⟩, ⟨17,8,false,(537591/1000000)⟩, ⟨17,9,true,(702489/1000000)⟩, ⟨18,1,false,(249673/1000000)⟩, ⟨18,6,true,(224557/500000)⟩, ⟨18,7,false,(155173/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(3973/15625)), ((31/251),(249673/1000000)), ((794941/1000000),(217997/250000)), ((362627/500000),(169999/200000)), ((794941/1000000),(217997/250000)), ((362627/500000),(169999/200000)), ((224557/500000),(543827/1000000)), ((43301/200000),(155173/500000)), ((486187/1000000),(537591/1000000)), ((702489/1000000),(767201/1000000)), ((175409/200000),1), ((31/251),(123123/500000)), ((64385513/251000000),(79781/250000)), ((56719/62500),1)]
def cutGroup4 : List Cut := [⟨19,8,true,(474311/1000000)⟩, ⟨20,8,true,(486187/1000000)⟩, ⟨20,12,false,(79781/250000)⟩, ⟨21,3,false,(169999/200000)⟩, ⟨21,5,true,(362627/500000)⟩, ⟨22,2,true,(794941/1000000)⟩, ⟨23,2,false,(217997/250000)⟩, ⟨24,4,false,(217997/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31259/250000),(248813/1000000)), ((128477/1000000),(249673/1000000)), ((794941/1000000),(217997/250000)), ((362627/500000),(848897/1000000)), ((794941/1000000),(217997/250000)), ((362627/500000),(848897/1000000)), ((224557/500000),(543827/1000000)), ((43301/200000),(155173/500000)), ((486187/1000000),(537591/1000000)), ((702489/1000000),(767201/1000000)), ((175409/200000),1), ((62541/500000),(123123/500000)), ((64385513/251000000),(79781/250000)), ((182527/200000),1)]
def cutGroup5 : List Cut := [⟨25,3,false,(848897/1000000)⟩, ⟨26,5,false,(848897/1000000)⟩, ⟨27,1,true,(64103/500000)⟩, ⟨28,0,true,(31259/250000)⟩, ⟨29,1,true,(128477/1000000)⟩, ⟨4,0,false,(248813/1000000)⟩, ⟨4,13,true,(182527/200000)⟩, ⟨30,11,true,(62541/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31259/250000),(248813/1000000)), ((128477/1000000),(249673/1000000)), ((794941/1000000),(174303/200000)), ((750343/1000000),(848897/1000000)), ((198969/250000),(217997/250000)), ((362627/500000),(848897/1000000)), ((224557/500000),(67461/125000)), ((43301/200000),(38091/125000)), ((486187/1000000),(537591/1000000)), ((702489/1000000),(767201/1000000)), ((934709/1000000),1), ((62541/500000),(107491/500000)), ((64385513/251000000),(79781/250000)), ((912729/1000000),1)]
def cutGroup6 : List Cut := [⟨31,2,false,(174303/200000)⟩, ⟨31,10,true,(934709/1000000)⟩, ⟨5,4,true,(198969/250000)⟩, ⟨6,3,true,(750343/1000000)⟩, ⟨6,11,false,(107491/500000)⟩, ⟨9,13,true,(912729/1000000)⟩, ⟨10,6,false,(67461/125000)⟩, ⟨10,7,false,(38091/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31259/250000),(103611/500000)), ((128477/1000000),(46631/200000)), ((794941/1000000),(174303/200000)), ((750343/1000000),(848897/1000000)), ((821727/1000000),(217997/250000)), ((733397/1000000),(848897/1000000)), ((224557/500000),(67461/125000)), ((27257/125000),(38091/125000)), ((486187/1000000),(261213/500000)), ((143907/200000),(755897/1000000)), ((934709/1000000),1), ((62541/500000),(107491/500000)), ((64385513/251000000),(79781/250000)), ((912729/1000000),1)]
def cutGroup7 : List Cut := [⟨16,5,true,(733397/1000000)⟩, ⟨16,9,false,(755897/1000000)⟩, ⟨17,0,false,(103611/500000)⟩, ⟨17,4,true,(821727/1000000)⟩, ⟨17,8,false,(261213/500000)⟩, ⟨17,9,true,(143907/200000)⟩, ⟨32,7,true,(27257/125000)⟩, ⟨18,1,false,(46631/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31259/250000),(103611/500000)), ((128477/1000000),(46631/200000)), ((794941/1000000),(174303/200000)), ((750343/1000000),(848897/1000000)), ((821727/1000000),(217997/250000)), ((733397/1000000),(848897/1000000)), ((230949/500000),(67461/125000)), ((27257/125000),(146913/500000)), ((509627/1000000),(261213/500000)), ((92629/125000),(755897/1000000)), ((934709/1000000),(249747/250000)), ((62541/500000),(162993/1000000)), ((64385513/251000000),(73787/250000)), ((912729/1000000),1)]
def cutGroup8 : List Cut := [⟨18,6,true,(230949/500000)⟩, ⟨18,7,false,(146913/500000)⟩, ⟨19,8,true,(7663/15625)⟩, ⟨19,12,false,(73787/250000)⟩, ⟨20,8,true,(509627/1000000)⟩, ⟨20,9,true,(92629/125000)⟩, ⟨20,10,false,(249747/250000)⟩, ⟨20,11,false,(162993/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31259/250000),(103611/500000)), ((128477/1000000),(46631/200000)), ((821727/1000000),(174303/200000)), ((815761/1000000),(848897/1000000)), ((821727/1000000),(174303/200000)), ((815761/1000000),(848897/1000000)), ((230949/500000),(67461/125000)), ((27257/125000),(146913/500000)), ((509627/1000000),(261213/500000)), ((92629/125000),(752313/1000000)), ((934709/1000000),(249747/250000)), ((62541/500000),(162993/1000000)), ((64385513/251000000),(272497/1000000)), ((920077/1000000),(937181/1000000))]
def cutGroup9 : List Cut := [⟨20,12,false,(272497/1000000)⟩, ⟨20,13,false,(937181/1000000)⟩, ⟨33,3,true,(815761/1000000)⟩, ⟨33,9,false,(752313/1000000)⟩, ⟨33,13,true,(920077/1000000)⟩, ⟨21,5,true,(815761/1000000)⟩, ⟨22,2,true,(821727/1000000)⟩, ⟨22,4,false,(174303/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((125171/1000000),(103611/500000)), ((128521/1000000),(46631/200000)), ((821727/1000000),(871501/1000000)), ((815761/1000000),(848777/1000000)), ((821727/1000000),(871501/1000000)), ((815761/1000000),(848777/1000000)), ((230949/500000),(67461/125000)), ((27257/125000),(146913/500000)), ((509627/1000000),(261213/500000)), ((92629/125000),(752313/1000000)), ((934709/1000000),(249747/250000)), ((125161/1000000),(162993/1000000)), ((64385513/251000000),(272497/1000000)), ((920077/1000000),(937181/1000000))]
def cutGroup10 : List Cut := [⟨34,0,true,(125161/1000000)⟩, ⟨35,11,true,(125161/1000000)⟩, ⟨23,2,false,(871501/1000000)⟩, ⟨24,4,false,(871501/1000000)⟩, ⟨25,3,false,(848777/1000000)⟩, ⟨26,5,false,(848777/1000000)⟩, ⟨27,1,true,(128521/1000000)⟩, ⟨28,0,true,(125171/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨4,0,false,(159197/1000000)⟩, ⟨4,4,true,(845731/1000000)⟩, ⟨30,11,true,(125171/1000000)⟩, ⟨31,2,false,(87029/100000)⟩, ⟨31,10,true,(478793/500000)⟩, ⟨36,3,false,(103627/125000)⟩, ⟨36,5,false,(164087/200000)⟩, ⟨36,13,true,(933781/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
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
  exact coordinate_false p hbox hs hstate103


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(64385513/251000000),false⟩)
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
  have hbox := BoundsRpmppmmmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmmh
