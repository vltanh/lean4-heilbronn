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

/-! The scalar contradiction of the BC/FS route Rpmppmmmpmmll. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmmll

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

def splitBox : Box := [((31/251),(126531353/502000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((334519/1000000),(110777/200000)), ((564129/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(64385513/251000000)), ((101431/125000),1)]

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78609036460231/251000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((3392835308719/100400000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14555002626161067/63001000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1059726058833/5020000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3200751328169393/63001000000000000))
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

def seeds : List Endpoint := [⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (21605027/50200000)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (2376318147/20000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (122204678656353/246097656250000)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (195017831601/1000000000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨89, true, (1454128249283593/3150050000000000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (2720170351653/20080000000000)⟩, ⟨16, true, (725524586901/4016000000000)⟩, ⟨58, true, (14034520135307373/25200400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨14, true, (8131587/20080000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (78609036460231/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (753922511/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,8) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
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
    cap_seed hs (0,1,7) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((20936853/50200000))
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
    cap_seed hs (0,3,4) true (100722471943/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((100722471943/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,8,9) true (122204678656353/246097656250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-122204678656353/246097656250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,8,9) true (1454128249283593/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-1454128249283593/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (2720170351653/20080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-2720170351653/20080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (725524586901/4016000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-725524586901/4016000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (14034520135307373/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-14034520135307373/25200400000000000))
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
    floor_seed hs (0,4,1) true (8131587/20080000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-8131587/20080000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (25279528057/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-25279528057/126002000000))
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
    floor_seed hs (0,3,7) true (78609036460231/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78609036460231/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (358490687478979/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-358490687478979/502000000000000))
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
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 74, 48], ⟨13, true, (183329/500000)⟩⟩, ⟨.polynomial 1, [77, 74, 34], ⟨15, true, (160733/500000)⟩⟩, ⟨.polynomial 2, [76, 73, 32], ⟨18, true, (183329/500000)⟩⟩, ⟨.polynomial 3, [70, 65, 51], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [42, 40, 33], ⟨148, true, (60963/200000)⟩⟩, ⟨.polynomial 5, [88, 76, 85, 82, 24], ⟨36, true, (102347/1000000)⟩⟩, ⟨.polynomial 6, [89, 57, 86, 61, 31], ⟨358, true, (49909/500000)⟩⟩, ⟨.polynomial 7, [61, 54, 58, 55, 13], ⟨138, true, (167159/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨36, true, (102347/1000000)⟩, ⟨148, true, (60963/200000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨18, true, (183329/500000)⟩, ⟨15, true, (160733/500000)⟩, ⟨13, true, (183329/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 54, 58, 55, 14], ⟨389, true, (16731/125000)⟩⟩, ⟨.polynomial 9, [8, 41, 81, 58, 29], ⟨139, true, (5823/40000)⟩⟩, ⟨.polynomial 10, [71, 36, 67, 38, 18], ⟨178, true, (102429/1000000)⟩⟩, ⟨.polynomial 11, [70, 37, 67, 39, 19], ⟨189, true, (127399/1000000)⟩⟩, ⟨.polynomial 12, [60, 87, 59, 10, 4, 89, 36], ⟨168, true, (33553/250000)⟩⟩, ⟨.polynomial 13, [41, 96, 57, 11, 3, 89, 31], ⟨137, true, (166439/1000000)⟩⟩, ⟨.polynomial 14, [52, 89, 3, 93, 9, 90, 34], ⟨478, true, (38141/250000)⟩⟩, ⟨.polynomial 15, [41, 13, 3, 91, 43, 90, 33], ⟨178, true, (70863/500000)⟩⟩]
def state1 : List Endpoint := [⟨178, true, (70863/500000)⟩, ⟨478, true, (38141/250000)⟩, ⟨137, true, (166439/1000000)⟩, ⟨168, true, (33553/250000)⟩, ⟨189, true, (127399/1000000)⟩, ⟨178, true, (102429/1000000)⟩, ⟨139, true, (5823/40000)⟩, ⟨389, true, (16731/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 87, 55, 100, 79, 13, 25], ⟨48, true, (157263/500000)⟩⟩, ⟨.polynomial 17, [66, 88, 51, 97, 65, 92, 32], ⟨356, true, (102277/500000)⟩⟩, ⟨.polynomial 18, [5, 107, 89, 82, 15, 81, 28], ⟨16, true, (182761/1000000)⟩⟩, ⟨.polynomial 18, [6, 108, 90, 83, 16, 82, 36], ⟨248, true, (289211/1000000)⟩⟩, ⟨.polynomial 19, [68, 0, 67, 84, 12, 83, 33], ⟨168, true, (19611/125000)⟩⟩, ⟨.polynomial 20, [110, 69, 84, 20, 107, 75, 33], ⟨46, true, (34187/200000)⟩⟩, ⟨.polynomial 21, [101, 8, 64, 21, 98, 76, 27], ⟨47, true, (146713/1000000)⟩⟩, ⟨.polynomial 22, [1, 15, 94, 77, 6, 71, 46], ⟨468, true, (90097/500000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (90097/500000)⟩, ⟨47, true, (146713/1000000)⟩, ⟨46, true, (34187/200000)⟩, ⟨168, true, (19611/125000)⟩, ⟨248, true, (289211/1000000)⟩, ⟨16, true, (182761/1000000)⟩, ⟨356, true, (102277/500000)⟩, ⟨48, true, (157263/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [101, 16, 95, 73, 99, 72, 47], ⟨568, true, (4537/20000)⟩⟩, ⟨.polynomial 24, [108, 63, 101, 79, 106, 68, 47], ⟨357, true, (44143/200000)⟩⟩, ⟨.polynomial 25, [102, 21, 96, 69, 101, 64, 48], ⟨578, true, (2378/15625)⟩⟩, ⟨.polynomial 26, [72, 64, 53, 81, 18, 65, 31], ⟨379, true, (109163/1000000)⟩⟩, ⟨.polynomial 27, [118, 3, 96, 99, 116, 75, 52], ⟨268, true, (93689/1000000)⟩⟩, ⟨.polynomial 28, [112, 57, 27, 1, 28, 60, 34], ⟨79, true, (19339/125000)⟩⟩, ⟨.polynomial 29, [84, 56, 22, 65, 81, 58, 34], ⟨379, true, (56639/500000)⟩⟩, ⟨.polynomial 30, [109, 57, 69, 100, 8, 19, 34], ⟨17, true, (147047/1000000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (147047/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (19339/125000)⟩, ⟨268, true, (93689/1000000)⟩, ⟨379, true, (109163/1000000)⟩, ⟨578, true, (2378/15625)⟩, ⟨357, true, (44143/200000)⟩, ⟨568, true, (4537/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨17, true, (147047/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (19339/125000)⟩, ⟨268, true, (93689/1000000)⟩, ⟨578, true, (2378/15625)⟩, ⟨357, true, (44143/200000)⟩, ⟨568, true, (4537/20000)⟩, ⟨468, true, (90097/500000)⟩, ⟨47, true, (146713/1000000)⟩, ⟨46, true, (34187/200000)⟩, ⟨168, true, (19611/125000)⟩, ⟨16, true, (182761/1000000)⟩, ⟨356, true, (102277/500000)⟩, ⟨178, true, (70863/500000)⟩, ⟨478, true, (38141/250000)⟩, ⟨137, true, (166439/1000000)⟩, ⟨139, true, (5823/40000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨36, true, (102347/1000000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (195017831601/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (233371/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨14, true, (8131587/20080000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (78609036460231/251000000000000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (753922511/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 22, 24, 25, 26, 28, 32, 33, 34, 35, 36, 37, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 83, 84, 85, 86, 87, 90, 91, 92, 93, 95, 96, 97, 98, 100, 103, 104, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [19, 11, 59], ⟨13, true, (94527/250000)⟩⟩, ⟨.polynomial 32, [10, 76, 8], ⟨48, true, (444129/1000000)⟩⟩, ⟨.polynomial 33, [79, 2, 50], ⟨15, true, (333047/1000000)⟩⟩, ⟨.polynomial 34, [80, 5, 49], ⟨59, true, (42589/125000)⟩⟩, ⟨.polynomial 35, [15, 79, 14], ⟨18, true, (432649/1000000)⟩⟩, ⟨.polynomial 36, [75, 8, 12], ⟨248, true, (366883/1000000)⟩⟩, ⟨.polynomial 37, [72, 9, 50], ⟨278, true, (279689/1000000)⟩⟩, ⟨.polynomial 38, [12, 8, 53], ⟨359, true, (426993/1000000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (426993/1000000)⟩, ⟨278, true, (279689/1000000)⟩, ⟨248, true, (366883/1000000)⟩, ⟨18, true, (432649/1000000)⟩, ⟨59, true, (42589/125000)⟩, ⟨15, true, (333047/1000000)⟩, ⟨48, true, (444129/1000000)⟩, ⟨13, true, (94527/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [60, 22, 21], ⟨148, true, (38729/100000)⟩⟩, ⟨.polynomial 40, [23, 59, 52], ⟨489, true, (84641/250000)⟩⟩, ⟨.polynomial 41, [5, 42], ⟨17, true, (6141/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 74, 20, 30, 88, 16, 67], ⟨567, true, (12031/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 24, 90, 31, 88, 28, 59], ⟨169, true, (105899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 72, 24, 32, 93, 78, 70], ⟨456, true, (134373/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 66, 3, 22, 10, 68, 61], ⟨579, true, (61797/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 63, 4, 92, 104, 87, 86], ⟨247, true, (257483/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (257483/1000000)⟩, ⟨579, true, (61797/500000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨169, true, (105899/1000000)⟩, ⟨567, true, (12031/100000)⟩, ⟨17, true, (6141/40000)⟩, ⟨489, true, (84641/250000)⟩, ⟨148, true, (38729/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [53, 64, 5, 93, 97, 34, 33], ⟨378, true, (22101/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 65, 6, 94, 26, 3, 70], ⟨467, true, (167477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 24, 93, 96, 108, 92, 91], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [54, 4, 21, 96, 17, 74, 9], ⟨478, true, (193357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 83, 90, 1, 108, 103, 100], ⟨56, true, (132797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 84, 91, 2, 108, 20, 100], ⟨16, true, (195877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 85, 92, 3, 107, 104, 30], ⟨67, true, (68311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [54, 86, 93, 4, 43, 94], ⟨126, true, (23019/125000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (23019/125000)⟩, ⟨67, true, (68311/500000)⟩, ⟨16, true, (195877/1000000)⟩, ⟨56, true, (132797/500000)⟩, ⟨478, true, (193357/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (167477/1000000)⟩, ⟨378, true, (22101/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 83, 0, 5, 18, 85, 15], ⟨468, true, (23843/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 84, 1, 6, 18, 8, 38], ⟨678, true, (7031/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 78, 95, 10, 99, 87, 43], ⟨378, true, (22957/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 79, 42, 89, 87, 84], ⟨157, true, (18833/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 80, 43, 90, 20, 82, 75], ⟨579, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [53, 72, 79, 9, 100, 97, 96], ⟨127, true, (27207/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [54, 73, 80, 10, 83, 40, 17], ⟨167, true, (144167/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [54, 0, 19, 3, 119, 118, 117], ⟨27, true, (114483/1000000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (114483/1000000)⟩, ⟨167, true, (144167/1000000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (64219/500000)⟩, ⟨157, true, (18833/200000)⟩, ⟨378, true, (22957/200000)⟩, ⟨678, true, (7031/50000)⟩, ⟨468, true, (23843/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (114483/1000000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (64219/500000)⟩, ⟨157, true, (18833/200000)⟩, ⟨378, true, (22957/200000)⟩, ⟨678, true, (7031/50000)⟩, ⟨468, true, (23843/125000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (68311/500000)⟩, ⟨16, true, (195877/1000000)⟩, ⟨56, true, (132797/500000)⟩, ⟨478, true, (193357/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (167477/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨169, true, (105899/1000000)⟩, ⟨18, true, (432649/1000000)⟩, ⟨15, true, (333047/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (19339/125000)⟩, ⟨268, true, (93689/1000000)⟩, ⟨578, true, (2378/15625)⟩, ⟨568, true, (4537/20000)⟩, ⟨46, true, (34187/200000)⟩, ⟨168, true, (19611/125000)⟩, ⟨356, true, (102277/500000)⟩, ⟨178, true, (70863/500000)⟩, ⟨139, true, (5823/40000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨36, true, (102347/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 27, 29, 33, 34, 35, 36, 38, 41, 42, 44, 45, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 102, 103, 104, 105, 107, 108, 109, 112, 113, 115, 116, 118, 119, 120, 121, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [32, 26, 21, 3, 25, 62, 61], ⟨367, true, (14063/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [32, 52, 3, 22, 18, 17, 74], ⟨17, true, (189517/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 53, 4, 23, 65, 30, 29], ⟨137, true, (220527/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [34, 54, 5, 24, 57, 27, 18], ⟨167, true, (151651/1000000)⟩⟩, ⟨.polynomial 0, [34, 13, 66], ⟨13, true, (48903/125000)⟩⟩, ⟨.polynomial 42, [35, 13, 4], ⟨37, true, (351473/1000000)⟩⟩, ⟨.polynomial 43, [29, 78, 12], ⟨48, true, (454679/1000000)⟩⟩, ⟨.polynomial 1, [81, 5, 10], ⟨15, true, (188341/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (188341/500000)⟩, ⟨48, true, (454679/1000000)⟩, ⟨37, true, (351473/1000000)⟩, ⟨13, true, (48903/125000)⟩, ⟨167, true, (151651/1000000)⟩, ⟨137, true, (220527/1000000)⟩, ⟨17, true, (189517/1000000)⟩, ⟨367, true, (14063/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [18, 80, 30], ⟨58, true, (146361/250000)⟩⟩, ⟨.polynomial 45, [83, 28, 11], ⟨59, true, (7523/20000)⟩⟩, ⟨.polynomial 2, [19, 82, 34], ⟨18, true, (89153/200000)⟩⟩, ⟨.polynomial 46, [19, 83, 16], ⟨78, true, (185121/500000)⟩⟩, ⟨.polynomial 3, [24, 19, 74], ⟨123, true, (409807/1000000)⟩⟩, ⟨.polynomial 47, [81, 33, 19], ⟨248, true, (377433/1000000)⟩⟩, ⟨.polynomial 48, [70, 27, 10], ⟨146, true, (12879/31250)⟩⟩, ⟨.polynomial 4, [71, 26, 41], ⟨148, true, (428083/1000000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (428083/1000000)⟩, ⟨146, true, (12879/31250)⟩, ⟨248, true, (377433/1000000)⟩, ⟨123, true, (409807/1000000)⟩, ⟨78, true, (185121/500000)⟩, ⟨18, true, (89153/200000)⟩, ⟨59, true, (7523/20000)⟩, ⟨58, true, (146361/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [93, 88, 92, 26, 60], ⟨36, true, (54297/500000)⟩⟩, ⟨.polynomial 49, [94, 79, 0, 80, 65], ⟨356, true, (52571/250000)⟩⟩, ⟨.polynomial 9, [13, 71, 91, 81, 63], ⟨139, true, (149037/1000000)⟩⟩, ⟨.polynomial 50, [8, 71, 92, 45, 61], ⟨189, true, (131001/1000000)⟩⟩, ⟨.polynomial 51, [83, 76, 17, 80, 56], ⟨157, true, (101787/1000000)⟩⟩, ⟨.polynomial 52, [77, 11, 73, 96, 76, 95, 66], ⟨479, true, (94379/1000000)⟩⟩, ⟨.polynomial 15, [73, 14, 2, 96, 74, 13, 65], ⟨178, true, (154033/1000000)⟩⟩, ⟨.polynomial 16, [92, 95, 8, 101, 91, 12, 69], ⟨126, true, (6109/31250)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (6109/31250)⟩, ⟨178, true, (154033/1000000)⟩, ⟨479, true, (94379/1000000)⟩, ⟨157, true, (101787/1000000)⟩, ⟨189, true, (131001/1000000)⟩, ⟨139, true, (149037/1000000)⟩, ⟨356, true, (52571/250000)⟩, ⟨36, true, (54297/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [90, 96, 9, 100, 86, 17, 65], ⟨346, true, (196589/1000000)⟩⟩, ⟨.polynomial 18, [49, 107, 97, 94, 14, 93, 62], ⟨16, true, (6263/31250)⟩⟩, ⟨.polynomial 19, [88, 12, 87, 95, 54, 94, 66], ⟨168, true, (169319/1000000)⟩⟩, ⟨.polynomial 20, [109, 89, 95, 22, 106, 93, 66], ⟨46, true, (43599/250000)⟩⟩, ⟨.polynomial 54, [107, 56, 100, 15, 106, 90, 76], ⟨268, true, (24141/250000)⟩⟩, ⟨.polynomial 21, [104, 26, 88, 24, 103, 95, 64], ⟨47, true, (161701/1000000)⟩⟩, ⟨.polynomial 22, [2, 58, 102, 96, 23, 92, 78], ⟨468, true, (10041/50000)⟩⟩, ⟨.polynomial 23, [41, 59, 103, 94, 22, 93, 79], ⟨568, true, (243673/1000000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (243673/1000000)⟩, ⟨468, true, (10041/50000)⟩, ⟨47, true, (161701/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43599/250000)⟩, ⟨168, true, (169319/1000000)⟩, ⟨16, true, (6263/31250)⟩, ⟨346, true, (196589/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [109, 88, 106, 98, 26, 92, 79], ⟨357, true, (45399/200000)⟩⟩, ⟨.polynomial 25, [107, 17, 21, 93, 24, 89, 80], ⟨578, true, (92953/500000)⟩⟩, ⟨.polynomial 28, [111, 86, 26, 52, 29, 36, 69], ⟨79, true, (90891/500000)⟩⟩, ⟨.polynomial 55, [98, 86, 63, 37, 64, 87, 67], ⟨379, true, (57199/500000)⟩⟩, ⟨.polynomial 31, [19, 10, 98], ⟨13, true, (40201/100000)⟩⟩, ⟨.polynomial 56, [20, 45, 36], ⟨37, true, (8943/25000)⟩⟩, ⟨.polynomial 57, [8, 36, 94], ⟨14, true, (222109/500000)⟩⟩, ⟨.polynomial 32, [11, 111, 8], ⟨48, true, (58527/125000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (58527/125000)⟩, ⟨14, true, (222109/500000)⟩, ⟨37, true, (8943/25000)⟩, ⟨13, true, (40201/100000)⟩, ⟨379, true, (57199/500000)⟩, ⟨79, true, (90891/500000)⟩, ⟨578, true, (92953/500000)⟩, ⟨357, true, (45399/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (58527/125000)⟩, ⟨14, true, (222109/500000)⟩, ⟨37, true, (8943/25000)⟩, ⟨13, true, (40201/100000)⟩, ⟨379, true, (57199/500000)⟩, ⟨79, true, (90891/500000)⟩, ⟨578, true, (92953/500000)⟩, ⟨357, true, (45399/200000)⟩, ⟨568, true, (243673/1000000)⟩, ⟨468, true, (10041/50000)⟩, ⟨47, true, (161701/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43599/250000)⟩, ⟨168, true, (169319/1000000)⟩, ⟨16, true, (6263/31250)⟩, ⟨346, true, (196589/1000000)⟩, ⟨126, true, (6109/31250)⟩, ⟨178, true, (154033/1000000)⟩, ⟨479, true, (94379/1000000)⟩, ⟨157, true, (101787/1000000)⟩, ⟨139, true, (149037/1000000)⟩, ⟨356, true, (52571/250000)⟩, ⟨36, true, (54297/500000)⟩, ⟨146, true, (12879/31250)⟩, ⟨78, true, (185121/500000)⟩, ⟨137, true, (220527/1000000)⟩, ⟨17, true, (189517/1000000)⟩, ⟨27, true, (114483/1000000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (64219/500000)⟩, ⟨378, true, (22957/200000)⟩, ⟨56, true, (132797/500000)⟩, ⟨478, true, (193357/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 37, 38, 40, 41, 42, 44, 50, 51, 52, 54, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [79, 26, 19], ⟨15, true, (24019/62500)⟩⟩, ⟨.polynomial 34, [80, 6, 30], ⟨59, true, (20161/50000)⟩⟩, ⟨.polynomial 35, [16, 79, 15], ⟨18, true, (92547/200000)⟩⟩, ⟨.polynomial 58, [36, 76, 18], ⟨234, true, (105561/250000)⟩⟩, ⟨.polynomial 36, [77, 15, 13], ⟨248, true, (24399/62500)⟩⟩, ⟨.polynomial 59, [21, 16, 18], ⟨128, true, (461371/1000000)⟩⟩, ⟨.polynomial 38, [13, 10, 35], ⟨359, true, (469831/1000000)⟩⟩, ⟨.polynomial 39, [68, 39, 24], ⟨148, true, (44039/100000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (44039/100000)⟩, ⟨359, true, (469831/1000000)⟩, ⟨128, true, (461371/1000000)⟩, ⟨248, true, (24399/62500)⟩, ⟨234, true, (105561/250000)⟩, ⟨18, true, (92547/200000)⟩, ⟨59, true, (20161/50000)⟩, ⟨15, true, (24019/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [40, 26, 65], ⟨489, true, (5949/15625)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (105561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 25, 22, 32, 89, 17, 74], ⟨567, true, (122233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 32, 42, 33, 89, 31, 70], ⟨169, true, (5499/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 79, 26, 34, 12, 81, 4], ⟨468, true, (203031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 80, 27, 35, 37, 43, 30], ⟨678, true, (157239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [67, 75, 40, 24, 12, 76, 73], ⟨579, true, (65657/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 2, 92, 27, 103, 11, 91], ⟨236, true, (4177/31250)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (4177/31250)⟩, ⟨579, true, (65657/500000)⟩, ⟨678, true, (157239/1000000)⟩, ⟨468, true, (203031/1000000)⟩, ⟨169, true, (5499/50000)⟩, ⟨567, true, (122233/1000000)⟩, ⟨123, true, (105561/250000)⟩, ⟨489, true, (5949/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 35, 42, 95, 103, 91, 90], ⟨247, true, (257997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 36, 43, 96, 29, 51, 40], ⟨467, true, (44921/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [67, 3, 23, 97, 18, 81, 9], ⟨478, true, (208199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 34, 92, 3, 105, 101, 99], ⟨56, true, (265611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 35, 93, 4, 105, 23, 21], ⟨16, true, (207673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 36, 94, 5, 48, 23, 31], ⟨67, true, (1979/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 89, 38, 6, 17, 91, 14], ⟨468, true, (205259/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 84, 51, 6, 99, 92, 58], ⟨378, true, (28707/250000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (28707/250000)⟩, ⟨468, true, (205259/1000000)⟩, ⟨67, true, (1979/12500)⟩, ⟨16, true, (207673/1000000)⟩, ⟨56, true, (265611/1000000)⟩, ⟨478, true, (208199/1000000)⟩, ⟨467, true, (44921/250000)⟩, ⟨247, true, (257997/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [66, 85, 49, 94, 112, 111, 109], ⟨27, true, (117253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 86, 50, 95, 18, 87, 84], ⟨579, true, (132983/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [65, 83, 44, 7, 100, 20, 98], ⟨127, true, (11109/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 84, 45, 8, 50, 40, 15], ⟨167, true, (159893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 45, 34, 47, 49, 95, 94], ⟨367, true, (57643/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [66, 86, 3, 35, 28, 26, 107], ⟨17, true, (3197/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 87, 4, 36, 98, 65, 50], ⟨137, true, (222987/1000000)⟩⟩, ⟨.polynomial 0, [53, 10, 98], ⟨13, true, (409267/1000000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (409267/1000000)⟩, ⟨137, true, (222987/1000000)⟩, ⟨17, true, (3197/15625)⟩, ⟨367, true, (57643/500000)⟩, ⟨167, true, (159893/1000000)⟩, ⟨127, true, (11109/50000)⟩, ⟨579, true, (132983/1000000)⟩, ⟨27, true, (117253/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (409267/1000000)⟩, ⟨137, true, (222987/1000000)⟩, ⟨17, true, (3197/15625)⟩, ⟨367, true, (57643/500000)⟩, ⟨167, true, (159893/1000000)⟩, ⟨127, true, (11109/50000)⟩, ⟨579, true, (132983/1000000)⟩, ⟨27, true, (117253/1000000)⟩, ⟨378, true, (28707/250000)⟩, ⟨468, true, (205259/1000000)⟩, ⟨67, true, (1979/12500)⟩, ⟨16, true, (207673/1000000)⟩, ⟨56, true, (265611/1000000)⟩, ⟨478, true, (208199/1000000)⟩, ⟨467, true, (44921/250000)⟩, ⟨236, true, (4177/31250)⟩, ⟨678, true, (157239/1000000)⟩, ⟨567, true, (122233/1000000)⟩, ⟨123, true, (105561/250000)⟩, ⟨79, true, (90891/500000)⟩, ⟨568, true, (243673/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43599/250000)⟩, ⟨168, true, (169319/1000000)⟩, ⟨178, true, (154033/1000000)⟩, ⟨157, true, (101787/1000000)⟩, ⟨36, true, (54297/500000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 37, 40, 43, 44, 45, 49, 51, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [26, 10, 3], ⟨37, true, (1911/5000)⟩⟩, ⟨.polynomial 43, [23, 71, 10], ⟨48, true, (94531/200000)⟩⟩, ⟨.polynomial 1, [74, 4, 27], ⟨15, true, (79879/200000)⟩⟩, ⟨.polynomial 44, [15, 73, 23], ⟨58, true, (150571/250000)⟩⟩, ⟨.polynomial 45, [76, 23, 10], ⟨59, true, (81553/200000)⟩⟩, ⟨.polynomial 2, [16, 75, 28], ⟨18, true, (58749/125000)⟩⟩, ⟨.polynomial 46, [16, 76, 22], ⟨78, true, (408559/1000000)⟩⟩, ⟨.polynomial 47, [73, 28, 16], ⟨248, true, (394823/1000000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (394823/1000000)⟩, ⟨78, true, (408559/1000000)⟩, ⟨18, true, (58749/125000)⟩, ⟨59, true, (81553/200000)⟩, ⟨58, true, (150571/250000)⟩, ⟨15, true, (79879/200000)⟩, ⟨48, true, (94531/200000)⟩, ⟨37, true, (1911/5000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [62, 22, 12], ⟨146, true, (432577/1000000)⟩⟩, ⟨.polynomial 4, [63, 22, 33], ⟨148, true, (7113/15625)⟩⟩, ⟨.polynomial 61, [35, 27, 14], ⟨156, true, (383913/1000000)⟩⟩, ⟨.polynomial 5, [86, 81, 85, 23, 54], ⟨36, true, (108597/1000000)⟩⟩, ⟨.polynomial 9, [12, 64, 83, 73, 56], ⟨139, true, (151579/1000000)⟩⟩, ⟨.polynomial 50, [7, 64, 84, 37, 54], ⟨189, true, (34787/250000)⟩⟩, ⟨.polynomial 51, [75, 68, 15, 72, 49], ⟨157, true, (102133/1000000)⟩⟩, ⟨.polynomial 52, [69, 10, 66, 88, 68, 87, 59], ⟨479, true, (49417/500000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (49417/500000)⟩, ⟨157, true, (102133/1000000)⟩, ⟨189, true, (34787/250000)⟩, ⟨139, true, (151579/1000000)⟩, ⟨36, true, (108597/1000000)⟩, ⟨156, true, (383913/1000000)⟩, ⟨148, true, (7113/15625)⟩, ⟨146, true, (432577/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [66, 13, 2, 88, 67, 12, 58], ⟨178, true, (32151/200000)⟩⟩, ⟨.polynomial 16, [84, 87, 8, 93, 83, 11, 62], ⟨126, true, (100711/500000)⟩⟩, ⟨.polynomial 53, [82, 88, 9, 92, 78, 16, 58], ⟨346, true, (807/4000)⟩⟩, ⟨.polynomial 17, [80, 89, 8, 93, 79, 15, 59], ⟨356, true, (8477/40000)⟩⟩, ⟨.polynomial 19, [80, 12, 79, 87, 48, 86, 59], ⟨168, true, (17177/100000)⟩⟩, ⟨.polynomial 20, [101, 81, 87, 21, 98, 85, 59], ⟨46, true, (176939/1000000)⟩⟩, ⟨.polynomial 54, [99, 50, 92, 40, 98, 82, 69], ⟨268, true, (98317/1000000)⟩⟩, ⟨.polynomial 21, [96, 24, 80, 23, 95, 87, 57], ⟨47, true, (82089/500000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (82089/500000)⟩, ⟨268, true, (98317/1000000)⟩, ⟨46, true, (176939/1000000)⟩, ⟨168, true, (17177/100000)⟩, ⟨356, true, (8477/40000)⟩, ⟨346, true, (807/4000)⟩, ⟨126, true, (100711/500000)⟩, ⟨178, true, (32151/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [36, 52, 94, 85, 20, 84, 71], ⟨568, true, (4921/20000)⟩⟩, ⟨.polynomial 24, [100, 79, 97, 89, 24, 83, 71], ⟨357, true, (46407/200000)⟩⟩, ⟨.polynomial 25, [98, 16, 19, 84, 22, 80, 72], ⟨578, true, (197623/1000000)⟩⟩, ⟨.polynomial 62, [24, 77, 21, 33, 23, 78, 58], ⟨79, true, (96013/500000)⟩⟩, ⟨.polynomial 55, [89, 78, 56, 34, 57, 79, 59], ⟨379, true, (14417/125000)⟩⟩, ⟨.polynomial 31, [17, 40, 89], ⟨13, true, (40927/100000)⟩⟩, ⟨.polynomial 57, [6, 32, 84], ⟨14, true, (230893/500000)⟩⟩, ⟨.polynomial 32, [9, 101, 40], ⟨48, true, (237599/500000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (237599/500000)⟩, ⟨14, true, (230893/500000)⟩, ⟨13, true, (40927/100000)⟩, ⟨379, true, (14417/125000)⟩, ⟨79, true, (96013/500000)⟩, ⟨578, true, (197623/1000000)⟩, ⟨357, true, (46407/200000)⟩, ⟨568, true, (4921/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [104, 34, 17], ⟨15, true, (399741/1000000)⟩⟩, ⟨.polynomial 34, [105, 5, 39], ⟨59, true, (418009/1000000)⟩⟩, ⟨.polynomial 35, [45, 104, 13], ⟨18, true, (472443/1000000)⟩⟩, ⟨.polynomial 58, [50, 101, 16], ⟨234, true, (214207/500000)⟩⟩, ⟨.polynomial 36, [102, 13, 45], ⟨248, true, (12393/31250)⟩⟩, ⟨.polynomial 59, [19, 14, 16], ⟨128, true, (471509/1000000)⟩⟩, ⟨.polynomial 38, [12, 9, 44], ⟨359, true, (240177/500000)⟩⟩, ⟨.polynomial 39, [93, 52, 22], ⟨148, true, (230977/500000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (230977/500000)⟩, ⟨359, true, (240177/500000)⟩, ⟨128, true, (471509/1000000)⟩, ⟨248, true, (12393/31250)⟩, ⟨234, true, (214207/500000)⟩, ⟨18, true, (472443/1000000)⟩, ⟨59, true, (418009/1000000)⟩, ⟨15, true, (399741/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [53, 24, 90], ⟨489, true, (400033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [90, 22, 19, 29, 113, 15, 98], ⟨567, true, (4951/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 22, 54, 30, 113, 29, 94], ⟨169, true, (110751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 103, 54, 31, 11, 105, 3], ⟨468, true, (41513/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 104, 55, 32, 37, 52, 27], ⟨678, true, (6551/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [91, 99, 47, 21, 11, 100, 97], ⟨579, true, (133141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [91, 2, 116, 24, 127, 10, 115], ⟨236, true, (67213/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [91, 32, 49, 119, 127, 115, 114], ⟨247, true, (258213/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (258213/1000000)⟩, ⟨236, true, (67213/500000)⟩, ⟨579, true, (133141/1000000)⟩, ⟨678, true, (6551/40000)⟩, ⟨468, true, (41513/200000)⟩, ⟨169, true, (110751/1000000)⟩, ⟨567, true, (4951/40000)⟩, ⟨489, true, (400033/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (258213/1000000)⟩, ⟨236, true, (67213/500000)⟩, ⟨579, true, (133141/1000000)⟩, ⟨678, true, (6551/40000)⟩, ⟨169, true, (110751/1000000)⟩, ⟨567, true, (4951/40000)⟩, ⟨489, true, (400033/1000000)⟩, ⟨148, true, (230977/500000)⟩, ⟨359, true, (240177/500000)⟩, ⟨128, true, (471509/1000000)⟩, ⟨248, true, (12393/31250)⟩, ⟨18, true, (472443/1000000)⟩, ⟨15, true, (399741/1000000)⟩, ⟨48, true, (237599/500000)⟩, ⟨14, true, (230893/500000)⟩, ⟨13, true, (40927/100000)⟩, ⟨79, true, (96013/500000)⟩, ⟨578, true, (197623/1000000)⟩, ⟨568, true, (4921/20000)⟩, ⟨47, true, (82089/500000)⟩, ⟨268, true, (98317/1000000)⟩, ⟨46, true, (176939/1000000)⟩, ⟨168, true, (17177/100000)⟩, ⟨356, true, (8477/40000)⟩, ⟨346, true, (807/4000)⟩, ⟨126, true, (100711/500000)⟩, ⟨178, true, (32151/200000)⟩, ⟨479, true, (49417/500000)⟩, ⟨157, true, (102133/1000000)⟩, ⟨139, true, (151579/1000000)⟩, ⟨36, true, (108597/1000000)⟩, ⟨146, true, (432577/1000000)⟩, ⟨78, true, (408559/1000000)⟩, ⟨137, true, (222987/1000000)⟩, ⟨17, true, (3197/15625)⟩, ⟨127, true, (11109/50000)⟩, ⟨27, true, (117253/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 41, 49, 50, 53, 55, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 28, 34, 81, 21, 37, 31], ⟨467, true, (9149/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [52, 3, 17, 82, 14, 66, 7], ⟨478, true, (42673/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 26, 77, 3, 90, 86, 84], ⟨56, true, (33203/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [51, 27, 78, 4, 90, 18, 17], ⟨16, true, (212679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 73, 29, 5, 14, 75, 11], ⟨468, true, (8437/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 68, 40, 5, 83, 76, 43], ⟨378, true, (114847/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 1, 26, 81, 42, 25, 38], ⟨67, true, (165291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [51, 70, 40, 79, 97, 96, 94], ⟨27, true, (29381/250000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (29381/250000)⟩, ⟨67, true, (165291/1000000)⟩, ⟨378, true, (114847/1000000)⟩, ⟨468, true, (8437/40000)⟩, ⟨16, true, (212679/1000000)⟩, ⟨56, true, (33203/125000)⟩, ⟨478, true, (42673/200000)⟩, ⟨467, true, (9149/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 71, 41, 80, 16, 72, 69], ⟨579, true, (1341/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [50, 68, 36, 7, 85, 18, 83], ⟨127, true, (45219/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 69, 37, 8, 41, 32, 14], ⟨167, true, (41003/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 37, 28, 39, 34, 80, 79], ⟨367, true, (14573/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [51, 71, 3, 29, 24, 23, 92], ⟨17, true, (209219/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 72, 4, 30, 83, 51, 42], ⟨137, true, (112357/500000)⟩⟩, ⟨.polynomial 0, [44, 10, 83], ⟨13, true, (103569/250000)⟩⟩, ⟨.polynomial 42, [45, 8, 3], ⟨37, true, (48809/125000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (48809/125000)⟩, ⟨13, true, (103569/250000)⟩, ⟨137, true, (112357/500000)⟩, ⟨17, true, (209219/1000000)⟩, ⟨367, true, (14573/125000)⟩, ⟨167, true, (41003/250000)⟩, ⟨127, true, (45219/200000)⟩, ⟨579, true, (1341/10000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [37, 95, 11], ⟨48, true, (15027/31250)⟩⟩, ⟨.polynomial 1, [98, 4, 45], ⟨15, true, (6318/15625)⟩⟩, ⟨.polynomial 44, [15, 97, 36], ⟨58, true, (302337/500000)⟩⟩, ⟨.polynomial 45, [100, 35, 10], ⟨59, true, (209563/500000)⟩⟩, ⟨.polynomial 2, [16, 99, 42], ⟨18, true, (477449/1000000)⟩⟩, ⟨.polynomial 46, [14, 100, 24], ⟨78, true, (211033/500000)⟩⟩, ⟨.polynomial 3, [23, 47, 91], ⟨123, true, (26803/62500)⟩⟩, ⟨.polynomial 47, [98, 43, 18], ⟨248, true, (201121/500000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (201121/500000)⟩, ⟨123, true, (26803/62500)⟩, ⟨78, true, (211033/500000)⟩, ⟨18, true, (477449/1000000)⟩, ⟨59, true, (209563/500000)⟩, ⟨58, true, (302337/500000)⟩, ⟨15, true, (6318/15625)⟩, ⟨48, true, (15027/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨248, true, (201121/500000)⟩, ⟨123, true, (26803/62500)⟩, ⟨78, true, (211033/500000)⟩, ⟨18, true, (477449/1000000)⟩, ⟨59, true, (209563/500000)⟩, ⟨58, true, (302337/500000)⟩, ⟨15, true, (6318/15625)⟩, ⟨48, true, (15027/31250)⟩, ⟨37, true, (48809/125000)⟩, ⟨13, true, (103569/250000)⟩, ⟨137, true, (112357/500000)⟩, ⟨17, true, (209219/1000000)⟩, ⟨167, true, (41003/250000)⟩, ⟨127, true, (45219/200000)⟩, ⟨579, true, (1341/10000)⟩, ⟨27, true, (29381/250000)⟩, ⟨378, true, (114847/1000000)⟩, ⟨468, true, (8437/40000)⟩, ⟨16, true, (212679/1000000)⟩, ⟨56, true, (33203/125000)⟩, ⟨478, true, (42673/200000)⟩, ⟨467, true, (9149/50000)⟩, ⟨236, true, (67213/500000)⟩, ⟨567, true, (4951/40000)⟩, ⟨178, true, (32151/200000)⟩, ⟨157, true, (102133/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 29, 50, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 48, [52, 21, 12], ⟨146, true, (54999/125000)⟩⟩, ⟨.polynomial 4, [53, 21, 25], ⟨148, true, (5839/12500)⟩⟩, ⟨.polynomial 61, [27, 25, 14], ⟨156, true, (2437/6250)⟩⟩, ⟨.polynomial 5, [76, 71, 75, 22, 44], ⟨36, true, (54299/500000)⟩⟩, ⟨.polynomial 9, [13, 54, 73, 63, 46], ⟨139, true, (30457/200000)⟩⟩, ⟨.polynomial 50, [8, 54, 74, 29, 44], ⟨189, true, (142309/1000000)⟩⟩, ⟨.polynomial 51, [65, 58, 16, 62, 39], ⟨157, true, (102377/1000000)⟩⟩, ⟨.polynomial 52, [59, 11, 56, 78, 58, 77, 49], ⟨479, true, (20087/200000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (20087/200000)⟩, ⟨157, true, (102377/1000000)⟩, ⟨189, true, (142309/1000000)⟩, ⟨139, true, (30457/200000)⟩, ⟨36, true, (54299/500000)⟩, ⟨156, true, (2437/6250)⟩, ⟨148, true, (5839/12500)⟩, ⟨146, true, (54999/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [56, 14, 2, 78, 57, 13, 48], ⟨178, true, (40559/250000)⟩⟩, ⟨.polynomial 16, [74, 77, 8, 83, 73, 12, 52], ⟨126, true, (203409/1000000)⟩⟩, ⟨.polynomial 53, [72, 78, 9, 82, 68, 17, 48], ⟨346, true, (203831/1000000)⟩⟩, ⟨.polynomial 17, [70, 79, 8, 83, 69, 16, 49], ⟨356, true, (53271/250000)⟩⟩, ⟨.polynomial 19, [70, 12, 69, 77, 39, 76, 49], ⟨168, true, (34563/200000)⟩⟩, ⟨.polynomial 20, [91, 71, 77, 22, 88, 75, 49], ⟨46, true, (35529/200000)⟩⟩, ⟨.polynomial 54, [89, 41, 82, 15, 88, 72, 59], ⟨268, true, (99247/1000000)⟩⟩, ⟨.polynomial 21, [86, 25, 70, 24, 85, 77, 47], ⟨47, true, (33021/200000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (33021/200000)⟩, ⟨268, true, (99247/1000000)⟩, ⟨46, true, (35529/200000)⟩, ⟨168, true, (34563/200000)⟩, ⟨356, true, (53271/250000)⟩, ⟨346, true, (203831/1000000)⟩, ⟨126, true, (203409/1000000)⟩, ⟨178, true, (40559/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [35, 43, 84, 75, 21, 74, 61], ⟨568, true, (24639/100000)⟩⟩, ⟨.polynomial 24, [90, 69, 87, 79, 25, 73, 61], ⟨357, true, (14587/62500)⟩⟩, ⟨.polynomial 25, [88, 16, 20, 74, 23, 70, 62], ⟨578, true, (100801/500000)⟩⟩, ⟨.polynomial 62, [25, 67, 22, 33, 24, 68, 48], ⟨79, true, (779/4000)⟩⟩, ⟨.polynomial 31, [16, 38, 78], ⟨13, true, (414277/1000000)⟩⟩, ⟨.polynomial 57, [5, 32, 73], ⟨14, true, (116831/250000)⟩⟩, ⟨.polynomial 32, [8, 90, 39], ⟨48, true, (48157/100000)⟩⟩, ⟨.polynomial 33, [93, 34, 16], ⟨15, true, (101149/250000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (101149/250000)⟩, ⟨48, true, (48157/100000)⟩, ⟨14, true, (116831/250000)⟩, ⟨13, true, (414277/1000000)⟩, ⟨79, true, (779/4000)⟩, ⟨578, true, (100801/500000)⟩, ⟨357, true, (14587/62500)⟩, ⟨568, true, (24639/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [42, 92, 11], ⟨18, true, (239247/500000)⟩⟩, ⟨.polynomial 58, [47, 89, 14], ⟨234, true, (431257/1000000)⟩⟩, ⟨.polynomial 36, [90, 11, 43], ⟨248, true, (100793/250000)⟩⟩, ⟨.polynomial 59, [17, 12, 14], ⟨128, true, (475471/1000000)⟩⟩, ⟨.polynomial 39, [80, 48, 19], ⟨148, true, (468601/1000000)⟩⟩, ⟨.polynomial 40, [49, 21, 77], ⟨489, true, (1017/2500)⟩⟩, ⟨.polynomial 63, [11, 44, 78], ⟨589, true, (214351/500000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (431257/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (431257/1000000)⟩, ⟨589, true, (214351/500000)⟩, ⟨489, true, (1017/2500)⟩, ⟨148, true, (468601/1000000)⟩, ⟨128, true, (475471/1000000)⟩, ⟨248, true, (100793/250000)⟩, ⟨234, true, (431257/1000000)⟩, ⟨18, true, (239247/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 21, 18, 28, 102, 14, 87], ⟨567, true, (124199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 21, 52, 29, 102, 28, 83], ⟨169, true, (55483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 92, 52, 30, 36, 50, 25], ⟨678, true, (33187/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [78, 52, 103, 21, 114, 9, 102], ⟨236, true, (134777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [78, 29, 47, 106, 114, 102, 101], ⟨247, true, (258279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 30, 48, 107, 23, 63, 36], ⟨467, true, (3683/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [78, 52, 18, 108, 15, 92, 8], ⟨478, true, (216169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 28, 103, 3, 116, 112, 110], ⟨56, true, (26563/100000)⟩⟩]
def state30 : List Endpoint := [⟨56, true, (26563/100000)⟩, ⟨478, true, (216169/1000000)⟩, ⟨467, true, (3683/20000)⟩, ⟨247, true, (258279/1000000)⟩, ⟨236, true, (134777/1000000)⟩, ⟨678, true, (33187/200000)⟩, ⟨169, true, (55483/500000)⟩, ⟨567, true, (124199/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 29, 104, 4, 116, 19, 18], ⟨16, true, (26839/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [77, 99, 31, 5, 14, 101, 12], ⟨468, true, (6669/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 94, 55, 5, 109, 102, 69], ⟨378, true, (28713/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [77, 1, 28, 107, 58, 27, 45], ⟨67, true, (20949/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [77, 96, 54, 105, 123, 122, 120], ⟨27, true, (58857/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [76, 36, 6, 97, 98, 95, 14], ⟨579, true, (134461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [76, 94, 38, 7, 111, 18, 109], ⟨127, true, (113791/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [77, 95, 39, 8, 46, 34, 13], ⟨167, true, (82743/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (82743/500000)⟩, ⟨127, true, (113791/500000)⟩, ⟨579, true, (134461/1000000)⟩, ⟨27, true, (58857/500000)⟩, ⟨67, true, (20949/125000)⟩, ⟨378, true, (28713/250000)⟩, ⟨468, true, (6669/31250)⟩, ⟨16, true, (26839/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (82743/500000)⟩, ⟨127, true, (113791/500000)⟩, ⟨579, true, (134461/1000000)⟩, ⟨27, true, (58857/500000)⟩, ⟨67, true, (20949/125000)⟩, ⟨378, true, (28713/250000)⟩, ⟨468, true, (6669/31250)⟩, ⟨16, true, (26839/125000)⟩, ⟨56, true, (26563/100000)⟩, ⟨478, true, (216169/1000000)⟩, ⟨467, true, (3683/20000)⟩, ⟨236, true, (134777/1000000)⟩, ⟨678, true, (33187/200000)⟩, ⟨567, true, (124199/1000000)⟩, ⟨123, true, (431257/1000000)⟩, ⟨18, true, (239247/500000)⟩, ⟨15, true, (101149/250000)⟩, ⟨79, true, (779/4000)⟩, ⟨578, true, (100801/500000)⟩, ⟨568, true, (24639/100000)⟩, ⟨268, true, (99247/1000000)⟩, ⟨46, true, (35529/200000)⟩, ⟨168, true, (34563/200000)⟩, ⟨356, true, (53271/250000)⟩, ⟨178, true, (40559/250000)⟩, ⟨157, true, (102377/1000000)⟩, ⟨139, true, (30457/200000)⟩, ⟨36, true, (54299/500000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 23, 24, 28, 29, 31, 33, 34, 35, 36, 39, 41, 43, 44, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 24, 18, 25, 23, 60, 59], ⟨367, true, (117033/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [31, 51, 3, 19, 17, 16, 72], ⟨17, true, (211271/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [32, 52, 4, 20, 63, 31, 28], ⟨137, true, (225193/1000000)⟩⟩, ⟨.polynomial 0, [30, 10, 63], ⟨13, true, (41631/100000)⟩⟩, ⟨.polynomial 42, [31, 8, 3], ⟨37, true, (393223/1000000)⟩⟩, ⟨.polynomial 43, [26, 75, 11], ⟨48, true, (484053/1000000)⟩⟩, ⟨.polynomial 1, [78, 4, 31], ⟨15, true, (50831/125000)⟩⟩, ⟨.polynomial 44, [15, 77, 26], ⟨58, true, (30251/50000)⟩⟩]
def state32 : List Endpoint := [⟨58, true, (30251/50000)⟩, ⟨15, true, (50831/125000)⟩, ⟨48, true, (484053/1000000)⟩, ⟨37, true, (393223/1000000)⟩, ⟨13, true, (41631/100000)⟩, ⟨137, true, (225193/1000000)⟩, ⟨17, true, (211271/1000000)⟩, ⟨367, true, (117033/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [80, 25, 10], ⟨59, true, (422211/1000000)⟩⟩, ⟨.polynomial 2, [16, 79, 31], ⟨18, true, (480527/1000000)⟩⟩, ⟨.polynomial 46, [14, 80, 22], ⟨78, true, (426527/1000000)⟩⟩, ⟨.polynomial 47, [77, 31, 17], ⟨248, true, (81131/200000)⟩⟩, ⟨.polynomial 48, [66, 22, 12], ⟨146, true, (110659/250000)⟩⟩, ⟨.polynomial 4, [67, 22, 37], ⟨148, true, (94281/200000)⟩⟩, ⟨.polynomial 61, [39, 27, 14], ⟨156, true, (196031/500000)⟩⟩, ⟨.polynomial 5, [90, 85, 89, 23, 58], ⟨36, true, (108599/1000000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (108599/1000000)⟩, ⟨156, true, (196031/500000)⟩, ⟨148, true, (94281/200000)⟩, ⟨146, true, (110659/250000)⟩, ⟨248, true, (81131/200000)⟩, ⟨78, true, (426527/1000000)⟩, ⟨18, true, (480527/1000000)⟩, ⟨59, true, (422211/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 9, [12, 68, 87, 77, 60], ⟨139, true, (38143/250000)⟩⟩, ⟨.polynomial 50, [7, 68, 88, 41, 58], ⟨189, true, (71663/500000)⟩⟩, ⟨.polynomial 51, [79, 72, 15, 76, 53], ⟨157, true, (25611/250000)⟩⟩, ⟨.polynomial 52, [73, 10, 70, 92, 72, 91, 63], ⟨479, true, (100869/1000000)⟩⟩, ⟨.polynomial 15, [70, 13, 2, 92, 71, 12, 62], ⟨178, true, (162751/1000000)⟩⟩, ⟨.polynomial 16, [88, 91, 8, 97, 87, 11, 66], ⟨126, true, (20417/100000)⟩⟩, ⟨.polynomial 53, [86, 92, 9, 96, 82, 16, 62], ⟨346, true, (40921/200000)⟩⟩, ⟨.polynomial 17, [84, 93, 8, 97, 83, 15, 63], ⟨356, true, (42687/200000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (42687/200000)⟩, ⟨346, true, (40921/200000)⟩, ⟨126, true, (20417/100000)⟩, ⟨178, true, (162751/1000000)⟩, ⟨479, true, (100869/1000000)⟩, ⟨157, true, (25611/250000)⟩, ⟨189, true, (71663/500000)⟩, ⟨139, true, (38143/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [84, 12, 83, 91, 53, 90, 63], ⟨168, true, (10831/62500)⟩⟩, ⟨.polynomial 20, [105, 85, 91, 21, 102, 89, 63], ⟨46, true, (177931/1000000)⟩⟩, ⟨.polynomial 54, [103, 55, 96, 40, 102, 86, 73], ⟨268, true, (99587/1000000)⟩⟩, ⟨.polynomial 21, [100, 24, 84, 23, 99, 91, 61], ⟨47, true, (16543/100000)⟩⟩, ⟨.polynomial 23, [36, 57, 98, 89, 20, 88, 75], ⟨568, true, (246441/1000000)⟩⟩, ⟨.polynomial 24, [104, 83, 101, 93, 24, 87, 75], ⟨357, true, (233843/1000000)⟩⟩, ⟨.polynomial 25, [102, 16, 19, 88, 22, 84, 76], ⟨578, true, (101453/500000)⟩⟩, ⟨.polynomial 62, [24, 81, 21, 33, 23, 82, 62], ⟨79, true, (3059/15625)⟩⟩]
def state35 : List Endpoint := [⟨79, true, (3059/15625)⟩, ⟨578, true, (101453/500000)⟩, ⟨357, true, (233843/1000000)⟩, ⟨568, true, (246441/1000000)⟩, ⟨47, true, (16543/100000)⟩, ⟨268, true, (99587/1000000)⟩, ⟨46, true, (177931/1000000)⟩, ⟨168, true, (10831/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨79, true, (3059/15625)⟩, ⟨578, true, (101453/500000)⟩, ⟨357, true, (233843/1000000)⟩, ⟨568, true, (246441/1000000)⟩, ⟨47, true, (16543/100000)⟩, ⟨268, true, (99587/1000000)⟩, ⟨46, true, (177931/1000000)⟩, ⟨168, true, (10831/62500)⟩, ⟨356, true, (42687/200000)⟩, ⟨346, true, (40921/200000)⟩, ⟨126, true, (20417/100000)⟩, ⟨178, true, (162751/1000000)⟩, ⟨479, true, (100869/1000000)⟩, ⟨157, true, (25611/250000)⟩, ⟨139, true, (38143/250000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨146, true, (110659/250000)⟩, ⟨78, true, (426527/1000000)⟩, ⟨137, true, (225193/1000000)⟩, ⟨17, true, (211271/1000000)⟩, ⟨127, true, (113791/500000)⟩, ⟨579, true, (134461/1000000)⟩, ⟨27, true, (58857/500000)⟩, ⟨378, true, (28713/250000)⟩, ⟨468, true, (6669/31250)⟩, ⟨16, true, (26839/125000)⟩, ⟨56, true, (26563/100000)⟩, ⟨478, true, (216169/1000000)⟩, ⟨236, true, (134777/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 29, 30, 33, 34, 35, 37, 38, 39, 40, 41, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [15, 25, 60], ⟨13, true, (416311/1000000)⟩⟩, ⟨.polynomial 57, [5, 20, 55], ⟨14, true, (469701/1000000)⟩⟩, ⟨.polynomial 32, [8, 72, 26], ⟨48, true, (484339/1000000)⟩⟩, ⟨.polynomial 33, [75, 22, 16], ⟨15, true, (81343/200000)⟩⟩, ⟨.polynomial 35, [29, 74, 11], ⟨18, true, (30063/62500)⟩⟩, ⟨.polynomial 58, [33, 71, 14], ⟨234, true, (216191/500000)⟩⟩, ⟨.polynomial 36, [72, 11, 30], ⟨248, true, (81199/200000)⟩⟩, ⟨.polynomial 59, [17, 12, 14], ⟨128, true, (477053/1000000)⟩⟩]
def state36 : List Endpoint := [⟨128, true, (477053/1000000)⟩, ⟨248, true, (81199/200000)⟩, ⟨234, true, (216191/500000)⟩, ⟨18, true, (30063/62500)⟩, ⟨15, true, (81343/200000)⟩, ⟨48, true, (484339/1000000)⟩, ⟨14, true, (469701/1000000)⟩, ⟨13, true, (416311/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [62, 35, 19], ⟨148, true, (5899/12500)⟩⟩, ⟨.polynomial 40, [36, 21, 59], ⟨489, true, (205019/500000)⟩⟩, ⟨.polynomial 63, [11, 31, 60], ⟨589, true, (430367/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (216191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [61, 21, 18, 27, 84, 14, 69], ⟨567, true, (2487/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 21, 39, 28, 84, 27, 65], ⟨169, true, (111053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 74, 39, 29, 31, 37, 25], ⟨678, true, (41663/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [60, 39, 85, 21, 96, 9, 84], ⟨236, true, (33729/250000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (33729/250000)⟩, ⟨678, true, (41663/250000)⟩, ⟨169, true, (111053/1000000)⟩, ⟨567, true, (2487/20000)⟩, ⟨123, true, (216191/500000)⟩, ⟨589, true, (430367/1000000)⟩, ⟨489, true, (205019/500000)⟩, ⟨148, true, (5899/12500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 29, 35, 88, 96, 84, 83], ⟨247, true, (64577/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 30, 36, 89, 23, 46, 33], ⟨467, true, (184571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [61, 39, 18, 90, 15, 74, 8], ⟨478, true, (108701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 28, 85, 3, 98, 94, 92], ⟨56, true, (265633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 29, 86, 4, 98, 19, 18], ⟨16, true, (215563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 81, 31, 5, 14, 83, 12], ⟨468, true, (214563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 76, 42, 5, 91, 84, 52], ⟨378, true, (22971/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [60, 1, 28, 89, 45, 27, 40], ⟨67, true, (168429/1000000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (168429/1000000)⟩, ⟨378, true, (22971/200000)⟩, ⟨468, true, (214563/1000000)⟩, ⟨16, true, (215563/1000000)⟩, ⟨56, true, (265633/1000000)⟩, ⟨478, true, (108701/500000)⟩, ⟨467, true, (184571/1000000)⟩, ⟨247, true, (64577/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [60, 78, 42, 87, 105, 104, 102], ⟨27, true, (58883/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [59, 36, 6, 79, 80, 77, 14], ⟨579, true, (134667/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 76, 38, 7, 93, 18, 91], ⟨127, true, (7127/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 77, 39, 8, 43, 34, 13], ⟨167, true, (20753/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 39, 29, 41, 36, 88, 87], ⟨367, true, (5859/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [60, 79, 3, 30, 25, 24, 100], ⟨17, true, (212171/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 80, 4, 31, 91, 60, 44], ⟨137, true, (225389/1000000)⟩⟩, ⟨.polynomial 0, [46, 10, 91], ⟨13, true, (208581/500000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (208581/500000)⟩, ⟨137, true, (225389/1000000)⟩, ⟨17, true, (212171/1000000)⟩, ⟨367, true, (5859/50000)⟩, ⟨167, true, (20753/125000)⟩, ⟨127, true, (7127/31250)⟩, ⟨579, true, (134667/1000000)⟩, ⟨27, true, (58883/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (208581/500000)⟩, ⟨137, true, (225389/1000000)⟩, ⟨17, true, (212171/1000000)⟩, ⟨367, true, (5859/50000)⟩, ⟨167, true, (20753/125000)⟩, ⟨127, true, (7127/31250)⟩, ⟨579, true, (134667/1000000)⟩, ⟨27, true, (58883/500000)⟩, ⟨67, true, (168429/1000000)⟩, ⟨378, true, (22971/200000)⟩, ⟨468, true, (214563/1000000)⟩, ⟨16, true, (215563/1000000)⟩, ⟨56, true, (265633/1000000)⟩, ⟨478, true, (108701/500000)⟩, ⟨467, true, (184571/1000000)⟩, ⟨236, true, (33729/250000)⟩, ⟨678, true, (41663/250000)⟩, ⟨567, true, (2487/20000)⟩, ⟨123, true, (216191/500000)⟩, ⟨79, true, (3059/15625)⟩, ⟨568, true, (246441/1000000)⟩, ⟨268, true, (99587/1000000)⟩, ⟨46, true, (177931/1000000)⟩, ⟨168, true, (10831/62500)⟩, ⟨178, true, (162751/1000000)⟩, ⟨157, true, (25611/250000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 32, 35, 37, 38, 39, 43, 45, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [26, 8, 3], ⟨37, true, (12319/31250)⟩⟩, ⟨.polynomial 43, [23, 68, 11], ⟨48, true, (242747/500000)⟩⟩, ⟨.polynomial 1, [71, 4, 27], ⟨15, true, (81523/200000)⟩⟩, ⟨.polynomial 44, [15, 70, 23], ⟨58, true, (302537/500000)⟩⟩, ⟨.polynomial 45, [73, 23, 10], ⟨59, true, (423443/1000000)⟩⟩, ⟨.polynomial 2, [16, 72, 28], ⟨18, true, (481859/1000000)⟩⟩, ⟨.polynomial 46, [14, 73, 22], ⟨78, true, (428081/1000000)⟩⟩, ⟨.polynomial 47, [70, 28, 17], ⟨248, true, (8143/20000)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (8143/20000)⟩, ⟨78, true, (428081/1000000)⟩, ⟨18, true, (481859/1000000)⟩, ⟨59, true, (423443/1000000)⟩, ⟨58, true, (302537/500000)⟩, ⟨15, true, (81523/200000)⟩, ⟨48, true, (242747/500000)⟩, ⟨37, true, (12319/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [60, 22, 12], ⟨146, true, (88719/200000)⟩⟩, ⟨.polynomial 4, [61, 22, 33], ⟨148, true, (473153/1000000)⟩⟩, ⟨.polynomial 61, [35, 27, 14], ⟨156, true, (196409/500000)⟩⟩, ⟨.polynomial 9, [11, 61, 79, 70, 53], ⟨139, true, (38173/250000)⟩⟩, ⟨.polynomial 50, [6, 61, 80, 36, 52], ⟨189, true, (71869/500000)⟩⟩, ⟨.polynomial 51, [72, 65, 14, 69, 47], ⟨157, true, (12809/125000)⟩⟩, ⟨.polynomial 52, [66, 9, 63, 84, 65, 83, 56], ⟨479, true, (101043/1000000)⟩⟩, ⟨.polynomial 15, [63, 12, 2, 84, 64, 11, 56], ⟨178, true, (162953/1000000)⟩⟩]
def state41 : List Endpoint := [⟨178, true, (162953/1000000)⟩, ⟨479, true, (101043/1000000)⟩, ⟨157, true, (12809/125000)⟩, ⟨189, true, (71869/500000)⟩, ⟨139, true, (38173/250000)⟩, ⟨156, true, (196409/500000)⟩, ⟨148, true, (473153/1000000)⟩, ⟨146, true, (88719/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [80, 83, 7, 89, 79, 10, 59], ⟨126, true, (25559/125000)⟩⟩, ⟨.polynomial 53, [79, 84, 8, 88, 75, 15, 56], ⟨346, true, (204921/1000000)⟩⟩, ⟨.polynomial 17, [77, 85, 7, 89, 76, 14, 57], ⟨356, true, (213551/1000000)⟩⟩, ⟨.polynomial 19, [77, 11, 76, 83, 47, 82, 57], ⟨168, true, (173507/1000000)⟩⟩, ⟨.polynomial 20, [97, 78, 83, 20, 94, 82, 57], ⟨46, true, (178051/1000000)⟩⟩, ⟨.polynomial 54, [95, 49, 88, 39, 94, 79, 66], ⟨268, true, (19949/200000)⟩⟩, ⟨.polynomial 21, [92, 23, 77, 22, 91, 84, 55], ⟨47, true, (82783/500000)⟩⟩, ⟨.polynomial 23, [35, 51, 90, 82, 19, 81, 68], ⟨568, true, (246449/1000000)⟩⟩]
def state42 : List Endpoint := [⟨568, true, (246449/1000000)⟩, ⟨47, true, (82783/500000)⟩, ⟨268, true, (19949/200000)⟩, ⟨46, true, (178051/1000000)⟩, ⟨168, true, (173507/1000000)⟩, ⟨356, true, (213551/1000000)⟩, ⟨346, true, (204921/1000000)⟩, ⟨126, true, (25559/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [96, 76, 93, 86, 23, 80, 68], ⟨357, true, (58501/250000)⟩⟩, ⟨.polynomial 25, [94, 15, 18, 81, 21, 77, 69], ⟨578, true, (203383/1000000)⟩⟩, ⟨.polynomial 62, [23, 74, 20, 32, 22, 75, 56], ⟨79, true, (196237/1000000)⟩⟩, ⟨.polynomial 57, [4, 29, 79], ⟨14, true, (470737/1000000)⟩⟩, ⟨.polynomial 32, [7, 95, 38], ⟨48, true, (242807/500000)⟩⟩, ⟨.polynomial 33, [98, 31, 15], ⟨15, true, (407643/1000000)⟩⟩, ⟨.polynomial 35, [41, 97, 10], ⟨18, true, (48207/100000)⟩⟩, ⟨.polynomial 58, [46, 94, 13], ⟨234, true, (432837/1000000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (432837/1000000)⟩, ⟨18, true, (48207/100000)⟩, ⟨15, true, (407643/1000000)⟩, ⟨48, true, (242807/500000)⟩, ⟨14, true, (470737/1000000)⟩, ⟨79, true, (196237/1000000)⟩, ⟨578, true, (203383/1000000)⟩, ⟨357, true, (58501/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 36, [95, 10, 42], ⟨248, true, (101827/250000)⟩⟩, ⟨.polynomial 39, [85, 46, 17], ⟨148, true, (94671/200000)⟩⟩, ⟨.polynomial 40, [47, 19, 82], ⟨489, true, (82289/200000)⟩⟩, ⟨.polynomial 63, [9, 41, 83], ⟨589, true, (8621/20000)⟩⟩, ⟨.polynomial 60, [4], ⟨123, true, (432837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 19, 16, 63, 106, 12, 92], ⟨567, true, (124407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 19, 50, 64, 106, 26, 88], ⟨169, true, (11109/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 97, 50, 65, 32, 48, 23], ⟨678, true, (83453/500000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (83453/500000)⟩, ⟨169, true, (11109/100000)⟩, ⟨567, true, (124407/1000000)⟩, ⟨123, true, (432837/1000000)⟩, ⟨589, true, (8621/20000)⟩, ⟨489, true, (82289/200000)⟩, ⟨148, true, (94671/200000)⟩, ⟨248, true, (101827/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [83, 50, 107, 19, 118, 8, 106], ⟨236, true, (33743/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [83, 27, 43, 110, 118, 106, 105], ⟨247, true, (258321/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [84, 28, 44, 111, 21, 69, 33], ⟨467, true, (184727/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [84, 49, 16, 112, 14, 97, 8], ⟨478, true, (217983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [82, 26, 107, 3, 120, 116, 114], ⟨56, true, (132817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [83, 27, 108, 4, 120, 45, 17], ⟨16, true, (215927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [83, 104, 29, 5, 13, 106, 12], ⟨468, true, (107537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [83, 99, 52, 5, 113, 107, 75], ⟨378, true, (14357/125000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (14357/125000)⟩, ⟨468, true, (107537/500000)⟩, ⟨16, true, (215927/1000000)⟩, ⟨56, true, (132817/500000)⟩, ⟨478, true, (217983/1000000)⟩, ⟨467, true, (184727/1000000)⟩, ⟨247, true, (258321/1000000)⟩, ⟨236, true, (33743/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨378, true, (14357/125000)⟩, ⟨468, true, (107537/500000)⟩, ⟨16, true, (215927/1000000)⟩, ⟨56, true, (132817/500000)⟩, ⟨478, true, (217983/1000000)⟩, ⟨467, true, (184727/1000000)⟩, ⟨236, true, (33743/250000)⟩, ⟨678, true, (83453/500000)⟩, ⟨169, true, (11109/100000)⟩, ⟨567, true, (124407/1000000)⟩, ⟨123, true, (432837/1000000)⟩, ⟨589, true, (8621/20000)⟩, ⟨18, true, (48207/100000)⟩, ⟨15, true, (407643/1000000)⟩, ⟨79, true, (196237/1000000)⟩, ⟨578, true, (203383/1000000)⟩, ⟨568, true, (246449/1000000)⟩, ⟨47, true, (82783/500000)⟩, ⟨268, true, (19949/200000)⟩, ⟨46, true, (178051/1000000)⟩, ⟨168, true, (173507/1000000)⟩, ⟨356, true, (213551/1000000)⟩, ⟨178, true, (162953/1000000)⟩, ⟨479, true, (101043/1000000)⟩, ⟨157, true, (12809/125000)⟩, ⟨139, true, (38173/250000)⟩, ⟨146, true, (88719/200000)⟩, ⟨78, true, (428081/1000000)⟩, ⟨137, true, (225389/1000000)⟩, ⟨27, true, (58883/500000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 39, 41, 49, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [39, 1, 18, 66, 29, 17, 27], ⟨67, true, (42179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [39, 56, 29, 65, 80, 79, 78], ⟨27, true, (29447/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [38, 24, 6, 57, 58, 55, 13], ⟨579, true, (134751/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [38, 54, 26, 7, 29, 23, 11], ⟨167, true, (16623/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 26, 19, 28, 25, 65, 64], ⟨367, true, (58617/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [38, 56, 2, 20, 18, 17, 75], ⟨17, true, (42511/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 57, 3, 21, 68, 38, 31], ⟨137, true, (225471/1000000)⟩⟩, ⟨.polynomial 0, [37, 9, 68], ⟨13, true, (208763/500000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (208763/500000)⟩, ⟨137, true, (225471/1000000)⟩, ⟨17, true, (42511/200000)⟩, ⟨367, true, (58617/500000)⟩, ⟨167, true, (16623/100000)⟩, ⟨579, true, (134751/1000000)⟩, ⟨27, true, (29447/250000)⟩, ⟨67, true, (42179/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [38, 7, 3], ⟨37, true, (394549/1000000)⟩⟩, ⟨.polynomial 43, [28, 78, 10], ⟨48, true, (3889/8000)⟩⟩, ⟨.polynomial 1, [81, 4, 34], ⟨15, true, (408027/1000000)⟩⟩, ⟨.polynomial 44, [14, 80, 27], ⟨58, true, (605083/1000000)⟩⟩, ⟨.polynomial 45, [83, 26, 9], ⟨59, true, (105997/250000)⟩⟩, ⟨.polynomial 2, [15, 82, 33], ⟨18, true, (241217/500000)⟩⟩, ⟨.polynomial 46, [13, 83, 21], ⟨78, true, (214311/500000)⟩⟩, ⟨.polynomial 47, [81, 33, 16], ⟨248, true, (407819/1000000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (407819/1000000)⟩, ⟨78, true, (214311/500000)⟩, ⟨18, true, (241217/500000)⟩, ⟨59, true, (105997/250000)⟩, ⟨58, true, (605083/1000000)⟩, ⟨15, true, (408027/1000000)⟩, ⟨48, true, (3889/8000)⟩, ⟨37, true, (394549/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [71, 21, 12], ⟨146, true, (443957/1000000)⟩⟩, ⟨.polynomial 4, [72, 21, 39], ⟨148, true, (29621/62500)⟩⟩, ⟨.polynomial 61, [42, 27, 14], ⟨156, true, (393109/1000000)⟩⟩, ⟨.polynomial 9, [11, 72, 89, 81, 64], ⟨139, true, (152743/1000000)⟩⟩, ⟨.polynomial 50, [6, 72, 90, 42, 63], ⟨189, true, (143911/1000000)⟩⟩, ⟨.polynomial 51, [83, 76, 14, 80, 59], ⟨157, true, (102483/1000000)⟩⟩, ⟨.polynomial 52, [77, 9, 74, 94, 76, 93, 67], ⟨479, true, (316/3125)⟩⟩, ⟨.polynomial 15, [74, 12, 2, 94, 75, 11, 67], ⟨178, true, (163037/1000000)⟩⟩]
def state48 : List Endpoint := [⟨178, true, (163037/1000000)⟩, ⟨479, true, (316/3125)⟩, ⟨157, true, (102483/1000000)⟩, ⟨189, true, (143911/1000000)⟩, ⟨139, true, (152743/1000000)⟩, ⟨156, true, (393109/1000000)⟩, ⟨148, true, (29621/62500)⟩, ⟨146, true, (443957/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [91, 93, 7, 99, 90, 10, 70], ⟨126, true, (40919/200000)⟩⟩, ⟨.polynomial 53, [90, 94, 8, 98, 86, 15, 67], ⟨346, true, (205051/1000000)⟩⟩, ⟨.polynomial 17, [88, 95, 7, 99, 87, 14, 68], ⟨356, true, (106797/500000)⟩⟩, ⟨.polynomial 19, [88, 11, 87, 94, 59, 93, 68], ⟨168, true, (173601/1000000)⟩⟩, ⟨.polynomial 20, [106, 89, 94, 20, 104, 93, 68], ⟨46, true, (178103/1000000)⟩⟩, ⟨.polynomial 54, [105, 61, 98, 39, 104, 90, 77], ⟨268, true, (99809/1000000)⟩⟩, ⟨.polynomial 21, [102, 23, 88, 22, 101, 95, 67], ⟨47, true, (165623/1000000)⟩⟩, ⟨.polynomial 23, [34, 63, 100, 93, 19, 92, 79], ⟨568, true, (246451/1000000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (246451/1000000)⟩, ⟨47, true, (165623/1000000)⟩, ⟨268, true, (99809/1000000)⟩, ⟨46, true, (178103/1000000)⟩, ⟨168, true, (173601/1000000)⟩, ⟨356, true, (106797/500000)⟩, ⟨346, true, (205051/1000000)⟩, ⟨126, true, (40919/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨568, true, (246451/1000000)⟩, ⟨47, true, (165623/1000000)⟩, ⟨268, true, (99809/1000000)⟩, ⟨46, true, (178103/1000000)⟩, ⟨168, true, (173601/1000000)⟩, ⟨356, true, (106797/500000)⟩, ⟨346, true, (205051/1000000)⟩, ⟨126, true, (40919/200000)⟩, ⟨178, true, (163037/1000000)⟩, ⟨479, true, (316/3125)⟩, ⟨157, true, (102483/1000000)⟩, ⟨139, true, (152743/1000000)⟩, ⟨148, true, (29621/62500)⟩, ⟨146, true, (443957/1000000)⟩, ⟨78, true, (214311/500000)⟩, ⟨18, true, (241217/500000)⟩, ⟨58, true, (605083/1000000)⟩, ⟨15, true, (408027/1000000)⟩, ⟨37, true, (394549/1000000)⟩, ⟨13, true, (208763/500000)⟩, ⟨137, true, (225471/1000000)⟩, ⟨17, true, (42511/200000)⟩, ⟨579, true, (134751/1000000)⟩, ⟨27, true, (29447/250000)⟩, ⟨378, true, (14357/125000)⟩, ⟨468, true, (107537/500000)⟩, ⟨16, true, (215927/1000000)⟩, ⟨56, true, (132817/500000)⟩, ⟨478, true, (217983/1000000)⟩, ⟨236, true, (33743/250000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (53667593189/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 24, [74, 55, 71, 65, 18, 59, 47], ⟨357, true, (11703/50000)⟩⟩, ⟨.polynomial 25, [72, 13, 15, 60, 17, 56, 48], ⟨578, true, (20357/100000)⟩⟩, ⟨.polynomial 62, [19, 53, 17, 24, 18, 54, 36], ⟨79, true, (196431/1000000)⟩⟩, ⟨.polynomial 57, [4, 24, 58], ⟨14, true, (235589/500000)⟩⟩, ⟨.polynomial 32, [7, 73, 29], ⟨48, true, (486177/1000000)⟩⟩, ⟨.polynomial 33, [76, 26, 15], ⟨15, true, (204019/500000)⟩⟩, ⟨.polynomial 64, [33, 75, 6], ⟨58, true, (121017/200000)⟩⟩, ⟨.polynomial 35, [33, 76, 11], ⟨18, true, (15079/31250)⟩⟩]
def state50 : List Endpoint := [⟨18, true, (15079/31250)⟩, ⟨58, true, (121017/200000)⟩, ⟨15, true, (204019/500000)⟩, ⟨48, true, (486177/1000000)⟩, ⟨14, true, (235589/500000)⟩, ⟨79, true, (196431/1000000)⟩, ⟨578, true, (20357/100000)⟩, ⟨357, true, (11703/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [37, 74, 14], ⟨234, true, (433023/1000000)⟩⟩, ⟨.polynomial 36, [75, 11, 34], ⟨248, true, (407883/1000000)⟩⟩, ⟨.polynomial 39, [65, 38, 18], ⟨148, true, (23701/50000)⟩⟩, ⟨.polynomial 40, [39, 20, 62], ⟨489, true, (412103/1000000)⟩⟩, ⟨.polynomial 63, [10, 34, 63], ⟨589, true, (431321/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨123, true, (433023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 20, 17, 44, 85, 13, 72], ⟨567, true, (31107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 20, 42, 45, 85, 26, 68], ⟨169, true, (22221/200000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (22221/200000)⟩, ⟨567, true, (31107/250000)⟩, ⟨123, true, (433023/1000000)⟩, ⟨589, true, (431321/1000000)⟩, ⟨489, true, (412103/1000000)⟩, ⟨148, true, (23701/50000)⟩, ⟨248, true, (407883/1000000)⟩, ⟨234, true, (433023/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 77, 42, 46, 30, 40, 24], ⟨678, true, (166997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [63, 42, 86, 20, 96, 8, 85], ⟨236, true, (26999/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 28, 39, 89, 21, 49, 31], ⟨467, true, (184787/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [63, 41, 16, 90, 14, 76, 7], ⟨478, true, (682/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 26, 86, 2, 97, 39, 16], ⟨16, true, (108041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [61, 82, 28, 3, 11, 84, 10], ⟨468, true, (26913/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 0, 24, 88, 45, 23, 36], ⟨67, true, (84411/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 78, 43, 87, 102, 101, 100], ⟨27, true, (117797/1000000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (117797/1000000)⟩, ⟨67, true, (84411/500000)⟩, ⟨468, true, (26913/125000)⟩, ⟨16, true, (108041/500000)⟩, ⟨478, true, (682/3125)⟩, ⟨467, true, (184787/1000000)⟩, ⟨236, true, (26999/200000)⟩, ⟨678, true, (166997/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [60, 32, 4, 79, 80, 77, 11], ⟨579, true, (26957/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 76, 34, 5, 38, 29, 9], ⟨167, true, (20789/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [59, 77, 1, 24, 20, 18, 96], ⟨17, true, (106359/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 78, 2, 25, 89, 59, 38], ⟨137, true, (112753/500000)⟩⟩, ⟨.polynomial 0, [58, 7, 89], ⟨13, true, (417681/1000000)⟩⟩, ⟨.polynomial 43, [32, 98, 7], ⟨48, true, (486407/1000000)⟩⟩, ⟨.polynomial 1, [101, 3, 40], ⟨15, true, (408201/1000000)⟩⟩, ⟨.polynomial 45, [102, 28, 6], ⟨59, true, (53027/125000)⟩⟩]
def state53 : List Endpoint := [⟨59, true, (53027/125000)⟩, ⟨15, true, (408201/1000000)⟩, ⟨48, true, (486407/1000000)⟩, ⟨13, true, (417681/1000000)⟩, ⟨137, true, (112753/500000)⟩, ⟨17, true, (106359/500000)⟩, ⟨167, true, (20789/125000)⟩, ⟨579, true, (26957/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨59, true, (53027/125000)⟩, ⟨15, true, (408201/1000000)⟩, ⟨48, true, (486407/1000000)⟩, ⟨13, true, (417681/1000000)⟩, ⟨137, true, (112753/500000)⟩, ⟨17, true, (106359/500000)⟩, ⟨167, true, (20789/125000)⟩, ⟨579, true, (26957/200000)⟩, ⟨27, true, (117797/1000000)⟩, ⟨67, true, (84411/500000)⟩, ⟨468, true, (26913/125000)⟩, ⟨16, true, (108041/500000)⟩, ⟨478, true, (682/3125)⟩, ⟨467, true, (184787/1000000)⟩, ⟨236, true, (26999/200000)⟩, ⟨678, true, (166997/1000000)⟩, ⟨567, true, (31107/250000)⟩, ⟨123, true, (433023/1000000)⟩, ⟨58, true, (121017/200000)⟩, ⟨268, true, (99809/1000000)⟩, ⟨168, true, (173601/1000000)⟩, ⟨178, true, (163037/1000000)⟩, ⟨157, true, (102483/1000000)⟩, ⟨378, true, (14357/125000)⟩, ⟨56, true, (132817/500000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 25, 34, 36, 40, 42, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [11, 62, 20], ⟨18, true, (482683/1000000)⟩⟩, ⟨.polynomial 46, [10, 63, 16], ⟨78, true, (428819/1000000)⟩⟩, ⟨.polynomial 47, [61, 21, 12], ⟨248, true, (408113/1000000)⟩⟩, ⟨.polynomial 48, [52, 16, 9], ⟨146, true, (444099/1000000)⟩⟩, ⟨.polynomial 4, [53, 16, 25], ⟨148, true, (474277/1000000)⟩⟩, ⟨.polynomial 61, [27, 21, 11], ⟨156, true, (393223/1000000)⟩⟩, ⟨.polynomial 9, [9, 53, 69, 62, 46], ⟨139, true, (30553/200000)⟩⟩, ⟨.polynomial 50, [6, 53, 70, 28, 45], ⟨189, true, (28797/200000)⟩⟩]
def state54 : List Endpoint := [⟨189, true, (28797/200000)⟩, ⟨139, true, (30553/200000)⟩, ⟨156, true, (393223/1000000)⟩, ⟨148, true, (474277/1000000)⟩, ⟨146, true, (444099/1000000)⟩, ⟨248, true, (408113/1000000)⟩, ⟨78, true, (428819/1000000)⟩, ⟨18, true, (482683/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [64, 57, 12, 61, 41], ⟨157, true, (12811/125000)⟩⟩, ⟨.polynomial 52, [58, 9, 55, 74, 57, 73, 49], ⟨479, true, (3161/31250)⟩⟩, ⟨.polynomial 15, [55, 11, 2, 74, 56, 28, 49], ⟨178, true, (2548/15625)⟩⟩, ⟨.polynomial 16, [71, 73, 7, 78, 70, 10, 52], ⟨126, true, (204647/1000000)⟩⟩, ⟨.polynomial 53, [70, 74, 8, 78, 67, 14, 49], ⟨346, true, (102553/500000)⟩⟩, ⟨.polynomial 17, [69, 75, 7, 79, 68, 31, 50], ⟨356, true, (21361/100000)⟩⟩, ⟨.polynomial 19, [69, 11, 68, 74, 41, 73, 50], ⟨168, true, (173643/1000000)⟩⟩, ⟨.polynomial 20, [85, 70, 74, 18, 83, 73, 50], ⟨46, true, (44531/250000)⟩⟩]
def state55 : List Endpoint := [⟨46, true, (44531/250000)⟩, ⟨168, true, (173643/1000000)⟩, ⟨356, true, (21361/100000)⟩, ⟨346, true, (102553/500000)⟩, ⟨126, true, (204647/1000000)⟩, ⟨178, true, (2548/15625)⟩, ⟨479, true, (3161/31250)⟩, ⟨157, true, (12811/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [84, 43, 78, 33, 83, 71, 59], ⟨268, true, (19967/200000)⟩⟩, ⟨.polynomial 21, [82, 21, 69, 20, 81, 75, 49], ⟨47, true, (165647/1000000)⟩⟩, ⟨.polynomial 25, [82, 13, 16, 71, 36, 67, 60], ⟨578, true, (40729/200000)⟩⟩, ⟨.polynomial 62, [20, 64, 18, 26, 37, 65, 48], ⟨79, true, (196513/1000000)⟩⟩, ⟨.polynomial 57, [2, 25, 69], ⟨14, true, (94273/200000)⟩⟩, ⟨.polynomial 32, [5, 83, 31], ⟨48, true, (121607/250000)⟩⟩, ⟨.polynomial 33, [86, 27, 13], ⟨15, true, (204103/500000)⟩⟩, ⟨.polynomial 35, [34, 85, 8], ⟨18, true, (19309/40000)⟩⟩]
def state56 : List Endpoint := [⟨18, true, (19309/40000)⟩, ⟨15, true, (204103/500000)⟩, ⟨48, true, (121607/250000)⟩, ⟨14, true, (94273/200000)⟩, ⟨79, true, (196513/1000000)⟩, ⟨578, true, (40729/200000)⟩, ⟨47, true, (165647/1000000)⟩, ⟨268, true, (19967/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [38, 83, 11], ⟨234, true, (433101/1000000)⟩⟩, ⟨.polynomial 36, [84, 8, 35], ⟨248, true, (408139/1000000)⟩⟩, ⟨.polynomial 39, [75, 38, 15], ⟨148, true, (59289/125000)⟩⟩, ⟨.polynomial 40, [39, 17, 72], ⟨489, true, (51549/125000)⟩⟩, ⟨.polynomial 63, [9, 35, 73], ⟨589, true, (43143/100000)⟩⟩, ⟨.polynomial 60, [4], ⟨123, true, (433101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 16, 54, 55, 93, 23, 77], ⟨169, true, (13889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 86, 42, 56, 29, 54, 20], ⟨678, true, (16703/100000)⟩⟩]
def state57 : List Endpoint := [⟨678, true, (16703/100000)⟩, ⟨169, true, (13889/125000)⟩, ⟨123, true, (433101/1000000)⟩, ⟨589, true, (43143/100000)⟩, ⟨489, true, (51549/125000)⟩, ⟨148, true, (59289/125000)⟩, ⟨248, true, (408139/1000000)⟩, ⟨234, true, (433101/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 42, 94, 16, 103, 7, 93], ⟨236, true, (27001/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 24, 38, 97, 17, 59, 29], ⟨467, true, (18481/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [73, 41, 14, 98, 12, 85, 6], ⟨478, true, (13647/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 22, 94, 2, 104, 38, 14], ⟨16, true, (54037/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [71, 91, 24, 3, 10, 93, 9], ⟨468, true, (107703/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [71, 0, 20, 96, 45, 19, 35], ⟨67, true, (168861/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [69, 27, 3, 87, 88, 85, 9], ⟨579, true, (67399/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [69, 84, 29, 4, 35, 24, 8], ⟨167, true, (83173/500000)⟩⟩]
def state58 : List Endpoint := [⟨167, true, (83173/500000)⟩, ⟨579, true, (67399/500000)⟩, ⟨67, true, (168861/1000000)⟩, ⟨468, true, (107703/500000)⟩, ⟨16, true, (54037/250000)⟩, ⟨478, true, (13647/62500)⟩, ⟨467, true, (18481/100000)⟩, ⟨236, true, (27001/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨167, true, (83173/500000)⟩, ⟨579, true, (67399/500000)⟩, ⟨67, true, (168861/1000000)⟩, ⟨468, true, (107703/500000)⟩, ⟨16, true, (54037/250000)⟩, ⟨478, true, (13647/62500)⟩, ⟨467, true, (18481/100000)⟩, ⟨236, true, (27001/200000)⟩, ⟨678, true, (16703/100000)⟩, ⟨123, true, (433101/1000000)⟩, ⟨18, true, (19309/40000)⟩, ⟨15, true, (204103/500000)⟩, ⟨79, true, (196513/1000000)⟩, ⟨578, true, (40729/200000)⟩, ⟨268, true, (19967/200000)⟩, ⟨46, true, (44531/250000)⟩, ⟨168, true, (173643/1000000)⟩, ⟨178, true, (2548/15625)⟩, ⟨157, true, (12811/125000)⟩, ⟨139, true, (30553/200000)⟩, ⟨58, true, (121017/200000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 16, 17, 20, 21, 23, 24, 25, 29, 31, 33, 58, 65, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [23, 37, 1, 13, 11, 10, 55], ⟨17, true, (212787/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [24, 38, 2, 14, 49, 23, 20], ⟨137, true, (2819/12500)⟩⟩, ⟨.polynomial 0, [23, 6, 49], ⟨13, true, (417747/1000000)⟩⟩, ⟨.polynomial 43, [18, 57, 6], ⟨48, true, (48653/100000)⟩⟩, ⟨.polynomial 1, [60, 3, 22], ⟨15, true, (16331/40000)⟩⟩, ⟨.polynomial 45, [61, 17, 6], ⟨59, true, (424311/1000000)⟩⟩, ⟨.polynomial 2, [10, 60, 22], ⟨18, true, (482791/1000000)⟩⟩, ⟨.polynomial 46, [9, 61, 15], ⟨78, true, (428891/1000000)⟩⟩]
def state59 : List Endpoint := [⟨78, true, (428891/1000000)⟩, ⟨18, true, (482791/1000000)⟩, ⟨59, true, (424311/1000000)⟩, ⟨15, true, (16331/40000)⟩, ⟨48, true, (48653/100000)⟩, ⟨13, true, (417747/1000000)⟩, ⟨137, true, (2819/12500)⟩, ⟨17, true, (212787/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [59, 22, 11], ⟨248, true, (408241/1000000)⟩⟩, ⟨.polynomial 48, [50, 15, 9], ⟨146, true, (111039/250000)⟩⟩, ⟨.polynomial 4, [51, 15, 27], ⟨148, true, (59303/125000)⟩⟩, ⟨.polynomial 50, [4, 49, 66, 28, 42], ⟨189, true, (144017/1000000)⟩⟩, ⟨.polynomial 51, [60, 53, 10, 57, 39], ⟨157, true, (10249/100000)⟩⟩, ⟨.polynomial 52, [54, 7, 51, 70, 53, 69, 46], ⟨479, true, (20233/200000)⟩⟩, ⟨.polynomial 15, [51, 9, 2, 70, 52, 34, 46], ⟨178, true, (163087/1000000)⟩⟩, ⟨.polynomial 16, [67, 69, 5, 74, 66, 8, 49], ⟨126, true, (51167/250000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (51167/250000)⟩, ⟨178, true, (163087/1000000)⟩, ⟨479, true, (20233/200000)⟩, ⟨157, true, (10249/100000)⟩, ⟨189, true, (144017/1000000)⟩, ⟨148, true, (59303/125000)⟩, ⟨146, true, (111039/250000)⟩, ⟨248, true, (408241/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 53, [66, 70, 6, 74, 63, 12, 46], ⟨346, true, (20513/100000)⟩⟩, ⟨.polynomial 19, [64, 8, 63, 69, 39, 68, 46], ⟨168, true, (173661/1000000)⟩⟩, ⟨.polynomial 20, [80, 65, 69, 15, 78, 68, 46], ⟨46, true, (89067/500000)⟩⟩, ⟨.polynomial 54, [79, 41, 73, 28, 78, 66, 55], ⟨268, true, (49923/500000)⟩⟩, ⟨.polynomial 21, [77, 18, 64, 17, 76, 70, 46], ⟨47, true, (82829/500000)⟩⟩, ⟨.polynomial 25, [77, 10, 13, 66, 41, 62, 56], ⟨578, true, (8147/40000)⟩⟩, ⟨.polynomial 62, [17, 59, 15, 23, 42, 60, 46], ⟨79, true, (196547/1000000)⟩⟩, ⟨.polynomial 57, [2, 22, 64], ⟨14, true, (94289/200000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (94289/200000)⟩, ⟨79, true, (196547/1000000)⟩, ⟨578, true, (8147/40000)⟩, ⟨47, true, (82829/500000)⟩, ⟨268, true, (49923/500000)⟩, ⟨46, true, (89067/500000)⟩, ⟨168, true, (173661/1000000)⟩, ⟨346, true, (20513/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨14, true, (94289/200000)⟩, ⟨79, true, (196547/1000000)⟩, ⟨578, true, (8147/40000)⟩, ⟨268, true, (49923/500000)⟩, ⟨46, true, (89067/500000)⟩, ⟨168, true, (173661/1000000)⟩, ⟨346, true, (20513/100000)⟩, ⟨126, true, (51167/250000)⟩, ⟨178, true, (163087/1000000)⟩, ⟨479, true, (20233/200000)⟩, ⟨157, true, (10249/100000)⟩, ⟨13, true, (417747/1000000)⟩, ⟨17, true, (212787/1000000)⟩, ⟨579, true, (67399/500000)⟩, ⟨468, true, (107703/500000)⟩, ⟨16, true, (54037/250000)⟩, ⟨478, true, (13647/62500)⟩, ⟨236, true, (27001/200000)⟩, ⟨58, true, (121017/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 21, 23, 25, 27, 28, 29, 31, 44, 46, 47, 48, 49, 52, 53, 54, 56, 58, 61, 62, 63, 65, 66, 67, 70, 71, 73, 75, 76, 77, 78, 79, 80, 85, 87] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 32, [4, 40, 14], ⟨48, true, (24327/50000)⟩⟩, ⟨.polynomial 33, [43, 13, 11], ⟨15, true, (408277/1000000)⟩⟩, ⟨.polynomial 35, [17, 42, 7], ⟨18, true, (482809/1000000)⟩⟩, ⟨.polynomial 58, [20, 40, 9], ⟨234, true, (86627/200000)⟩⟩, ⟨.polynomial 36, [41, 7, 18], ⟨248, true, (102063/250000)⟩⟩, ⟨.polynomial 39, [36, 21, 13], ⟨148, true, (474439/1000000)⟩⟩, ⟨.polynomial 40, [22, 15, 34], ⟨489, true, (412517/1000000)⟩⟩, ⟨.polynomial 63, [9, 20, 35], ⟨589, true, (431473/1000000)⟩⟩]
def state62 : List Endpoint := [⟨589, true, (431473/1000000)⟩, ⟨489, true, (412517/1000000)⟩, ⟨148, true, (474439/1000000)⟩, ⟨248, true, (102063/250000)⟩, ⟨234, true, (86627/200000)⟩, ⟨18, true, (482809/1000000)⟩, ⟨15, true, (408277/1000000)⟩, ⟨48, true, (24327/50000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [35, 22, 48, 12, 52, 4, 47], ⟨236, true, (135009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [35, 22, 10, 51, 8, 42, 2], ⟨478, true, (218401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [34, 16, 47, 1, 53, 21, 10], ⟨16, true, (13511/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [34, 46, 18, 2, 6, 47, 5], ⟨468, true, (4309/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [34, 20, 2, 43, 44, 42, 4], ⟨579, true, (33701/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [33, 41, 0, 15, 11, 10, 54], ⟨17, true, (212817/1000000)⟩⟩, ⟨.polynomial 1, [56, 0, 24], ⟨15, true, (408307/1000000)⟩⟩, ⟨.polynomial 2, [4, 55, 20], ⟨18, true, (482837/1000000)⟩⟩]
def state63 : List Endpoint := [⟨18, true, (482837/1000000)⟩, ⟨15, true, (408307/1000000)⟩, ⟨17, true, (212817/1000000)⟩, ⟨579, true, (33701/250000)⟩, ⟨468, true, (4309/20000)⟩, ⟨16, true, (13511/62500)⟩, ⟨478, true, (218401/1000000)⟩, ⟨236, true, (135009/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨18, true, (482837/1000000)⟩, ⟨15, true, (408307/1000000)⟩, ⟨579, true, (33701/250000)⟩, ⟨468, true, (4309/20000)⟩, ⟨16, true, (13511/62500)⟩, ⟨268, true, (49923/500000)⟩, ⟨58, true, (121017/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 3, 4, 5, 19, 34, 35, 37, 40, 41, 44, 45, 50, 51, 53, 54, 56, 58] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 47, [15, 5, 3], ⟨248, true, (51037/125000)⟩⟩, ⟨.polynomial 19, [15, 0, 14, 17, 8, 16, 10], ⟨168, true, (43417/250000)⟩⟩, ⟨.polynomial 62, [3, 13, 2, 4, 8, 14, 10], ⟨79, true, (98281/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [13, 1, 20, 7, 0, 15, 14], ⟨679, true, (23377/200000)⟩⟩]
def state64 : List Endpoint := [⟨679, true, (23377/200000)⟩, ⟨79, true, (98281/500000)⟩, ⟨168, true, (43417/250000)⟩, ⟨248, true, (51037/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-23377/200000),[])]
def factor1 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨679, true, (23377/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((23377/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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

def terminalBox : Box := [((31/251),(126531353/502000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((335127/1000000),(110777/200000)), ((564737/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(64385513/251000000)), ((101431/125000),1)]

def cutGroup0 : List Cut := [⟨0,8,true,(335127/1000000)⟩, ⟨1,9,true,(564737/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78759420273111/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((3331792108719/100400000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14555002626161067/63001000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5312014702501/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-644435735472493/12600200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-92740593/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39115881309/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-29981670921/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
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

def seeds : List Endpoint := [⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (21605027/50200000)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (11889066399/100000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (122204678656353/246097656250000)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (39115881309/200000000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨89, true, (1454128249283593/3150050000000000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (2725114356549/20080000000000)⟩, ⟨16, true, (725524586901/4016000000000)⟩, ⟨58, true, (14034520135307373/25200400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨14, true, (8131587/20080000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (78759420273111/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (755105223/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5380890389/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5380890389/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (8507342571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((8507342571/12600200000))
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
    cap_seed hs (3,5,8) false (294505337203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((294505337203/1000000000000))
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
    cap_seed hs (3,4,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((1051548539/2520040000))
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
    cap_seed hs (2,7,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((1051548539/2520040000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20936853/50200000))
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
    cap_seed hs (0,4,5) true (33004729388701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((33004729388701/62750000000000))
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
    cap_seed hs (0,3,4) true (100722471943/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((100722471943/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (11889066399/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-11889066399/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (63697892280909/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-63697892280909/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (268500076377/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-268500076377/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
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
    floor_seed hs (2,8,9) true (122204678656353/246097656250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-122204678656353/246097656250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-3404047353557/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (39115881309/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39115881309/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (1454128249283593/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-1454128249283593/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (2725114356549/20080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-2725114356549/20080000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (725524586901/4016000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-725524586901/4016000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (14034520135307373/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-14034520135307373/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (8131587/20080000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-8131587/20080000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (25279528057/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-25279528057/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (78759420273111/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78759420273111/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (358490687478979/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-358490687478979/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (755105223/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-755105223/7875125000))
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
    floor_seed hs (0,2,4) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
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
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 76, 50], ⟨13, true, (183329/500000)⟩⟩, ⟨.polynomial 1, [79, 76, 36], ⟨15, true, (20107/62500)⟩⟩, ⟨.polynomial 2, [78, 75, 34], ⟨18, true, (183329/500000)⟩⟩, ⟨.polynomial 3, [72, 67, 53], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [44, 42, 35], ⟨148, true, (30489/100000)⟩⟩, ⟨.polynomial 5, [90, 78, 87, 84, 25], ⟨36, true, (102347/1000000)⟩⟩, ⟨.polynomial 6, [91, 59, 88, 63, 33], ⟨358, true, (49909/500000)⟩⟩, ⟨.polynomial 7, [63, 56, 60, 57, 14], ⟨138, true, (167159/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨36, true, (102347/1000000)⟩, ⟨148, true, (30489/100000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨18, true, (183329/500000)⟩, ⟨15, true, (20107/62500)⟩, ⟨13, true, (183329/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 56, 60, 57, 15], ⟨389, true, (16731/125000)⟩⟩, ⟨.polynomial 9, [8, 43, 83, 60, 30], ⟨139, true, (5823/40000)⟩⟩, ⟨.polynomial 10, [73, 38, 69, 40, 19], ⟨178, true, (102551/1000000)⟩⟩, ⟨.polynomial 11, [72, 39, 69, 41, 20], ⟨189, true, (127399/1000000)⟩⟩, ⟨.polynomial 12, [62, 89, 61, 10, 4, 91, 38], ⟨168, true, (67119/500000)⟩⟩, ⟨.polynomial 13, [43, 98, 59, 11, 3, 91, 32], ⟨137, true, (83237/500000)⟩⟩, ⟨.polynomial 14, [54, 91, 3, 95, 9, 92, 35], ⟨478, true, (38153/250000)⟩⟩, ⟨.polynomial 15, [43, 13, 3, 93, 45, 92, 34], ⟨178, true, (443/3125)⟩⟩]
def state1 : List Endpoint := [⟨178, true, (443/3125)⟩, ⟨478, true, (38153/250000)⟩, ⟨137, true, (83237/500000)⟩, ⟨168, true, (67119/500000)⟩, ⟨189, true, (127399/1000000)⟩, ⟨178, true, (102551/1000000)⟩, ⟨139, true, (5823/40000)⟩, ⟨389, true, (16731/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 89, 57, 103, 81, 13, 26], ⟨48, true, (157263/500000)⟩⟩, ⟨.polynomial 17, [68, 90, 53, 99, 67, 94, 33], ⟨356, true, (102277/500000)⟩⟩, ⟨.polynomial 18, [5, 110, 91, 84, 15, 83, 29], ⟨16, true, (182769/1000000)⟩⟩, ⟨.polynomial 18, [6, 111, 92, 85, 16, 84, 37], ⟨248, true, (144611/500000)⟩⟩, ⟨.polynomial 19, [70, 0, 69, 86, 12, 85, 34], ⟨168, true, (156889/1000000)⟩⟩, ⟨.polynomial 20, [113, 71, 86, 20, 110, 77, 34], ⟨46, true, (34187/200000)⟩⟩, ⟨.polynomial 21, [103, 8, 66, 21, 100, 78, 28], ⟨47, true, (146721/1000000)⟩⟩, ⟨.polynomial 22, [1, 15, 96, 79, 6, 73, 48], ⟨468, true, (90097/500000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (90097/500000)⟩, ⟨47, true, (146721/1000000)⟩, ⟨46, true, (34187/200000)⟩, ⟨168, true, (156889/1000000)⟩, ⟨248, true, (144611/500000)⟩, ⟨16, true, (182769/1000000)⟩, ⟨356, true, (102277/500000)⟩, ⟨48, true, (157263/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [103, 16, 97, 75, 101, 74, 49], ⟨568, true, (4537/20000)⟩⟩, ⟨.polynomial 24, [110, 65, 103, 81, 108, 70, 48], ⟨357, true, (220813/1000000)⟩⟩, ⟨.polynomial 25, [104, 21, 98, 71, 103, 66, 49], ⟨578, true, (152201/1000000)⟩⟩, ⟨.polynomial 26, [74, 66, 55, 83, 18, 67, 31], ⟨379, true, (109163/1000000)⟩⟩, ⟨.polynomial 27, [121, 3, 98, 101, 119, 77, 54], ⟨268, true, (93689/1000000)⟩⟩, ⟨.polynomial 28, [114, 59, 27, 1, 28, 62, 35], ⟨79, true, (154743/1000000)⟩⟩, ⟨.polynomial 29, [86, 58, 22, 67, 83, 60, 34], ⟨379, true, (56639/500000)⟩⟩, ⟨.polynomial 30, [111, 59, 71, 102, 8, 19, 34], ⟨17, true, (147049/1000000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (147049/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (154743/1000000)⟩, ⟨268, true, (93689/1000000)⟩, ⟨379, true, (109163/1000000)⟩, ⟨578, true, (152201/1000000)⟩, ⟨357, true, (220813/1000000)⟩, ⟨568, true, (4537/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [26, 13, 82], ⟨13, true, (94529/250000)⟩⟩, ⟨.polynomial 32, [11, 106, 9], ⟨48, true, (444129/1000000)⟩⟩, ⟨.polynomial 33, [112, 2, 69], ⟨15, true, (333049/1000000)⟩⟩, ⟨.polynomial 34, [113, 5, 68], ⟨59, true, (340743/1000000)⟩⟩, ⟨.polynomial 35, [17, 109, 15], ⟨18, true, (216329/500000)⟩⟩, ⟨.polynomial 36, [102, 8, 13], ⟨248, true, (366883/1000000)⟩⟩, ⟨.polynomial 37, [98, 9, 67], ⟨278, true, (279689/1000000)⟩⟩, ⟨.polynomial 38, [13, 8, 72], ⟨359, true, (427091/1000000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (427091/1000000)⟩, ⟨278, true, (279689/1000000)⟩, ⟨248, true, (366883/1000000)⟩, ⟨18, true, (216329/500000)⟩, ⟨59, true, (340743/1000000)⟩, ⟨15, true, (333049/1000000)⟩, ⟨48, true, (444129/1000000)⟩, ⟨13, true, (94529/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨359, true, (427091/1000000)⟩, ⟨278, true, (279689/1000000)⟩, ⟨248, true, (366883/1000000)⟩, ⟨18, true, (216329/500000)⟩, ⟨59, true, (340743/1000000)⟩, ⟨15, true, (333049/1000000)⟩, ⟨48, true, (444129/1000000)⟩, ⟨13, true, (94529/250000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (154743/1000000)⟩, ⟨268, true, (93689/1000000)⟩, ⟨578, true, (152201/1000000)⟩, ⟨357, true, (220813/1000000)⟩, ⟨568, true, (4537/20000)⟩, ⟨47, true, (146721/1000000)⟩, ⟨46, true, (34187/200000)⟩, ⟨168, true, (156889/1000000)⟩, ⟨16, true, (182769/1000000)⟩, ⟨356, true, (102277/500000)⟩, ⟨178, true, (443/3125)⟩, ⟨478, true, (38153/250000)⟩, ⟨137, true, (83237/500000)⟩, ⟨139, true, (5823/40000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨36, true, (102347/1000000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3404047353557/7843750000000)⟩, ⟨127, true, (39115881309/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (233371/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨14, true, (8131587/20080000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (78759420273111/251000000000000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (755105223/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 30, 32, 33, 34, 36, 40, 41, 42, 43, 44, 45, 46, 48, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 89, 90, 91, 92, 93, 94, 95, 96, 97, 101, 102, 103, 105, 106, 107, 108, 110, 113, 114, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [58, 20, 19], ⟨148, true, (96843/250000)⟩⟩, ⟨.polynomial 40, [21, 57, 52], ⟨489, true, (84653/250000)⟩⟩, ⟨.polynomial 41, [5, 41], ⟨17, true, (19191/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 73, 18, 28, 86, 15, 65], ⟨567, true, (120331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 22, 88, 29, 86, 26, 57], ⟨169, true, (105899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 70, 22, 30, 91, 77, 68], ⟨456, true, (134373/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [52, 64, 3, 20, 10, 66, 59], ⟨579, true, (61799/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 61, 4, 90, 103, 85, 84], ⟨247, true, (257483/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (257483/1000000)⟩, ⟨579, true, (61799/500000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨169, true, (105899/1000000)⟩, ⟨567, true, (120331/1000000)⟩, ⟨17, true, (19191/125000)⟩, ⟨489, true, (84653/250000)⟩, ⟨148, true, (96843/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [52, 62, 5, 91, 95, 32, 31], ⟨378, true, (22101/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 63, 6, 92, 24, 3, 68], ⟨467, true, (167477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 23, 91, 94, 107, 90, 89], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [53, 4, 20, 94, 17, 72, 9], ⟨478, true, (96683/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 82, 88, 1, 107, 101, 98], ⟨56, true, (132797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [51, 83, 89, 2, 107, 20, 98], ⟨16, true, (97939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 84, 90, 3, 106, 102, 28], ⟨67, true, (68403/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [53, 85, 91, 4, 41, 92], ⟨126, true, (23019/125000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (23019/125000)⟩, ⟨67, true, (68403/500000)⟩, ⟨16, true, (97939/500000)⟩, ⟨56, true, (132797/500000)⟩, ⟨478, true, (96683/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (167477/1000000)⟩, ⟨378, true, (22101/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [53, 81, 0, 5, 18, 84, 15], ⟨468, true, (4769/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 82, 1, 6, 18, 8, 36], ⟨678, true, (140627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 76, 93, 10, 97, 86, 41], ⟨378, true, (22957/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 77, 40, 88, 85, 82], ⟨157, true, (9417/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 78, 41, 89, 20, 80, 73], ⟨579, true, (2007/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [51, 72, 77, 9, 98, 95, 94], ⟨127, true, (27207/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 73, 78, 10, 81, 38, 17], ⟨167, true, (144167/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [52, 0, 19, 3, 118, 117, 116], ⟨27, true, (114483/1000000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (114483/1000000)⟩, ⟨167, true, (144167/1000000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (2007/15625)⟩, ⟨157, true, (9417/100000)⟩, ⟨378, true, (22957/200000)⟩, ⟨678, true, (140627/1000000)⟩, ⟨468, true, (4769/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (114483/1000000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (2007/15625)⟩, ⟨157, true, (9417/100000)⟩, ⟨378, true, (22957/200000)⟩, ⟨678, true, (140627/1000000)⟩, ⟨468, true, (4769/25000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (68403/500000)⟩, ⟨16, true, (97939/500000)⟩, ⟨56, true, (132797/500000)⟩, ⟨478, true, (96683/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (167477/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨169, true, (105899/1000000)⟩, ⟨18, true, (216329/500000)⟩, ⟨15, true, (333049/1000000)⟩, ⟨379, true, (56639/500000)⟩, ⟨79, true, (154743/1000000)⟩, ⟨268, true, (93689/1000000)⟩, ⟨578, true, (152201/1000000)⟩, ⟨568, true, (4537/20000)⟩, ⟨46, true, (34187/200000)⟩, ⟨168, true, (156889/1000000)⟩, ⟨356, true, (102277/500000)⟩, ⟨178, true, (443/3125)⟩, ⟨139, true, (5823/40000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨36, true, (102347/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 27, 29, 32, 33, 34, 35, 37, 39, 40, 42, 43, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 100, 101, 102, 103, 105, 106, 107, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [32, 26, 21, 3, 25, 64, 63], ⟨367, true, (28127/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [32, 54, 3, 22, 18, 17, 77], ⟨17, true, (47381/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 55, 4, 23, 67, 30, 29], ⟨137, true, (220527/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [34, 56, 5, 24, 59, 27, 18], ⟨167, true, (37913/250000)⟩⟩, ⟨.polynomial 0, [34, 13, 68], ⟨13, true, (15649/40000)⟩⟩, ⟨.polynomial 42, [35, 13, 4], ⟨37, true, (351661/1000000)⟩⟩, ⟨.polynomial 43, [29, 81, 12], ⟨48, true, (90939/200000)⟩⟩, ⟨.polynomial 1, [84, 5, 10], ⟨15, true, (188347/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (188347/500000)⟩, ⟨48, true, (90939/200000)⟩, ⟨37, true, (351661/1000000)⟩, ⟨13, true, (15649/40000)⟩, ⟨167, true, (37913/250000)⟩, ⟨137, true, (220527/1000000)⟩, ⟨17, true, (47381/250000)⟩, ⟨367, true, (28127/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [18, 83, 30], ⟨58, true, (146361/250000)⟩⟩, ⟨.polynomial 45, [86, 28, 11], ⟨59, true, (376191/1000000)⟩⟩, ⟨.polynomial 2, [19, 85, 34], ⟨18, true, (445767/1000000)⟩⟩, ⟨.polynomial 46, [19, 86, 16], ⟨78, true, (370433/1000000)⟩⟩, ⟨.polynomial 3, [24, 19, 76], ⟨123, true, (409807/1000000)⟩⟩, ⟨.polynomial 47, [84, 33, 19], ⟨248, true, (377449/1000000)⟩⟩, ⟨.polynomial 48, [72, 27, 10], ⟨146, true, (412129/1000000)⟩⟩, ⟨.polynomial 4, [73, 26, 41], ⟨148, true, (214063/500000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (214063/500000)⟩, ⟨146, true, (412129/1000000)⟩, ⟨248, true, (377449/1000000)⟩, ⟨123, true, (409807/1000000)⟩, ⟨78, true, (370433/1000000)⟩, ⟨18, true, (445767/1000000)⟩, ⟨59, true, (376191/1000000)⟩, ⟨58, true, (146361/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [96, 91, 95, 26, 61], ⟨36, true, (54297/500000)⟩⟩, ⟨.polynomial 49, [97, 81, 0, 82, 67], ⟨356, true, (52571/250000)⟩⟩, ⟨.polynomial 9, [13, 73, 94, 83, 64], ⟨139, true, (149037/1000000)⟩⟩, ⟨.polynomial 50, [8, 73, 95, 45, 62], ⟨189, true, (131009/1000000)⟩⟩, ⟨.polynomial 51, [85, 78, 17, 82, 57], ⟨157, true, (101787/1000000)⟩⟩, ⟨.polynomial 52, [79, 11, 75, 99, 78, 98, 67], ⟨479, true, (18877/200000)⟩⟩, ⟨.polynomial 15, [75, 14, 2, 99, 76, 13, 66], ⟨178, true, (38509/250000)⟩⟩, ⟨.polynomial 16, [95, 98, 8, 105, 94, 12, 70], ⟨126, true, (6109/31250)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (6109/31250)⟩, ⟨178, true, (38509/250000)⟩, ⟨479, true, (18877/200000)⟩, ⟨157, true, (101787/1000000)⟩, ⟨189, true, (131009/1000000)⟩, ⟨139, true, (149037/1000000)⟩, ⟨356, true, (52571/250000)⟩, ⟨36, true, (54297/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [93, 99, 9, 103, 88, 17, 66], ⟨346, true, (196591/1000000)⟩⟩, ⟨.polynomial 18, [49, 111, 100, 97, 14, 96, 63], ⟨16, true, (6263/31250)⟩⟩, ⟨.polynomial 19, [90, 12, 89, 98, 54, 97, 67], ⟨168, true, (84661/500000)⟩⟩, ⟨.polynomial 20, [113, 91, 98, 22, 110, 96, 67], ⟨46, true, (43599/250000)⟩⟩, ⟨.polynomial 54, [111, 56, 103, 15, 110, 92, 78], ⟨268, true, (24141/250000)⟩⟩, ⟨.polynomial 21, [107, 26, 90, 24, 106, 98, 65], ⟨47, true, (161701/1000000)⟩⟩, ⟨.polynomial 22, [2, 58, 105, 99, 23, 94, 80], ⟨468, true, (100411/500000)⟩⟩, ⟨.polynomial 23, [41, 59, 106, 96, 22, 95, 81], ⟨568, true, (243673/1000000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (243673/1000000)⟩, ⟨468, true, (100411/500000)⟩, ⟨47, true, (161701/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43599/250000)⟩, ⟨168, true, (84661/500000)⟩, ⟨16, true, (6263/31250)⟩, ⟨346, true, (196591/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [112, 90, 109, 101, 26, 94, 80], ⟨357, true, (113513/500000)⟩⟩, ⟨.polynomial 25, [110, 17, 21, 95, 24, 91, 81], ⟨578, true, (92971/500000)⟩⟩, ⟨.polynomial 28, [114, 88, 26, 52, 29, 36, 70], ⟨79, true, (45447/250000)⟩⟩, ⟨.polynomial 55, [100, 88, 63, 37, 64, 89, 67], ⟨379, true, (143/1250)⟩⟩, ⟨.polynomial 31, [19, 10, 100], ⟨13, true, (40201/100000)⟩⟩, ⟨.polynomial 56, [20, 45, 36], ⟨37, true, (89477/250000)⟩⟩, ⟨.polynomial 57, [8, 36, 96], ⟨14, true, (17769/40000)⟩⟩, ⟨.polynomial 32, [11, 114, 8], ⟨48, true, (234109/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (234109/500000)⟩, ⟨14, true, (17769/40000)⟩, ⟨37, true, (89477/250000)⟩, ⟨13, true, (40201/100000)⟩, ⟨379, true, (143/1250)⟩, ⟨79, true, (45447/250000)⟩, ⟨578, true, (92971/500000)⟩, ⟨357, true, (113513/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (234109/500000)⟩, ⟨14, true, (17769/40000)⟩, ⟨37, true, (89477/250000)⟩, ⟨13, true, (40201/100000)⟩, ⟨379, true, (143/1250)⟩, ⟨79, true, (45447/250000)⟩, ⟨578, true, (92971/500000)⟩, ⟨357, true, (113513/500000)⟩, ⟨568, true, (243673/1000000)⟩, ⟨468, true, (100411/500000)⟩, ⟨47, true, (161701/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43599/250000)⟩, ⟨168, true, (84661/500000)⟩, ⟨16, true, (6263/31250)⟩, ⟨346, true, (196591/1000000)⟩, ⟨126, true, (6109/31250)⟩, ⟨178, true, (38509/250000)⟩, ⟨479, true, (18877/200000)⟩, ⟨157, true, (101787/1000000)⟩, ⟨139, true, (149037/1000000)⟩, ⟨356, true, (52571/250000)⟩, ⟨36, true, (54297/500000)⟩, ⟨146, true, (412129/1000000)⟩, ⟨78, true, (370433/1000000)⟩, ⟨137, true, (220527/1000000)⟩, ⟨17, true, (47381/250000)⟩, ⟨27, true, (114483/1000000)⟩, ⟨127, true, (27207/125000)⟩, ⟨579, true, (2007/15625)⟩, ⟨378, true, (22957/200000)⟩, ⟨56, true, (132797/500000)⟩, ⟨478, true, (96683/500000)⟩, ⟨236, true, (26531/200000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 37, 38, 40, 41, 42, 44, 50, 51, 52, 54, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [82, 26, 19], ⟨15, true, (384311/1000000)⟩⟩, ⟨.polynomial 34, [83, 6, 30], ⟨59, true, (100809/250000)⟩⟩, ⟨.polynomial 35, [16, 82, 15], ⟨18, true, (231369/500000)⟩⟩, ⟨.polynomial 58, [36, 79, 18], ⟨234, true, (211123/500000)⟩⟩, ⟨.polynomial 36, [80, 15, 13], ⟨248, true, (195193/500000)⟩⟩, ⟨.polynomial 59, [21, 16, 18], ⟨128, true, (230687/500000)⟩⟩, ⟨.polynomial 38, [13, 10, 35], ⟨359, true, (234937/500000)⟩⟩, ⟨.polynomial 39, [70, 39, 24], ⟨148, true, (220201/500000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (220201/500000)⟩, ⟨359, true, (234937/500000)⟩, ⟨128, true, (230687/500000)⟩, ⟨248, true, (195193/500000)⟩, ⟨234, true, (211123/500000)⟩, ⟨18, true, (231369/500000)⟩, ⟨59, true, (100809/250000)⟩, ⟨15, true, (384311/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [40, 26, 67], ⟨489, true, (380751/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (211123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 25, 22, 32, 92, 17, 76], ⟨567, true, (122239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 32, 42, 33, 92, 31, 72], ⟨169, true, (5499/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 81, 26, 34, 12, 84, 4], ⟨468, true, (203033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 82, 27, 35, 37, 43, 30], ⟨678, true, (157267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 77, 40, 24, 12, 78, 75], ⟨579, true, (32829/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [68, 2, 95, 27, 107, 11, 94], ⟨236, true, (4177/31250)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (4177/31250)⟩, ⟨579, true, (32829/250000)⟩, ⟨678, true, (157267/1000000)⟩, ⟨468, true, (203033/1000000)⟩, ⟨169, true, (5499/50000)⟩, ⟨567, true, (122239/1000000)⟩, ⟨123, true, (211123/500000)⟩, ⟨489, true, (380751/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 35, 42, 98, 107, 94, 93], ⟨247, true, (257997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 36, 43, 99, 29, 51, 40], ⟨467, true, (44921/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [68, 3, 23, 100, 18, 83, 9], ⟨478, true, (208203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 34, 95, 3, 109, 104, 102], ⟨56, true, (265611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [67, 35, 96, 4, 109, 23, 21], ⟨16, true, (103837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 36, 97, 5, 48, 23, 31], ⟨67, true, (158347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [68, 91, 38, 6, 17, 94, 14], ⟨468, true, (102631/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 86, 51, 6, 102, 95, 58], ⟨378, true, (28707/250000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (28707/250000)⟩, ⟨468, true, (102631/500000)⟩, ⟨67, true, (158347/1000000)⟩, ⟨16, true, (103837/500000)⟩, ⟨56, true, (265611/1000000)⟩, ⟨478, true, (208203/1000000)⟩, ⟨467, true, (44921/250000)⟩, ⟨247, true, (257997/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [67, 87, 49, 97, 116, 115, 113], ⟨27, true, (117253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 88, 50, 98, 18, 89, 86], ⟨579, true, (33247/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [65, 85, 44, 7, 103, 20, 101], ⟨127, true, (27773/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 86, 45, 8, 50, 40, 15], ⟨167, true, (79947/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 45, 34, 47, 49, 97, 96], ⟨367, true, (115287/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [66, 88, 3, 35, 28, 26, 110], ⟨17, true, (204613/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 89, 4, 36, 100, 65, 50], ⟨137, true, (222987/1000000)⟩⟩, ⟨.polynomial 0, [53, 10, 100], ⟨13, true, (102317/250000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (102317/250000)⟩, ⟨137, true, (222987/1000000)⟩, ⟨17, true, (204613/1000000)⟩, ⟨367, true, (115287/1000000)⟩, ⟨167, true, (79947/500000)⟩, ⟨127, true, (27773/125000)⟩, ⟨579, true, (33247/250000)⟩, ⟨27, true, (117253/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (102317/250000)⟩, ⟨137, true, (222987/1000000)⟩, ⟨17, true, (204613/1000000)⟩, ⟨367, true, (115287/1000000)⟩, ⟨167, true, (79947/500000)⟩, ⟨127, true, (27773/125000)⟩, ⟨579, true, (33247/250000)⟩, ⟨27, true, (117253/1000000)⟩, ⟨378, true, (28707/250000)⟩, ⟨468, true, (102631/500000)⟩, ⟨67, true, (158347/1000000)⟩, ⟨16, true, (103837/500000)⟩, ⟨56, true, (265611/1000000)⟩, ⟨478, true, (208203/1000000)⟩, ⟨467, true, (44921/250000)⟩, ⟨236, true, (4177/31250)⟩, ⟨678, true, (157267/1000000)⟩, ⟨567, true, (122239/1000000)⟩, ⟨123, true, (211123/500000)⟩, ⟨79, true, (45447/250000)⟩, ⟨568, true, (243673/1000000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (43599/250000)⟩, ⟨168, true, (84661/500000)⟩, ⟨178, true, (38509/250000)⟩, ⟨157, true, (101787/1000000)⟩, ⟨36, true, (54297/500000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (49909/500000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 37, 40, 43, 44, 45, 49, 51, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [26, 10, 3], ⟨37, true, (95557/250000)⟩⟩, ⟨.polynomial 43, [23, 74, 10], ⟨48, true, (236329/500000)⟩⟩, ⟨.polynomial 1, [77, 4, 27], ⟨15, true, (1997/5000)⟩⟩, ⟨.polynomial 44, [15, 76, 23], ⟨58, true, (150571/250000)⟩⟩, ⟨.polynomial 45, [79, 23, 10], ⟨59, true, (12743/31250)⟩⟩, ⟨.polynomial 2, [16, 78, 28], ⟨18, true, (117499/250000)⟩⟩, ⟨.polynomial 46, [16, 79, 22], ⟨78, true, (204307/500000)⟩⟩, ⟨.polynomial 47, [76, 28, 16], ⟨248, true, (197413/500000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (197413/500000)⟩, ⟨78, true, (204307/500000)⟩, ⟨18, true, (117499/250000)⟩, ⟨59, true, (12743/31250)⟩, ⟨58, true, (150571/250000)⟩, ⟨15, true, (1997/5000)⟩, ⟨48, true, (236329/500000)⟩, ⟨37, true, (95557/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [64, 22, 12], ⟨146, true, (216289/500000)⟩⟩, ⟨.polynomial 4, [65, 22, 33], ⟨148, true, (455239/1000000)⟩⟩, ⟨.polynomial 61, [35, 27, 14], ⟨156, true, (4799/12500)⟩⟩, ⟨.polynomial 5, [89, 84, 88, 23, 55], ⟨36, true, (108597/1000000)⟩⟩, ⟨.polynomial 9, [12, 66, 86, 75, 57], ⟨139, true, (7579/50000)⟩⟩, ⟨.polynomial 50, [7, 66, 87, 37, 55], ⟨189, true, (139149/1000000)⟩⟩, ⟨.polynomial 51, [77, 70, 15, 74, 50], ⟨157, true, (102133/1000000)⟩⟩, ⟨.polynomial 52, [71, 10, 68, 91, 70, 90, 60], ⟨479, true, (19767/200000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (19767/200000)⟩, ⟨157, true, (102133/1000000)⟩, ⟨189, true, (139149/1000000)⟩, ⟨139, true, (7579/50000)⟩, ⟨36, true, (108597/1000000)⟩, ⟨156, true, (4799/12500)⟩, ⟨148, true, (455239/1000000)⟩, ⟨146, true, (216289/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [68, 13, 2, 91, 69, 12, 59], ⟨178, true, (40189/250000)⟩⟩, ⟨.polynomial 16, [87, 90, 8, 97, 86, 11, 63], ⟨126, true, (100711/500000)⟩⟩, ⟨.polynomial 53, [85, 91, 9, 95, 80, 16, 59], ⟨346, true, (201751/1000000)⟩⟩, ⟨.polynomial 17, [82, 92, 8, 96, 81, 15, 60], ⟨356, true, (105963/500000)⟩⟩, ⟨.polynomial 19, [82, 12, 81, 90, 48, 89, 60], ⟨168, true, (17177/100000)⟩⟩, ⟨.polynomial 20, [105, 83, 90, 21, 102, 88, 60], ⟨46, true, (176939/1000000)⟩⟩, ⟨.polynomial 54, [103, 50, 95, 40, 102, 84, 71], ⟨268, true, (98317/1000000)⟩⟩, ⟨.polynomial 21, [99, 24, 82, 23, 98, 90, 58], ⟨47, true, (82089/500000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (82089/500000)⟩, ⟨268, true, (98317/1000000)⟩, ⟨46, true, (176939/1000000)⟩, ⟨168, true, (17177/100000)⟩, ⟨356, true, (105963/500000)⟩, ⟨346, true, (201751/1000000)⟩, ⟨126, true, (100711/500000)⟩, ⟨178, true, (40189/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [36, 52, 97, 87, 20, 86, 73], ⟨568, true, (4921/20000)⟩⟩, ⟨.polynomial 24, [103, 81, 100, 92, 24, 85, 72], ⟨357, true, (5801/25000)⟩⟩, ⟨.polynomial 25, [101, 16, 19, 86, 22, 82, 73], ⟨578, true, (197633/1000000)⟩⟩, ⟨.polynomial 62, [24, 79, 21, 33, 23, 80, 58], ⟨79, true, (19203/100000)⟩⟩, ⟨.polynomial 55, [91, 80, 56, 34, 57, 81, 59], ⟨379, true, (115337/1000000)⟩⟩, ⟨.polynomial 31, [17, 40, 91], ⟨13, true, (409271/1000000)⟩⟩, ⟨.polynomial 57, [6, 32, 86], ⟨14, true, (461791/1000000)⟩⟩, ⟨.polynomial 32, [9, 104, 40], ⟨48, true, (475201/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (475201/1000000)⟩, ⟨14, true, (461791/1000000)⟩, ⟨13, true, (409271/1000000)⟩, ⟨379, true, (115337/1000000)⟩, ⟨79, true, (19203/100000)⟩, ⟨578, true, (197633/1000000)⟩, ⟨357, true, (5801/25000)⟩, ⟨568, true, (4921/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [107, 34, 17], ⟨15, true, (199873/500000)⟩⟩, ⟨.polynomial 34, [108, 5, 39], ⟨59, true, (209009/500000)⟩⟩, ⟨.polynomial 35, [45, 107, 13], ⟨18, true, (118111/250000)⟩⟩, ⟨.polynomial 58, [50, 104, 16], ⟨234, true, (85683/200000)⟩⟩, ⟨.polynomial 36, [105, 13, 45], ⟨248, true, (396579/1000000)⟩⟩, ⟨.polynomial 59, [19, 14, 16], ⟨128, true, (471509/1000000)⟩⟩, ⟨.polynomial 38, [12, 9, 44], ⟨359, true, (96073/200000)⟩⟩, ⟨.polynomial 39, [95, 52, 22], ⟨148, true, (461959/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (461959/1000000)⟩, ⟨359, true, (96073/200000)⟩, ⟨128, true, (471509/1000000)⟩, ⟨248, true, (396579/1000000)⟩, ⟨234, true, (85683/200000)⟩, ⟨18, true, (118111/250000)⟩, ⟨59, true, (209009/500000)⟩, ⟨15, true, (199873/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [53, 24, 92], ⟨489, true, (200019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [92, 22, 19, 29, 116, 15, 100], ⟨567, true, (1934/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 22, 54, 30, 116, 29, 96], ⟨169, true, (110751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 105, 54, 31, 11, 108, 3], ⟨468, true, (103783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [93, 106, 55, 32, 37, 52, 27], ⟨678, true, (81891/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [92, 101, 47, 21, 11, 102, 99], ⟨579, true, (66571/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [92, 2, 119, 24, 131, 10, 118], ⟨236, true, (67213/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [92, 32, 49, 122, 131, 118, 117], ⟨247, true, (258213/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (258213/1000000)⟩, ⟨236, true, (67213/500000)⟩, ⟨579, true, (66571/500000)⟩, ⟨678, true, (81891/500000)⟩, ⟨468, true, (103783/500000)⟩, ⟨169, true, (110751/1000000)⟩, ⟨567, true, (1934/15625)⟩, ⟨489, true, (200019/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (258213/1000000)⟩, ⟨236, true, (67213/500000)⟩, ⟨579, true, (66571/500000)⟩, ⟨678, true, (81891/500000)⟩, ⟨169, true, (110751/1000000)⟩, ⟨567, true, (1934/15625)⟩, ⟨489, true, (200019/500000)⟩, ⟨148, true, (461959/1000000)⟩, ⟨359, true, (96073/200000)⟩, ⟨128, true, (471509/1000000)⟩, ⟨248, true, (396579/1000000)⟩, ⟨18, true, (118111/250000)⟩, ⟨15, true, (199873/500000)⟩, ⟨48, true, (475201/1000000)⟩, ⟨14, true, (461791/1000000)⟩, ⟨13, true, (409271/1000000)⟩, ⟨79, true, (19203/100000)⟩, ⟨578, true, (197633/1000000)⟩, ⟨568, true, (4921/20000)⟩, ⟨47, true, (82089/500000)⟩, ⟨268, true, (98317/1000000)⟩, ⟨46, true, (176939/1000000)⟩, ⟨168, true, (17177/100000)⟩, ⟨356, true, (105963/500000)⟩, ⟨346, true, (201751/1000000)⟩, ⟨126, true, (100711/500000)⟩, ⟨178, true, (40189/250000)⟩, ⟨479, true, (19767/200000)⟩, ⟨157, true, (102133/1000000)⟩, ⟨139, true, (7579/50000)⟩, ⟨36, true, (108597/1000000)⟩, ⟨146, true, (216289/500000)⟩, ⟨78, true, (204307/500000)⟩, ⟨137, true, (222987/1000000)⟩, ⟨17, true, (204613/1000000)⟩, ⟨127, true, (27773/125000)⟩, ⟨27, true, (117253/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 41, 49, 50, 53, 55, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 28, 34, 84, 21, 37, 31], ⟨467, true, (9149/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [53, 3, 17, 85, 14, 68, 7], ⟨478, true, (213367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 26, 80, 3, 94, 89, 87], ⟨56, true, (33203/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 27, 81, 4, 94, 18, 17], ⟨16, true, (212681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 75, 29, 5, 14, 78, 11], ⟨468, true, (105463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 70, 40, 5, 86, 79, 43], ⟨378, true, (114847/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 1, 26, 84, 42, 25, 38], ⟨67, true, (165299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 72, 40, 82, 101, 100, 98], ⟨27, true, (29381/250000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (29381/250000)⟩, ⟨67, true, (165299/1000000)⟩, ⟨378, true, (114847/1000000)⟩, ⟨468, true, (105463/500000)⟩, ⟨16, true, (212681/1000000)⟩, ⟨56, true, (33203/125000)⟩, ⟨478, true, (213367/1000000)⟩, ⟨467, true, (9149/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 73, 41, 83, 16, 74, 71], ⟨579, true, (134101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [50, 70, 36, 7, 88, 18, 86], ⟨127, true, (14131/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 71, 37, 8, 41, 32, 14], ⟨167, true, (41003/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 37, 28, 39, 34, 82, 81], ⟨367, true, (23317/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [51, 73, 3, 29, 24, 23, 95], ⟨17, true, (209221/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 74, 4, 30, 85, 51, 42], ⟨137, true, (44943/200000)⟩⟩, ⟨.polynomial 0, [44, 10, 85], ⟨13, true, (207139/500000)⟩⟩, ⟨.polynomial 42, [45, 8, 3], ⟨37, true, (390481/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (390481/1000000)⟩, ⟨13, true, (207139/500000)⟩, ⟨137, true, (44943/200000)⟩, ⟨17, true, (209221/1000000)⟩, ⟨367, true, (23317/200000)⟩, ⟨167, true, (41003/250000)⟩, ⟨127, true, (14131/62500)⟩, ⟨579, true, (134101/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [37, 98, 11], ⟨48, true, (96173/200000)⟩⟩, ⟨.polynomial 1, [101, 4, 45], ⟨15, true, (202177/500000)⟩⟩, ⟨.polynomial 44, [15, 100, 36], ⟨58, true, (302337/500000)⟩⟩, ⟨.polynomial 45, [103, 35, 10], ⟨59, true, (419131/1000000)⟩⟩, ⟨.polynomial 2, [16, 102, 42], ⟨18, true, (477451/1000000)⟩⟩, ⟨.polynomial 46, [14, 103, 24], ⟨78, true, (422081/1000000)⟩⟩, ⟨.polynomial 3, [23, 47, 93], ⟨123, true, (26803/62500)⟩⟩, ⟨.polynomial 47, [101, 43, 18], ⟨248, true, (402243/1000000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (402243/1000000)⟩, ⟨123, true, (26803/62500)⟩, ⟨78, true, (422081/1000000)⟩, ⟨18, true, (477451/1000000)⟩, ⟨59, true, (419131/1000000)⟩, ⟨58, true, (302337/500000)⟩, ⟨15, true, (202177/500000)⟩, ⟨48, true, (96173/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨248, true, (402243/1000000)⟩, ⟨123, true, (26803/62500)⟩, ⟨78, true, (422081/1000000)⟩, ⟨18, true, (477451/1000000)⟩, ⟨59, true, (419131/1000000)⟩, ⟨58, true, (302337/500000)⟩, ⟨15, true, (202177/500000)⟩, ⟨48, true, (96173/200000)⟩, ⟨37, true, (390481/1000000)⟩, ⟨13, true, (207139/500000)⟩, ⟨137, true, (44943/200000)⟩, ⟨17, true, (209221/1000000)⟩, ⟨167, true, (41003/250000)⟩, ⟨127, true, (14131/62500)⟩, ⟨579, true, (134101/1000000)⟩, ⟨27, true, (29381/250000)⟩, ⟨378, true, (114847/1000000)⟩, ⟨468, true, (105463/500000)⟩, ⟨16, true, (212681/1000000)⟩, ⟨56, true, (33203/125000)⟩, ⟨478, true, (213367/1000000)⟩, ⟨467, true, (9149/50000)⟩, ⟨236, true, (67213/500000)⟩, ⟨567, true, (1934/15625)⟩, ⟨178, true, (40189/250000)⟩, ⟨157, true, (102133/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 29, 50, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 48, [54, 21, 12], ⟨146, true, (54999/125000)⟩⟩, ⟨.polynomial 4, [55, 21, 25], ⟨148, true, (467123/1000000)⟩⟩, ⟨.polynomial 61, [27, 25, 14], ⟨156, true, (389921/1000000)⟩⟩, ⟨.polynomial 5, [79, 74, 78, 22, 45], ⟨36, true, (54299/500000)⟩⟩, ⟨.polynomial 9, [13, 56, 76, 65, 47], ⟨139, true, (76143/500000)⟩⟩, ⟨.polynomial 50, [8, 56, 77, 29, 45], ⟨189, true, (14231/100000)⟩⟩, ⟨.polynomial 51, [67, 60, 16, 64, 40], ⟨157, true, (102377/1000000)⟩⟩, ⟨.polynomial 52, [61, 11, 58, 81, 60, 80, 50], ⟨479, true, (20087/200000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (20087/200000)⟩, ⟨157, true, (102377/1000000)⟩, ⟨189, true, (14231/100000)⟩, ⟨139, true, (76143/500000)⟩, ⟨36, true, (54299/500000)⟩, ⟨156, true, (389921/1000000)⟩, ⟨148, true, (467123/1000000)⟩, ⟨146, true, (54999/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [58, 14, 2, 81, 59, 13, 49], ⟨178, true, (40559/250000)⟩⟩, ⟨.polynomial 16, [77, 80, 8, 87, 76, 12, 53], ⟨126, true, (20341/100000)⟩⟩, ⟨.polynomial 53, [75, 81, 9, 85, 70, 17, 49], ⟨346, true, (203831/1000000)⟩⟩, ⟨.polynomial 17, [72, 82, 8, 86, 71, 16, 50], ⟨356, true, (53271/250000)⟩⟩, ⟨.polynomial 19, [72, 12, 71, 80, 39, 79, 50], ⟨168, true, (34563/200000)⟩⟩, ⟨.polynomial 20, [95, 73, 80, 22, 92, 78, 50], ⟨46, true, (35529/200000)⟩⟩, ⟨.polynomial 54, [93, 41, 85, 15, 92, 74, 61], ⟨268, true, (99247/1000000)⟩⟩, ⟨.polynomial 21, [89, 25, 72, 24, 88, 80, 48], ⟨47, true, (33021/200000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (33021/200000)⟩, ⟨268, true, (99247/1000000)⟩, ⟨46, true, (35529/200000)⟩, ⟨168, true, (34563/200000)⟩, ⟨356, true, (53271/250000)⟩, ⟨346, true, (203831/1000000)⟩, ⟨126, true, (20341/100000)⟩, ⟨178, true, (40559/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [35, 43, 87, 77, 21, 76, 63], ⟨568, true, (24639/100000)⟩⟩, ⟨.polynomial 24, [93, 71, 90, 82, 25, 75, 62], ⟨357, true, (233393/1000000)⟩⟩, ⟨.polynomial 25, [91, 16, 20, 76, 23, 72, 63], ⟨578, true, (40321/200000)⟩⟩, ⟨.polynomial 62, [25, 69, 22, 33, 24, 70, 48], ⟨79, true, (194751/1000000)⟩⟩, ⟨.polynomial 31, [16, 38, 80], ⟨13, true, (414279/1000000)⟩⟩, ⟨.polynomial 57, [5, 32, 75], ⟨14, true, (233663/500000)⟩⟩, ⟨.polynomial 32, [8, 93, 39], ⟨48, true, (481571/1000000)⟩⟩, ⟨.polynomial 33, [96, 34, 16], ⟨15, true, (202299/500000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (202299/500000)⟩, ⟨48, true, (481571/1000000)⟩, ⟨14, true, (233663/500000)⟩, ⟨13, true, (414279/1000000)⟩, ⟨79, true, (194751/1000000)⟩, ⟨578, true, (40321/200000)⟩, ⟨357, true, (233393/1000000)⟩, ⟨568, true, (24639/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [42, 95, 11], ⟨18, true, (14953/31250)⟩⟩, ⟨.polynomial 58, [47, 92, 14], ⟨234, true, (431257/1000000)⟩⟩, ⟨.polynomial 36, [93, 11, 43], ⟨248, true, (403173/1000000)⟩⟩, ⟨.polynomial 59, [17, 12, 14], ⟨128, true, (29717/62500)⟩⟩, ⟨.polynomial 39, [82, 48, 19], ⟨148, true, (468603/1000000)⟩⟩, ⟨.polynomial 40, [49, 21, 79], ⟨489, true, (203401/500000)⟩⟩, ⟨.polynomial 63, [11, 44, 80], ⟨589, true, (214353/500000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (431257/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (431257/1000000)⟩, ⟨589, true, (214353/500000)⟩, ⟨489, true, (203401/500000)⟩, ⟨148, true, (468603/1000000)⟩, ⟨128, true, (29717/62500)⟩, ⟨248, true, (403173/1000000)⟩, ⟨234, true, (431257/1000000)⟩, ⟨18, true, (14953/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 21, 18, 28, 105, 14, 89], ⟨567, true, (124199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 21, 52, 29, 105, 28, 85], ⟨169, true, (55483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 94, 52, 30, 36, 50, 25], ⟨678, true, (165937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [79, 52, 106, 21, 118, 9, 105], ⟨236, true, (134777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [79, 29, 47, 109, 118, 105, 104], ⟨247, true, (258279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 30, 48, 110, 23, 63, 36], ⟨467, true, (3683/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [79, 52, 18, 111, 15, 94, 8], ⟨478, true, (21617/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 28, 106, 3, 120, 115, 113], ⟨56, true, (26563/100000)⟩⟩]
def state30 : List Endpoint := [⟨56, true, (26563/100000)⟩, ⟨478, true, (21617/100000)⟩, ⟨467, true, (3683/20000)⟩, ⟨247, true, (258279/1000000)⟩, ⟨236, true, (134777/1000000)⟩, ⟨678, true, (165937/1000000)⟩, ⟨169, true, (55483/500000)⟩, ⟨567, true, (124199/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [78, 29, 107, 4, 120, 19, 18], ⟨16, true, (214713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [78, 101, 31, 5, 14, 104, 12], ⟨468, true, (213409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 96, 55, 5, 112, 105, 69], ⟨378, true, (28713/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [78, 1, 28, 110, 58, 27, 45], ⟨67, true, (83797/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [78, 98, 54, 108, 127, 126, 124], ⟨27, true, (58857/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [76, 36, 6, 99, 100, 97, 14], ⟨579, true, (67231/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [76, 96, 38, 7, 114, 18, 112], ⟨127, true, (113791/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [77, 97, 39, 8, 46, 34, 13], ⟨167, true, (82743/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (82743/500000)⟩, ⟨127, true, (113791/500000)⟩, ⟨579, true, (67231/500000)⟩, ⟨27, true, (58857/500000)⟩, ⟨67, true, (83797/500000)⟩, ⟨378, true, (28713/250000)⟩, ⟨468, true, (213409/1000000)⟩, ⟨16, true, (214713/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (82743/500000)⟩, ⟨127, true, (113791/500000)⟩, ⟨579, true, (67231/500000)⟩, ⟨27, true, (58857/500000)⟩, ⟨67, true, (83797/500000)⟩, ⟨378, true, (28713/250000)⟩, ⟨468, true, (213409/1000000)⟩, ⟨16, true, (214713/1000000)⟩, ⟨56, true, (26563/100000)⟩, ⟨478, true, (21617/100000)⟩, ⟨467, true, (3683/20000)⟩, ⟨236, true, (134777/1000000)⟩, ⟨678, true, (165937/1000000)⟩, ⟨567, true, (124199/1000000)⟩, ⟨123, true, (431257/1000000)⟩, ⟨18, true, (14953/31250)⟩, ⟨15, true, (202299/500000)⟩, ⟨79, true, (194751/1000000)⟩, ⟨578, true, (40321/200000)⟩, ⟨568, true, (24639/100000)⟩, ⟨268, true, (99247/1000000)⟩, ⟨46, true, (35529/200000)⟩, ⟨168, true, (34563/200000)⟩, ⟨356, true, (53271/250000)⟩, ⟨178, true, (40559/250000)⟩, ⟨157, true, (102377/1000000)⟩, ⟨139, true, (76143/500000)⟩, ⟨36, true, (54299/500000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 23, 24, 28, 29, 31, 33, 34, 35, 36, 39, 41, 43, 44, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 24, 18, 25, 23, 62, 61], ⟨367, true, (117033/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [31, 53, 3, 19, 17, 16, 75], ⟨17, true, (26409/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [32, 54, 4, 20, 65, 31, 28], ⟨137, true, (112597/500000)⟩⟩, ⟨.polynomial 0, [30, 10, 65], ⟨13, true, (416311/1000000)⟩⟩, ⟨.polynomial 42, [31, 8, 3], ⟨37, true, (15729/40000)⟩⟩, ⟨.polynomial 43, [26, 78, 11], ⟨48, true, (242027/500000)⟩⟩, ⟨.polynomial 1, [81, 4, 31], ⟨15, true, (406649/1000000)⟩⟩, ⟨.polynomial 44, [15, 80, 26], ⟨58, true, (30251/50000)⟩⟩]
def state32 : List Endpoint := [⟨58, true, (30251/50000)⟩, ⟨15, true, (406649/1000000)⟩, ⟨48, true, (242027/500000)⟩, ⟨37, true, (15729/40000)⟩, ⟨13, true, (416311/1000000)⟩, ⟨137, true, (112597/500000)⟩, ⟨17, true, (26409/125000)⟩, ⟨367, true, (117033/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [83, 25, 10], ⟨59, true, (422213/1000000)⟩⟩, ⟨.polynomial 2, [16, 82, 31], ⟨18, true, (30033/62500)⟩⟩, ⟨.polynomial 46, [14, 83, 22], ⟨78, true, (426531/1000000)⟩⟩, ⟨.polynomial 47, [80, 31, 17], ⟨248, true, (50707/125000)⟩⟩, ⟨.polynomial 48, [68, 22, 12], ⟨146, true, (110659/250000)⟩⟩, ⟨.polynomial 4, [69, 22, 37], ⟨148, true, (235703/500000)⟩⟩, ⟨.polynomial 61, [39, 27, 14], ⟨156, true, (196031/500000)⟩⟩, ⟨.polynomial 5, [93, 88, 92, 23, 59], ⟨36, true, (108599/1000000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (108599/1000000)⟩, ⟨156, true, (196031/500000)⟩, ⟨148, true, (235703/500000)⟩, ⟨146, true, (110659/250000)⟩, ⟨248, true, (50707/125000)⟩, ⟨78, true, (426531/1000000)⟩, ⟨18, true, (30033/62500)⟩, ⟨59, true, (422213/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 9, [12, 70, 90, 79, 61], ⟨139, true, (38143/250000)⟩⟩, ⟨.polynomial 50, [7, 70, 91, 41, 59], ⟨189, true, (71663/500000)⟩⟩, ⟨.polynomial 51, [81, 74, 15, 78, 54], ⟨157, true, (25611/250000)⟩⟩, ⟨.polynomial 52, [75, 10, 72, 95, 74, 94, 64], ⟨479, true, (10087/100000)⟩⟩, ⟨.polynomial 15, [72, 13, 2, 95, 73, 12, 63], ⟨178, true, (162751/1000000)⟩⟩, ⟨.polynomial 16, [91, 94, 8, 101, 90, 11, 67], ⟨126, true, (20417/100000)⟩⟩, ⟨.polynomial 53, [89, 95, 9, 99, 84, 16, 63], ⟨346, true, (40921/200000)⟩⟩, ⟨.polynomial 17, [86, 96, 8, 100, 85, 15, 64], ⟨356, true, (42687/200000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (42687/200000)⟩, ⟨346, true, (40921/200000)⟩, ⟨126, true, (20417/100000)⟩, ⟨178, true, (162751/1000000)⟩, ⟨479, true, (10087/100000)⟩, ⟨157, true, (25611/250000)⟩, ⟨189, true, (71663/500000)⟩, ⟨139, true, (38143/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [86, 12, 85, 94, 53, 93, 64], ⟨168, true, (10831/62500)⟩⟩, ⟨.polynomial 20, [109, 87, 94, 21, 106, 92, 64], ⟨46, true, (177931/1000000)⟩⟩, ⟨.polynomial 54, [107, 55, 99, 40, 106, 88, 75], ⟨268, true, (99587/1000000)⟩⟩, ⟨.polynomial 21, [103, 24, 86, 23, 102, 94, 62], ⟨47, true, (165431/1000000)⟩⟩, ⟨.polynomial 23, [36, 57, 101, 91, 20, 90, 77], ⟨568, true, (246441/1000000)⟩⟩, ⟨.polynomial 24, [107, 85, 104, 96, 24, 89, 76], ⟨357, true, (233843/1000000)⟩⟩, ⟨.polynomial 25, [105, 16, 19, 90, 22, 86, 77], ⟨578, true, (202907/1000000)⟩⟩, ⟨.polynomial 62, [24, 83, 21, 33, 23, 84, 62], ⟨79, true, (195777/1000000)⟩⟩]
def state35 : List Endpoint := [⟨79, true, (195777/1000000)⟩, ⟨578, true, (202907/1000000)⟩, ⟨357, true, (233843/1000000)⟩, ⟨568, true, (246441/1000000)⟩, ⟨47, true, (165431/1000000)⟩, ⟨268, true, (99587/1000000)⟩, ⟨46, true, (177931/1000000)⟩, ⟨168, true, (10831/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨79, true, (195777/1000000)⟩, ⟨578, true, (202907/1000000)⟩, ⟨357, true, (233843/1000000)⟩, ⟨568, true, (246441/1000000)⟩, ⟨47, true, (165431/1000000)⟩, ⟨268, true, (99587/1000000)⟩, ⟨46, true, (177931/1000000)⟩, ⟨168, true, (10831/62500)⟩, ⟨356, true, (42687/200000)⟩, ⟨346, true, (40921/200000)⟩, ⟨126, true, (20417/100000)⟩, ⟨178, true, (162751/1000000)⟩, ⟨479, true, (10087/100000)⟩, ⟨157, true, (25611/250000)⟩, ⟨139, true, (38143/250000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨146, true, (110659/250000)⟩, ⟨78, true, (426531/1000000)⟩, ⟨137, true, (112597/500000)⟩, ⟨17, true, (26409/125000)⟩, ⟨127, true, (113791/500000)⟩, ⟨579, true, (67231/500000)⟩, ⟨27, true, (58857/500000)⟩, ⟨378, true, (28713/250000)⟩, ⟨468, true, (213409/1000000)⟩, ⟨16, true, (214713/1000000)⟩, ⟨56, true, (26563/100000)⟩, ⟨478, true, (21617/100000)⟩, ⟨236, true, (134777/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 29, 30, 33, 34, 35, 37, 38, 39, 40, 41, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [15, 25, 62], ⟨13, true, (52039/125000)⟩⟩, ⟨.polynomial 57, [5, 20, 57], ⟨14, true, (469703/1000000)⟩⟩, ⟨.polynomial 32, [8, 75, 26], ⟨48, true, (24217/50000)⟩⟩, ⟨.polynomial 33, [78, 22, 16], ⟨15, true, (101679/250000)⟩⟩, ⟨.polynomial 35, [29, 77, 11], ⟨18, true, (481009/1000000)⟩⟩, ⟨.polynomial 58, [33, 74, 14], ⟨234, true, (216191/500000)⟩⟩, ⟨.polynomial 36, [75, 11, 30], ⟨248, true, (101499/250000)⟩⟩, ⟨.polynomial 59, [17, 12, 14], ⟨128, true, (477053/1000000)⟩⟩]
def state36 : List Endpoint := [⟨128, true, (477053/1000000)⟩, ⟨248, true, (101499/250000)⟩, ⟨234, true, (216191/500000)⟩, ⟨18, true, (481009/1000000)⟩, ⟨15, true, (101679/250000)⟩, ⟨48, true, (24217/50000)⟩, ⟨14, true, (469703/1000000)⟩, ⟨13, true, (52039/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [64, 35, 19], ⟨148, true, (471921/1000000)⟩⟩, ⟨.polynomial 40, [36, 21, 61], ⟨489, true, (10251/25000)⟩⟩, ⟨.polynomial 63, [11, 31, 62], ⟨589, true, (430369/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (216191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 21, 18, 27, 87, 14, 71], ⟨567, true, (2487/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 21, 39, 28, 87, 27, 67], ⟨169, true, (111053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 76, 39, 29, 31, 37, 25], ⟨678, true, (41663/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [61, 39, 88, 21, 100, 9, 87], ⟨236, true, (33729/250000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (33729/250000)⟩, ⟨678, true, (41663/250000)⟩, ⟨169, true, (111053/1000000)⟩, ⟨567, true, (2487/20000)⟩, ⟨123, true, (216191/500000)⟩, ⟨589, true, (430369/1000000)⟩, ⟨489, true, (10251/25000)⟩, ⟨148, true, (471921/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 29, 35, 91, 100, 87, 86], ⟨247, true, (64577/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 30, 36, 92, 23, 46, 33], ⟨467, true, (184571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [62, 39, 18, 93, 15, 76, 8], ⟨478, true, (217403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 28, 88, 3, 102, 97, 95], ⟨56, true, (265633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 29, 89, 4, 102, 19, 18], ⟨16, true, (53891/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [61, 83, 31, 5, 14, 86, 12], ⟨468, true, (53641/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 78, 42, 5, 94, 87, 52], ⟨378, true, (22971/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 1, 28, 92, 45, 27, 40], ⟨67, true, (168429/1000000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (168429/1000000)⟩, ⟨378, true, (22971/200000)⟩, ⟨468, true, (53641/250000)⟩, ⟨16, true, (53891/250000)⟩, ⟨56, true, (265633/1000000)⟩, ⟨478, true, (217403/1000000)⟩, ⟨467, true, (184571/1000000)⟩, ⟨247, true, (64577/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 80, 42, 90, 109, 108, 106], ⟨27, true, (58883/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [59, 36, 6, 81, 82, 79, 14], ⟨579, true, (134667/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 78, 38, 7, 96, 18, 94], ⟨127, true, (45613/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 79, 39, 8, 43, 34, 13], ⟨167, true, (20753/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 39, 29, 41, 36, 90, 89], ⟨367, true, (5859/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [60, 81, 3, 30, 25, 24, 103], ⟨17, true, (53043/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 82, 4, 31, 93, 60, 44], ⟨137, true, (225389/1000000)⟩⟩, ⟨.polynomial 0, [46, 10, 93], ⟨13, true, (417163/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (417163/1000000)⟩, ⟨137, true, (225389/1000000)⟩, ⟨17, true, (53043/250000)⟩, ⟨367, true, (5859/50000)⟩, ⟨167, true, (20753/125000)⟩, ⟨127, true, (45613/200000)⟩, ⟨579, true, (134667/1000000)⟩, ⟨27, true, (58883/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (417163/1000000)⟩, ⟨137, true, (225389/1000000)⟩, ⟨17, true, (53043/250000)⟩, ⟨367, true, (5859/50000)⟩, ⟨167, true, (20753/125000)⟩, ⟨127, true, (45613/200000)⟩, ⟨579, true, (134667/1000000)⟩, ⟨27, true, (58883/500000)⟩, ⟨67, true, (168429/1000000)⟩, ⟨378, true, (22971/200000)⟩, ⟨468, true, (53641/250000)⟩, ⟨16, true, (53891/250000)⟩, ⟨56, true, (265633/1000000)⟩, ⟨478, true, (217403/1000000)⟩, ⟨467, true, (184571/1000000)⟩, ⟨236, true, (33729/250000)⟩, ⟨678, true, (41663/250000)⟩, ⟨567, true, (2487/20000)⟩, ⟨123, true, (216191/500000)⟩, ⟨79, true, (195777/1000000)⟩, ⟨568, true, (246441/1000000)⟩, ⟨268, true, (99587/1000000)⟩, ⟨46, true, (177931/1000000)⟩, ⟨168, true, (10831/62500)⟩, ⟨178, true, (162751/1000000)⟩, ⟨157, true, (25611/250000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 32, 35, 37, 38, 39, 43, 45, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [26, 8, 3], ⟨37, true, (12319/31250)⟩⟩, ⟨.polynomial 43, [23, 71, 11], ⟨48, true, (97099/200000)⟩⟩, ⟨.polynomial 1, [74, 4, 27], ⟨15, true, (6369/15625)⟩⟩, ⟨.polynomial 44, [15, 73, 23], ⟨58, true, (302537/500000)⟩⟩, ⟨.polynomial 45, [76, 23, 10], ⟨59, true, (105861/250000)⟩⟩, ⟨.polynomial 2, [16, 75, 28], ⟨18, true, (24093/50000)⟩⟩, ⟨.polynomial 46, [14, 76, 22], ⟨78, true, (428081/1000000)⟩⟩, ⟨.polynomial 47, [73, 28, 17], ⟨248, true, (407151/1000000)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (407151/1000000)⟩, ⟨78, true, (428081/1000000)⟩, ⟨18, true, (24093/50000)⟩, ⟨59, true, (105861/250000)⟩, ⟨58, true, (302537/500000)⟩, ⟨15, true, (6369/15625)⟩, ⟨48, true, (97099/200000)⟩, ⟨37, true, (12319/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [62, 22, 12], ⟨146, true, (88719/200000)⟩⟩, ⟨.polynomial 4, [63, 22, 33], ⟨148, true, (236577/500000)⟩⟩, ⟨.polynomial 61, [35, 27, 14], ⟨156, true, (196409/500000)⟩⟩, ⟨.polynomial 9, [11, 63, 82, 72, 54], ⟨139, true, (38173/250000)⟩⟩, ⟨.polynomial 50, [6, 63, 83, 36, 53], ⟨189, true, (71869/500000)⟩⟩, ⟨.polynomial 51, [74, 67, 14, 71, 48], ⟨157, true, (12809/125000)⟩⟩, ⟨.polynomial 52, [68, 9, 65, 87, 67, 86, 57], ⟨479, true, (101043/1000000)⟩⟩, ⟨.polynomial 15, [65, 12, 2, 87, 66, 11, 57], ⟨178, true, (162953/1000000)⟩⟩]
def state41 : List Endpoint := [⟨178, true, (162953/1000000)⟩, ⟨479, true, (101043/1000000)⟩, ⟨157, true, (12809/125000)⟩, ⟨189, true, (71869/500000)⟩, ⟨139, true, (38173/250000)⟩, ⟨156, true, (196409/500000)⟩, ⟨148, true, (236577/500000)⟩, ⟨146, true, (88719/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [83, 86, 7, 93, 82, 10, 60], ⟨126, true, (25559/125000)⟩⟩, ⟨.polynomial 53, [82, 87, 8, 91, 77, 15, 57], ⟨346, true, (204921/1000000)⟩⟩, ⟨.polynomial 17, [79, 88, 7, 92, 78, 14, 58], ⟨356, true, (213551/1000000)⟩⟩, ⟨.polynomial 19, [79, 11, 78, 86, 47, 85, 58], ⟨168, true, (173507/1000000)⟩⟩, ⟨.polynomial 20, [101, 80, 86, 20, 98, 85, 58], ⟨46, true, (178051/1000000)⟩⟩, ⟨.polynomial 54, [99, 49, 91, 39, 98, 81, 68], ⟨268, true, (19949/200000)⟩⟩, ⟨.polynomial 21, [95, 23, 79, 22, 94, 87, 56], ⟨47, true, (82783/500000)⟩⟩, ⟨.polynomial 23, [35, 51, 93, 84, 19, 83, 70], ⟨568, true, (246449/1000000)⟩⟩]
def state42 : List Endpoint := [⟨568, true, (246449/1000000)⟩, ⟨47, true, (82783/500000)⟩, ⟨268, true, (19949/200000)⟩, ⟨46, true, (178051/1000000)⟩, ⟨168, true, (173507/1000000)⟩, ⟨356, true, (213551/1000000)⟩, ⟨346, true, (204921/1000000)⟩, ⟨126, true, (25559/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [99, 78, 96, 89, 23, 82, 69], ⟨357, true, (58501/250000)⟩⟩, ⟨.polynomial 25, [97, 15, 18, 83, 21, 79, 70], ⟨578, true, (25423/125000)⟩⟩, ⟨.polynomial 62, [23, 76, 20, 32, 22, 77, 56], ⟨79, true, (196237/1000000)⟩⟩, ⟨.polynomial 57, [4, 29, 81], ⟨14, true, (235369/500000)⟩⟩, ⟨.polynomial 32, [7, 98, 38], ⟨48, true, (97123/200000)⟩⟩, ⟨.polynomial 33, [101, 31, 15], ⟨15, true, (101911/250000)⟩⟩, ⟨.polynomial 35, [41, 100, 10], ⟨18, true, (482071/1000000)⟩⟩, ⟨.polynomial 58, [46, 97, 13], ⟨234, true, (432837/1000000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (432837/1000000)⟩, ⟨18, true, (482071/1000000)⟩, ⟨15, true, (101911/250000)⟩, ⟨48, true, (97123/200000)⟩, ⟨14, true, (235369/500000)⟩, ⟨79, true, (196237/1000000)⟩, ⟨578, true, (25423/125000)⟩, ⟨357, true, (58501/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 36, [98, 10, 42], ⟨248, true, (407309/1000000)⟩⟩, ⟨.polynomial 39, [87, 46, 17], ⟨148, true, (118339/250000)⟩⟩, ⟨.polynomial 40, [47, 19, 84], ⟨489, true, (205723/500000)⟩⟩, ⟨.polynomial 63, [9, 41, 85], ⟨589, true, (431051/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨123, true, (432837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 19, 16, 63, 109, 12, 94], ⟨567, true, (124407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 19, 50, 64, 109, 26, 90], ⟨169, true, (11109/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 99, 50, 65, 32, 48, 23], ⟨678, true, (83453/500000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (83453/500000)⟩, ⟨169, true, (11109/100000)⟩, ⟨567, true, (124407/1000000)⟩, ⟨123, true, (432837/1000000)⟩, ⟨589, true, (431051/1000000)⟩, ⟨489, true, (205723/500000)⟩, ⟨148, true, (118339/250000)⟩, ⟨248, true, (407309/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [84, 50, 110, 19, 122, 8, 109], ⟨236, true, (33743/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [84, 27, 43, 113, 122, 109, 108], ⟨247, true, (258321/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [85, 28, 44, 114, 21, 69, 33], ⟨467, true, (184727/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [85, 49, 16, 115, 14, 99, 8], ⟨478, true, (217983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [83, 26, 110, 3, 124, 119, 117], ⟨56, true, (132817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [84, 27, 111, 4, 124, 45, 17], ⟨16, true, (26991/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [84, 106, 29, 5, 13, 109, 12], ⟨468, true, (107537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [84, 101, 52, 5, 116, 110, 75], ⟨378, true, (14357/125000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (14357/125000)⟩, ⟨468, true, (107537/500000)⟩, ⟨16, true, (26991/125000)⟩, ⟨56, true, (132817/500000)⟩, ⟨478, true, (217983/1000000)⟩, ⟨467, true, (184727/1000000)⟩, ⟨247, true, (258321/1000000)⟩, ⟨236, true, (33743/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨378, true, (14357/125000)⟩, ⟨468, true, (107537/500000)⟩, ⟨16, true, (26991/125000)⟩, ⟨56, true, (132817/500000)⟩, ⟨478, true, (217983/1000000)⟩, ⟨467, true, (184727/1000000)⟩, ⟨236, true, (33743/250000)⟩, ⟨678, true, (83453/500000)⟩, ⟨169, true, (11109/100000)⟩, ⟨567, true, (124407/1000000)⟩, ⟨123, true, (432837/1000000)⟩, ⟨589, true, (431051/1000000)⟩, ⟨18, true, (482071/1000000)⟩, ⟨15, true, (101911/250000)⟩, ⟨79, true, (196237/1000000)⟩, ⟨578, true, (25423/125000)⟩, ⟨568, true, (246449/1000000)⟩, ⟨47, true, (82783/500000)⟩, ⟨268, true, (19949/200000)⟩, ⟨46, true, (178051/1000000)⟩, ⟨168, true, (173507/1000000)⟩, ⟨356, true, (213551/1000000)⟩, ⟨178, true, (162953/1000000)⟩, ⟨479, true, (101043/1000000)⟩, ⟨157, true, (12809/125000)⟩, ⟨139, true, (38173/250000)⟩, ⟨146, true, (88719/200000)⟩, ⟨78, true, (428081/1000000)⟩, ⟨137, true, (225389/1000000)⟩, ⟨27, true, (58883/500000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 39, 41, 49, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 1, 18, 69, 29, 17, 27], ⟨67, true, (42179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [40, 58, 29, 68, 84, 83, 82], ⟨27, true, (29447/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [38, 24, 6, 59, 60, 57, 13], ⟨579, true, (134751/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [38, 56, 26, 7, 29, 23, 11], ⟨167, true, (16623/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 26, 19, 28, 25, 67, 66], ⟨367, true, (58617/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [38, 58, 2, 20, 18, 17, 78], ⟨17, true, (42511/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 59, 3, 21, 70, 38, 31], ⟨137, true, (225471/1000000)⟩⟩, ⟨.polynomial 0, [37, 9, 70], ⟨13, true, (417527/1000000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (417527/1000000)⟩, ⟨137, true, (225471/1000000)⟩, ⟨17, true, (42511/200000)⟩, ⟨367, true, (58617/500000)⟩, ⟨167, true, (16623/100000)⟩, ⟨579, true, (134751/1000000)⟩, ⟨27, true, (29447/250000)⟩, ⟨67, true, (42179/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [38, 7, 3], ⟨37, true, (394549/1000000)⟩⟩, ⟨.polynomial 43, [28, 81, 10], ⟨48, true, (3889/8000)⟩⟩, ⟨.polynomial 1, [84, 4, 34], ⟨15, true, (408027/1000000)⟩⟩, ⟨.polynomial 44, [14, 83, 27], ⟨58, true, (605083/1000000)⟩⟩, ⟨.polynomial 45, [86, 26, 9], ⟨59, true, (105997/250000)⟩⟩, ⟨.polynomial 2, [15, 85, 33], ⟨18, true, (96487/200000)⟩⟩, ⟨.polynomial 46, [13, 86, 21], ⟨78, true, (214311/500000)⟩⟩, ⟨.polynomial 47, [84, 33, 16], ⟨248, true, (407819/1000000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (407819/1000000)⟩, ⟨78, true, (214311/500000)⟩, ⟨18, true, (96487/200000)⟩, ⟨59, true, (105997/250000)⟩, ⟨58, true, (605083/1000000)⟩, ⟨15, true, (408027/1000000)⟩, ⟨48, true, (3889/8000)⟩, ⟨37, true, (394549/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [73, 21, 12], ⟨146, true, (443957/1000000)⟩⟩, ⟨.polynomial 4, [74, 21, 39], ⟨148, true, (29621/62500)⟩⟩, ⟨.polynomial 61, [42, 27, 14], ⟨156, true, (393109/1000000)⟩⟩, ⟨.polynomial 9, [11, 74, 92, 83, 65], ⟨139, true, (152743/1000000)⟩⟩, ⟨.polynomial 50, [6, 74, 93, 42, 64], ⟨189, true, (143911/1000000)⟩⟩, ⟨.polynomial 51, [85, 78, 14, 82, 60], ⟨157, true, (102483/1000000)⟩⟩, ⟨.polynomial 52, [79, 9, 76, 97, 78, 96, 68], ⟨479, true, (316/3125)⟩⟩, ⟨.polynomial 15, [76, 12, 2, 97, 77, 11, 68], ⟨178, true, (163037/1000000)⟩⟩]
def state48 : List Endpoint := [⟨178, true, (163037/1000000)⟩, ⟨479, true, (316/3125)⟩, ⟨157, true, (102483/1000000)⟩, ⟨189, true, (143911/1000000)⟩, ⟨139, true, (152743/1000000)⟩, ⟨156, true, (393109/1000000)⟩, ⟨148, true, (29621/62500)⟩, ⟨146, true, (443957/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [94, 96, 7, 103, 93, 10, 71], ⟨126, true, (40919/200000)⟩⟩, ⟨.polynomial 53, [93, 97, 8, 101, 88, 15, 68], ⟨346, true, (205051/1000000)⟩⟩, ⟨.polynomial 17, [90, 98, 7, 102, 89, 14, 69], ⟨356, true, (106797/500000)⟩⟩, ⟨.polynomial 19, [90, 11, 89, 97, 59, 96, 69], ⟨168, true, (173601/1000000)⟩⟩, ⟨.polynomial 20, [110, 91, 97, 20, 108, 96, 69], ⟨46, true, (178103/1000000)⟩⟩, ⟨.polynomial 54, [109, 61, 101, 39, 108, 92, 79], ⟨268, true, (99809/1000000)⟩⟩, ⟨.polynomial 21, [105, 23, 90, 22, 104, 98, 68], ⟨47, true, (165623/1000000)⟩⟩, ⟨.polynomial 23, [34, 63, 103, 95, 19, 94, 81], ⟨568, true, (246451/1000000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (246451/1000000)⟩, ⟨47, true, (165623/1000000)⟩, ⟨268, true, (99809/1000000)⟩, ⟨46, true, (178103/1000000)⟩, ⟨168, true, (173601/1000000)⟩, ⟨356, true, (106797/500000)⟩, ⟨346, true, (205051/1000000)⟩, ⟨126, true, (40919/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨568, true, (246451/1000000)⟩, ⟨47, true, (165623/1000000)⟩, ⟨268, true, (99809/1000000)⟩, ⟨46, true, (178103/1000000)⟩, ⟨168, true, (173601/1000000)⟩, ⟨356, true, (106797/500000)⟩, ⟨346, true, (205051/1000000)⟩, ⟨126, true, (40919/200000)⟩, ⟨178, true, (163037/1000000)⟩, ⟨479, true, (316/3125)⟩, ⟨157, true, (102483/1000000)⟩, ⟨139, true, (152743/1000000)⟩, ⟨148, true, (29621/62500)⟩, ⟨146, true, (443957/1000000)⟩, ⟨78, true, (214311/500000)⟩, ⟨18, true, (96487/200000)⟩, ⟨58, true, (605083/1000000)⟩, ⟨15, true, (408027/1000000)⟩, ⟨37, true, (394549/1000000)⟩, ⟨13, true, (417527/1000000)⟩, ⟨137, true, (225471/1000000)⟩, ⟨17, true, (42511/200000)⟩, ⟨579, true, (134751/1000000)⟩, ⟨27, true, (29447/250000)⟩, ⟨378, true, (14357/125000)⟩, ⟨468, true, (107537/500000)⟩, ⟨16, true, (26991/125000)⟩, ⟨56, true, (132817/500000)⟩, ⟨478, true, (217983/1000000)⟩, ⟨236, true, (33743/250000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (100722471943/126002000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (358490687478979/502000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 24, [77, 57, 74, 68, 18, 61, 48], ⟨357, true, (11703/50000)⟩⟩, ⟨.polynomial 25, [75, 13, 15, 62, 17, 58, 49], ⟨578, true, (20357/100000)⟩⟩, ⟨.polynomial 62, [19, 55, 17, 24, 18, 56, 36], ⟨79, true, (196431/1000000)⟩⟩, ⟨.polynomial 57, [4, 24, 60], ⟨14, true, (235589/500000)⟩⟩, ⟨.polynomial 32, [7, 76, 29], ⟨48, true, (486177/1000000)⟩⟩, ⟨.polynomial 33, [79, 26, 15], ⟨15, true, (204019/500000)⟩⟩, ⟨.polynomial 64, [33, 78, 6], ⟨58, true, (121017/200000)⟩⟩, ⟨.polynomial 35, [33, 79, 11], ⟨18, true, (482529/1000000)⟩⟩]
def state50 : List Endpoint := [⟨18, true, (482529/1000000)⟩, ⟨58, true, (121017/200000)⟩, ⟨15, true, (204019/500000)⟩, ⟨48, true, (486177/1000000)⟩, ⟨14, true, (235589/500000)⟩, ⟨79, true, (196431/1000000)⟩, ⟨578, true, (20357/100000)⟩, ⟨357, true, (11703/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [37, 77, 14], ⟨234, true, (433023/1000000)⟩⟩, ⟨.polynomial 36, [78, 11, 34], ⟨248, true, (407883/1000000)⟩⟩, ⟨.polynomial 39, [67, 38, 18], ⟨148, true, (23701/50000)⟩⟩, ⟨.polynomial 40, [39, 20, 64], ⟨489, true, (412103/1000000)⟩⟩, ⟨.polynomial 63, [10, 34, 65], ⟨589, true, (431321/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨123, true, (433023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 20, 17, 44, 88, 13, 74], ⟨567, true, (31107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 20, 42, 45, 88, 26, 70], ⟨169, true, (22221/200000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (22221/200000)⟩, ⟨567, true, (31107/250000)⟩, ⟨123, true, (433023/1000000)⟩, ⟨589, true, (431321/1000000)⟩, ⟨489, true, (412103/1000000)⟩, ⟨148, true, (23701/50000)⟩, ⟨248, true, (407883/1000000)⟩, ⟨234, true, (433023/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 79, 42, 46, 30, 40, 24], ⟨678, true, (166997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [64, 42, 89, 20, 100, 8, 88], ⟨236, true, (26999/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 28, 39, 92, 21, 49, 31], ⟨467, true, (184787/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [64, 41, 16, 93, 14, 78, 7], ⟨478, true, (682/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 26, 89, 2, 101, 39, 16], ⟨16, true, (108041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 84, 28, 3, 11, 87, 10], ⟨468, true, (26913/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [62, 0, 24, 91, 45, 23, 36], ⟨67, true, (84411/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 80, 43, 90, 106, 105, 104], ⟨27, true, (117797/1000000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (117797/1000000)⟩, ⟨67, true, (84411/500000)⟩, ⟨468, true, (26913/125000)⟩, ⟨16, true, (108041/500000)⟩, ⟨478, true, (682/3125)⟩, ⟨467, true, (184787/1000000)⟩, ⟨236, true, (26999/200000)⟩, ⟨678, true, (166997/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [60, 32, 4, 81, 82, 79, 11], ⟨579, true, (26957/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 78, 34, 5, 38, 29, 9], ⟨167, true, (20789/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [59, 79, 1, 24, 20, 18, 99], ⟨17, true, (106359/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 80, 2, 25, 91, 59, 38], ⟨137, true, (112753/500000)⟩⟩, ⟨.polynomial 0, [58, 7, 91], ⟨13, true, (417681/1000000)⟩⟩, ⟨.polynomial 43, [32, 101, 7], ⟨48, true, (486407/1000000)⟩⟩, ⟨.polynomial 1, [104, 3, 40], ⟨15, true, (408201/1000000)⟩⟩, ⟨.polynomial 45, [105, 28, 6], ⟨59, true, (53027/125000)⟩⟩]
def state53 : List Endpoint := [⟨59, true, (53027/125000)⟩, ⟨15, true, (408201/1000000)⟩, ⟨48, true, (486407/1000000)⟩, ⟨13, true, (417681/1000000)⟩, ⟨137, true, (112753/500000)⟩, ⟨17, true, (106359/500000)⟩, ⟨167, true, (20789/125000)⟩, ⟨579, true, (26957/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨59, true, (53027/125000)⟩, ⟨15, true, (408201/1000000)⟩, ⟨48, true, (486407/1000000)⟩, ⟨13, true, (417681/1000000)⟩, ⟨137, true, (112753/500000)⟩, ⟨17, true, (106359/500000)⟩, ⟨167, true, (20789/125000)⟩, ⟨579, true, (26957/200000)⟩, ⟨27, true, (117797/1000000)⟩, ⟨67, true, (84411/500000)⟩, ⟨468, true, (26913/125000)⟩, ⟨16, true, (108041/500000)⟩, ⟨478, true, (682/3125)⟩, ⟨467, true, (184787/1000000)⟩, ⟨236, true, (26999/200000)⟩, ⟨678, true, (166997/1000000)⟩, ⟨567, true, (31107/250000)⟩, ⟨123, true, (433023/1000000)⟩, ⟨58, true, (121017/200000)⟩, ⟨268, true, (99809/1000000)⟩, ⟨168, true, (173601/1000000)⟩, ⟨178, true, (163037/1000000)⟩, ⟨157, true, (102483/1000000)⟩, ⟨378, true, (14357/125000)⟩, ⟨56, true, (132817/500000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨456, true, (134373/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (268500076377/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 25, 34, 36, 40, 42, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [11, 66, 20], ⟨18, true, (482683/1000000)⟩⟩, ⟨.polynomial 46, [10, 67, 16], ⟨78, true, (428819/1000000)⟩⟩, ⟨.polynomial 47, [65, 21, 12], ⟨248, true, (408113/1000000)⟩⟩, ⟨.polynomial 48, [54, 16, 9], ⟨146, true, (444099/1000000)⟩⟩, ⟨.polynomial 4, [55, 16, 25], ⟨148, true, (474277/1000000)⟩⟩, ⟨.polynomial 61, [27, 21, 11], ⟨156, true, (393223/1000000)⟩⟩, ⟨.polynomial 9, [9, 55, 73, 64, 47], ⟨139, true, (30553/200000)⟩⟩, ⟨.polynomial 50, [6, 55, 74, 28, 46], ⟨189, true, (28797/200000)⟩⟩]
def state54 : List Endpoint := [⟨189, true, (28797/200000)⟩, ⟨139, true, (30553/200000)⟩, ⟨156, true, (393223/1000000)⟩, ⟨148, true, (474277/1000000)⟩, ⟨146, true, (444099/1000000)⟩, ⟨248, true, (408113/1000000)⟩, ⟨78, true, (428819/1000000)⟩, ⟨18, true, (482683/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [66, 59, 12, 63, 42], ⟨157, true, (12811/125000)⟩⟩, ⟨.polynomial 52, [60, 9, 57, 78, 59, 77, 50], ⟨479, true, (3161/31250)⟩⟩, ⟨.polynomial 15, [57, 11, 2, 78, 58, 28, 50], ⟨178, true, (2548/15625)⟩⟩, ⟨.polynomial 16, [75, 77, 7, 83, 74, 10, 53], ⟨126, true, (204647/1000000)⟩⟩, ⟨.polynomial 53, [74, 78, 8, 82, 69, 14, 50], ⟨346, true, (102553/500000)⟩⟩, ⟨.polynomial 17, [71, 79, 7, 83, 70, 31, 51], ⟨356, true, (21361/100000)⟩⟩, ⟨.polynomial 19, [71, 11, 70, 78, 41, 77, 51], ⟨168, true, (173643/1000000)⟩⟩, ⟨.polynomial 20, [90, 72, 78, 18, 88, 77, 51], ⟨46, true, (44531/250000)⟩⟩]
def state55 : List Endpoint := [⟨46, true, (44531/250000)⟩, ⟨168, true, (173643/1000000)⟩, ⟨356, true, (21361/100000)⟩, ⟨346, true, (102553/500000)⟩, ⟨126, true, (204647/1000000)⟩, ⟨178, true, (2548/15625)⟩, ⟨479, true, (3161/31250)⟩, ⟨157, true, (12811/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [89, 43, 82, 33, 88, 73, 61], ⟨268, true, (19967/200000)⟩⟩, ⟨.polynomial 21, [86, 21, 71, 20, 85, 79, 50], ⟨47, true, (165647/1000000)⟩⟩, ⟨.polynomial 25, [86, 13, 16, 73, 36, 69, 61], ⟨578, true, (40729/200000)⟩⟩, ⟨.polynomial 62, [20, 66, 18, 26, 37, 67, 48], ⟨79, true, (196513/1000000)⟩⟩, ⟨.polynomial 57, [2, 25, 71], ⟨14, true, (94273/200000)⟩⟩, ⟨.polynomial 32, [5, 87, 31], ⟨48, true, (121607/250000)⟩⟩, ⟨.polynomial 33, [90, 27, 13], ⟨15, true, (204103/500000)⟩⟩, ⟨.polynomial 35, [34, 89, 8], ⟨18, true, (19309/40000)⟩⟩]
def state56 : List Endpoint := [⟨18, true, (19309/40000)⟩, ⟨15, true, (204103/500000)⟩, ⟨48, true, (121607/250000)⟩, ⟨14, true, (94273/200000)⟩, ⟨79, true, (196513/1000000)⟩, ⟨578, true, (40729/200000)⟩, ⟨47, true, (165647/1000000)⟩, ⟨268, true, (19967/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [38, 87, 11], ⟨234, true, (433101/1000000)⟩⟩, ⟨.polynomial 36, [88, 8, 35], ⟨248, true, (408139/1000000)⟩⟩, ⟨.polynomial 39, [77, 38, 15], ⟨148, true, (59289/125000)⟩⟩, ⟨.polynomial 40, [39, 17, 74], ⟨489, true, (51549/125000)⟩⟩, ⟨.polynomial 63, [9, 35, 75], ⟨589, true, (43143/100000)⟩⟩, ⟨.polynomial 60, [4], ⟨123, true, (433101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 16, 54, 55, 97, 23, 79], ⟨169, true, (13889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 88, 42, 56, 29, 54, 20], ⟨678, true, (16703/100000)⟩⟩]
def state57 : List Endpoint := [⟨678, true, (16703/100000)⟩, ⟨169, true, (13889/125000)⟩, ⟨123, true, (433101/1000000)⟩, ⟨589, true, (43143/100000)⟩, ⟨489, true, (51549/125000)⟩, ⟨148, true, (59289/125000)⟩, ⟨248, true, (408139/1000000)⟩, ⟨234, true, (433101/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [74, 42, 98, 16, 108, 7, 97], ⟨236, true, (27001/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 24, 38, 101, 17, 59, 29], ⟨467, true, (18481/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [74, 41, 14, 102, 12, 87, 6], ⟨478, true, (13647/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [72, 22, 98, 2, 109, 38, 14], ⟨16, true, (54037/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [72, 93, 24, 3, 10, 96, 9], ⟨468, true, (107703/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 0, 20, 100, 45, 19, 35], ⟨67, true, (168861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [72, 89, 42, 99, 114, 113, 112], ⟨27, true, (117801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [70, 28, 4, 90, 91, 88, 10], ⟨579, true, (67399/500000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (67399/500000)⟩, ⟨27, true, (117801/1000000)⟩, ⟨67, true, (168861/1000000)⟩, ⟨468, true, (107703/500000)⟩, ⟨16, true, (54037/250000)⟩, ⟨478, true, (13647/62500)⟩, ⟨467, true, (18481/100000)⟩, ⟨236, true, (27001/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨579, true, (67399/500000)⟩, ⟨27, true, (117801/1000000)⟩, ⟨67, true, (168861/1000000)⟩, ⟨468, true, (107703/500000)⟩, ⟨16, true, (54037/250000)⟩, ⟨478, true, (13647/62500)⟩, ⟨467, true, (18481/100000)⟩, ⟨236, true, (27001/200000)⟩, ⟨678, true, (16703/100000)⟩, ⟨169, true, (13889/125000)⟩, ⟨123, true, (433101/1000000)⟩, ⟨18, true, (19309/40000)⟩, ⟨15, true, (204103/500000)⟩, ⟨79, true, (196513/1000000)⟩, ⟨578, true, (40729/200000)⟩, ⟨268, true, (19967/200000)⟩, ⟨46, true, (44531/250000)⟩, ⟨168, true, (173643/1000000)⟩, ⟨178, true, (2548/15625)⟩, ⟨479, true, (3161/31250)⟩, ⟨157, true, (12811/125000)⟩, ⟨139, true, (30553/200000)⟩, ⟨146, true, (444099/1000000)⟩, ⟨58, true, (121017/200000)⟩, ⟨378, true, (14357/125000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨489, false, (8507342571/12600200000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (25279528057/126002000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 20, 21, 23, 24, 25, 29, 30, 31, 33, 36, 58, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [29, 45, 19, 5, 22, 17, 9], ⟨167, true, (83173/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [28, 46, 1, 15, 13, 12, 65], ⟨17, true, (212787/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [29, 47, 2, 16, 58, 28, 23], ⟨137, true, (2819/12500)⟩⟩, ⟨.polynomial 0, [28, 7, 58], ⟨13, true, (417747/1000000)⟩⟩, ⟨.polynomial 43, [20, 67, 7], ⟨48, true, (48653/100000)⟩⟩, ⟨.polynomial 1, [70, 3, 25], ⟨15, true, (16331/40000)⟩⟩, ⟨.polynomial 45, [71, 19, 6], ⟨59, true, (424311/1000000)⟩⟩, ⟨.polynomial 2, [11, 70, 24], ⟨18, true, (482791/1000000)⟩⟩]
def state59 : List Endpoint := [⟨18, true, (482791/1000000)⟩, ⟨59, true, (424311/1000000)⟩, ⟨15, true, (16331/40000)⟩, ⟨48, true, (48653/100000)⟩, ⟨13, true, (417747/1000000)⟩, ⟨137, true, (2819/12500)⟩, ⟨17, true, (212787/1000000)⟩, ⟨167, true, (83173/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [10, 71, 16], ⟨78, true, (428891/1000000)⟩⟩, ⟨.polynomial 47, [69, 24, 12], ⟨248, true, (408241/1000000)⟩⟩, ⟨.polynomial 48, [59, 16, 9], ⟨146, true, (111039/250000)⟩⟩, ⟨.polynomial 4, [60, 16, 29], ⟨148, true, (59303/125000)⟩⟩, ⟨.polynomial 9, [8, 59, 76, 68, 52], ⟨139, true, (76387/500000)⟩⟩, ⟨.polynomial 50, [5, 59, 77, 31, 51], ⟨189, true, (144017/1000000)⟩⟩, ⟨.polynomial 51, [70, 63, 11, 67, 47], ⟨157, true, (10249/100000)⟩⟩, ⟨.polynomial 52, [64, 8, 61, 81, 63, 80, 55], ⟨479, true, (20233/200000)⟩⟩]
def state60 : List Endpoint := [⟨479, true, (20233/200000)⟩, ⟨157, true, (10249/100000)⟩, ⟨189, true, (144017/1000000)⟩, ⟨139, true, (76387/500000)⟩, ⟨148, true, (59303/125000)⟩, ⟨146, true, (111039/250000)⟩, ⟨248, true, (408241/1000000)⟩, ⟨78, true, (428891/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 15, [61, 10, 2, 81, 62, 39, 55], ⟨178, true, (163087/1000000)⟩⟩, ⟨.polynomial 16, [78, 80, 6, 86, 77, 9, 58], ⟨126, true, (51167/250000)⟩⟩, ⟨.polynomial 53, [77, 81, 7, 85, 73, 13, 55], ⟨346, true, (20513/100000)⟩⟩, ⟨.polynomial 19, [74, 9, 73, 80, 45, 79, 55], ⟨168, true, (173661/1000000)⟩⟩, ⟨.polynomial 20, [92, 75, 80, 16, 90, 79, 55], ⟨46, true, (89067/500000)⟩⟩, ⟨.polynomial 54, [91, 47, 84, 31, 90, 76, 65], ⟨268, true, (49923/500000)⟩⟩, ⟨.polynomial 21, [88, 19, 74, 18, 87, 81, 54], ⟨47, true, (82829/500000)⟩⟩, ⟨.polynomial 25, [88, 11, 14, 76, 46, 72, 65], ⟨578, true, (8147/40000)⟩⟩]
def state61 : List Endpoint := [⟨578, true, (8147/40000)⟩, ⟨47, true, (82829/500000)⟩, ⟨268, true, (49923/500000)⟩, ⟨46, true, (89067/500000)⟩, ⟨168, true, (173661/1000000)⟩, ⟨346, true, (20513/100000)⟩, ⟨126, true, (51167/250000)⟩, ⟨178, true, (163087/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨578, true, (8147/40000)⟩, ⟨47, true, (82829/500000)⟩, ⟨268, true, (49923/500000)⟩, ⟨46, true, (89067/500000)⟩, ⟨168, true, (173661/1000000)⟩, ⟨346, true, (20513/100000)⟩, ⟨126, true, (51167/250000)⟩, ⟨178, true, (163087/1000000)⟩, ⟨479, true, (20233/200000)⟩, ⟨157, true, (10249/100000)⟩, ⟨139, true, (76387/500000)⟩, ⟨78, true, (428891/1000000)⟩, ⟨18, true, (482791/1000000)⟩, ⟨15, true, (16331/40000)⟩, ⟨13, true, (417747/1000000)⟩, ⟨17, true, (212787/1000000)⟩, ⟨579, true, (67399/500000)⟩, ⟨27, true, (117801/1000000)⟩, ⟨468, true, (107703/500000)⟩, ⟨16, true, (54037/250000)⟩, ⟨478, true, (13647/62500)⟩, ⟨236, true, (27001/200000)⟩, ⟨58, true, (121017/200000)⟩, ⟨378, true, (14357/125000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 18, 20, 22, 24, 25, 27, 28, 29, 31, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 92, 94, 95, 97] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [13, 40, 12, 16, 22, 41, 27], ⟨79, true, (196547/1000000)⟩⟩, ⟨.polynomial 57, [2, 16, 44], ⟨14, true, (94289/200000)⟩⟩, ⟨.polynomial 32, [5, 57, 20], ⟨48, true, (24327/50000)⟩⟩, ⟨.polynomial 33, [60, 18, 12], ⟨15, true, (408277/1000000)⟩⟩, ⟨.polynomial 35, [23, 59, 8], ⟨18, true, (482809/1000000)⟩⟩, ⟨.polynomial 58, [26, 58, 10], ⟨234, true, (86627/200000)⟩⟩, ⟨.polynomial 36, [59, 8, 24], ⟨248, true, (102063/250000)⟩⟩, ⟨.polynomial 39, [50, 27, 14], ⟨148, true, (474439/1000000)⟩⟩]
def state62 : List Endpoint := [⟨148, true, (474439/1000000)⟩, ⟨248, true, (102063/250000)⟩, ⟨234, true, (86627/200000)⟩, ⟨18, true, (482809/1000000)⟩, ⟨15, true, (408277/1000000)⟩, ⟨48, true, (24327/50000)⟩, ⟨14, true, (94289/200000)⟩, ⟨79, true, (196547/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 40, [28, 16, 48], ⟨489, true, (412517/1000000)⟩⟩, ⟨.polynomial 63, [9, 25, 49], ⟨589, true, (431473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [49, 59, 29, 34, 21, 33, 17], ⟨678, true, (167043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [47, 29, 66, 14, 72, 5, 65], ⟨236, true, (135009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [47, 28, 11, 69, 9, 57, 3], ⟨478, true, (218401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 18, 66, 1, 73, 27, 11], ⟨16, true, (13511/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 63, 20, 2, 7, 66, 6], ⟨468, true, (4309/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [46, 0, 17, 68, 32, 16, 26], ⟨67, true, (168877/1000000)⟩⟩]
def state63 : List Endpoint := [⟨67, true, (168877/1000000)⟩, ⟨468, true, (4309/20000)⟩, ⟨16, true, (13511/62500)⟩, ⟨478, true, (218401/1000000)⟩, ⟨236, true, (135009/1000000)⟩, ⟨678, true, (167043/1000000)⟩, ⟨589, true, (431473/1000000)⟩, ⟨489, true, (412517/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨67, true, (168877/1000000)⟩, ⟨16, true, (13511/62500)⟩, ⟨478, true, (218401/1000000)⟩, ⟨678, true, (167043/1000000)⟩, ⟨589, true, (431473/1000000)⟩, ⟨18, true, (482809/1000000)⟩, ⟨15, true, (408277/1000000)⟩, ⟨578, true, (8147/40000)⟩, ⟨168, true, (173661/1000000)⟩, ⟨178, true, (163087/1000000)⟩, ⟨157, true, (10249/100000)⟩, ⟨139, true, (76387/500000)⟩, ⟨58, true, (121017/200000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨589, false, (5380890389/7875125000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (294505337203/1000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (33004729388701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨349, true, (63697892280909/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 2, 3, 5, 6, 11, 12, 16, 20, 23, 25, 26, 38, 40, 41, 42, 44, 45, 46, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [16, 9, 2, 26, 27, 25, 4], ⟨579, true, (33701/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [16, 24, 0, 8, 7, 6, 39], ⟨17, true, (212817/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [17, 25, 1, 9, 35, 16, 13], ⟨137, true, (225527/1000000)⟩⟩, ⟨.polynomial 1, [42, 1, 13], ⟨15, true, (408307/1000000)⟩⟩, ⟨.polynomial 2, [5, 41, 12], ⟨18, true, (482837/1000000)⟩⟩, ⟨.polynomial 46, [5, 42, 8], ⟨78, true, (10723/25000)⟩⟩, ⟨.polynomial 4, [32, 8, 15], ⟨148, true, (59311/125000)⟩⟩, ⟨.polynomial 50, [2, 31, 45, 16, 26], ⟨189, true, (144031/1000000)⟩⟩]
def state64 : List Endpoint := [⟨189, true, (144031/1000000)⟩, ⟨148, true, (59311/125000)⟩, ⟨78, true, (10723/25000)⟩, ⟨18, true, (482837/1000000)⟩, ⟨15, true, (408307/1000000)⟩, ⟨137, true, (225527/1000000)⟩, ⟨17, true, (212817/1000000)⟩, ⟨579, true, (33701/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [41, 34, 5, 38, 26], ⟨157, true, (102491/1000000)⟩⟩, ⟨.polynomial 15, [32, 5, 1, 48, 33, 21, 29], ⟨178, true, (81547/500000)⟩⟩, ⟨.polynomial 25, [49, 3, 4, 40, 22, 36, 31], ⟨578, true, (203687/1000000)⟩⟩, ⟨.polynomial 39, [37, 13, 1], ⟨148, true, (94899/200000)⟩⟩, ⟨.polynomial 65, [3, 1, 2], ⟨158, true, (58659/125000)⟩⟩]
def state65 : List Endpoint := [⟨158, true, (58659/125000)⟩, ⟨148, true, (94899/200000)⟩, ⟨578, true, (203687/1000000)⟩, ⟨178, true, (81547/500000)⟩, ⟨157, true, (102491/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-64603043781347/125500000000000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-108599/1000000),[])]
def factor8 : Polynomial := [((-29745270611299/62750000000000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-63697892280909/125500000000000),[])]
def factor14 : Polynomial := [(1,[4, 11]), (-1,[2, 11]), (-1,[10]), (1,[2]), ((294505337203/1000000000000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor18 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-94899/200000),[])]
def factor21 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-58659/125000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-81547/500000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(0,[]), (1,[(4,5,9)]), (-1,[(5,9,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[3, 4]), (-1,[13]), (1,[]), (1,[3, 12]), (-1,[5, 12]), (1,[4, 5])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[2, 3]), (-1,[4, 5]), (1,[3, 4])]
def factor29 : Polynomial := [((502000000/64531353),[0]), ((-62000000/64531353),[])]
def factor30 : Polynomial := [((251000000/35923879),[2]), ((-184076121/35923879),[])]
def factor31 : Polynomial := [((125500000/27544743),[3]), ((-82455257/27544743),[])]
def factor32 : Polynomial := [((125500000/27544743),[5]), ((-82455257/27544743),[])]
def factor33 : Polynomial := [((-200000/24591),[10]), ((200000/24591),[])]
def factor34 : Polynomial := [((-502000000/64531353),[0]), ((126531353/64531353),[])]
def factor35 : Polynomial := [((-125500000/27544743),[3]), ((110000000/27544743),[])]
def factor36 : Polynomial := [((-100000/10777),[6]), ((110777/21554),[])]
def factor37 : Polynomial := [((500000/109379),[9]), ((-564737/218758),[])]
def factor38 : Polynomial := [((251000000/33385513),[12]), ((-31000000/33385513),[])]
def factor39 : Polynomial := [((-125000/23569),[13]), ((125000/23569),[])]
def factor40 : Polynomial := [((-125500000/27544743),[4]), ((110000000/27544743),[])]
def factor41 : Polynomial := [((-251000000/35923879),[2]), ((220000000/35923879),[])]
def factor42 : Polynomial := [((100000/10777),[6]), ((-89223/21554),[])]
def factor43 : Polynomial := [((-100000/10777),[7]), ((64855/21554),[])]
def factor44 : Polynomial := [((-251000000/33385513),[12]), ((64385513/33385513),[])]
def factor45 : Polynomial := [((200000/24591),[10]), ((-175409/24591),[])]
def factor46 : Polynomial := [((-251000000/60634829),[11]), ((91634829/60634829),[])]
def factor47 : Polynomial := [((-125500000/27544743),[5]), ((110000000/27544743),[])]
def factor48 : Polynomial := [((125000/23569),[13]), ((-101431/23569),[])]
def factor49 : Polynomial := [((-251000000/35923879),[1]), ((66923879/35923879),[])]
def factor50 : Polynomial := [((125500000/27544743),[4]), ((-82455257/27544743),[])]
def factor51 : Polynomial := [((100000/10777),[7]), ((-43301/21554),[])]
def factor52 : Polynomial := [((251000000/60634829),[11]), ((-31000000/60634829),[])]
def factor53 : Polynomial := [((251000000/35923879),[1]), ((-31000000/35923879),[])]
def factor54 : Polynomial := [((500000/109379),[8]), ((-335127/218758),[])]
def factor55 : Polynomial := [((-500000/109379),[8]), ((553885/218758),[])]
def factor56 : Polynomial := [((-500000/109379),[9]), ((783495/218758),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56], [(1336,[0]), (105,[0, 29]), (9,[0, 30]), (141,[0, 31]), (583,[0, 32]), (58,[0, 33]), (975,[1]), (401,[1, 34]), (221,[1, 35]), (31,[1, 36]), (462,[1, 37]), (343,[1, 38]), (273,[2, 39]), (199,[3, 40]), (773,[4]), (27,[4, 34]), (913,[4, 41]), (970,[4, 31]), (4,[4, 32]), (713,[4, 42]), (713,[4, 43]), (4,[4, 44]), (5902,[5]), (92,[5, 29]), (913,[5, 30]), (3478,[5, 31]), (120,[5, 32]), (1543,[5, 43]), (437,[5, 45]), (771,[5, 46]), (93,[5, 44]), (143,[6, 33]), (545,[7, 33]), (44,[8, 33]), (562,[8, 39]), (1706,[9]), (260,[9, 29]), (518,[9, 31]), (1291,[9, 47]), (511,[9, 46]), (510,[9, 38]), (811,[9, 48]), (2987,[10]), (92,[10, 34]), (509,[10, 49]), (812,[10, 30]), (392,[10, 31]), (88,[10, 50]), (468,[10, 32]), (1543,[10, 51]), (58,[10, 33]), (31,[10, 46]), (23,[10, 38]), (1924,[11]), (2267,[11, 34]), (100,[11, 41]), (146,[11, 35]), (1331,[11, 32]), (642,[11, 51]), (771,[11, 52]), (10,[11, 38]), (230,[12, 29]), (101,[12, 30]), (151,[12, 50]), (825,[12, 43]), (17,[12, 38]), (1,[13, 33]), (9,[14, 39]), (407,[15, 29]), (814,[15, 53]), (1371,[15, 31]), (79,[15, 50]), (12,[15, 47]), (21,[15, 36]), (684,[15, 51]), (4109,[15, 46]), (7016,[16]), (335,[16, 34]), (111,[16, 41]), (308,[16, 31]), (151,[16, 40]), (3265,[16, 32]), (149,[16, 42]), (1543,[16, 43]), (58,[16, 45]), (31,[16, 52]), (23,[16, 44]), (3721,[17]), (303,[17, 34]), (164,[17, 31]), (1458,[17, 32]), (130,[17, 45]), (454,[17, 46]), (306,[17, 44]), (411,[18, 37]), (1456,[19, 50]), (1337,[19, 44]), (164,[20, 39]), (242,[21, 39]), (711,[22, 39]), (10000,[23]), (1458,[23, 31]), (392,[23, 50]), (362,[23, 45]), (1647,[23, 46]), (216,[23, 38]), (715,[24]), (303,[24, 34]), (413,[24, 35]), (55,[24, 40]), (1496,[24, 32]), (350,[24, 52]), (437,[24, 38]), (109,[25, 34]), (1842,[25, 54]), (101,[25, 44]), (262,[26, 34]), (448,[26, 41]), (146,[26, 35]), (4,[26, 32]), (173,[26, 42]), (705,[26, 52]), (17,[26, 44]), (638,[27, 35]), (2,[27, 36]), (17,[27, 38]), (13,[27, 48]), (170,[28, 30]), (37,[28, 36]), (211,[28, 46]), (7,[29, 34, 40]), (7,[29, 29, 55]), (1,[29, 29, 33]), (5,[29, 53, 47]), (8,[29, 53, 43]), (14,[29, 53, 46]), (2,[34, 53, 38]), (9,[34, 41, 35]), (5,[34, 41, 47]), (24,[29, 41, 42]), (1,[29, 41, 43]), (7,[34, 35, 40]), (3,[34, 35, 38]), (31,[34, 40, 47]), (1,[29, 40, 42]), (2,[29, 40, 56]), (7,[34, 40, 52]), (11,[34, 40, 38]), (7,[34, 50, 39]), (1,[29, 47, 36]), (36,[29, 47, 55]), (1,[29, 47, 33]), (6,[34, 32, 33]), (3,[29, 47, 38]), (1,[29, 36, 33]), (2,[34, 42, 33]), (30,[34, 51, 33]), (2,[29, 55, 52]), (14,[29, 55, 38]), (10,[29, 54, 39]), (8,[34, 37, 33]), (9,[29, 56, 38]), (1,[29, 45, 33]), (7,[34, 33, 39]), (11,[53, 41, 35]), (11,[53, 30, 47]), (7,[53, 35, 47]), (5,[53, 35, 42]), (31,[53, 35, 51]), (2,[53, 47, 36]), (9,[53, 47, 46]), (13,[53, 36, 52]), (5,[41, 41, 35]), (9,[41, 41, 32]), (2,[41, 41, 43]), (3,[41, 35, 40]), (7,[41, 35, 42]), (6,[41, 40, 32]), (1,[41, 40, 43]), (4,[41, 47, 36]), (29,[41, 47, 51]), (19,[41, 32, 52]), (2,[41, 36, 51]), (13,[41, 36, 52]), (13,[41, 51, 51]), (19,[41, 43, 52]), (1,[41, 52, 52]), (3,[35, 35, 40]), (3,[35, 35, 42]), (8,[35, 35, 55]), (40,[35, 40, 32]), (19,[35, 40, 54]), (9,[35, 40, 37]), (4,[35, 40, 45]), (3,[35, 40, 44]), (27,[35, 40, 48]), (1,[35, 47, 42]), (43,[31, 47, 38]), (15,[35, 42, 51]), (5,[31, 43, 33]), (8,[35, 51, 33]), (6,[31, 54, 33]), (25,[35, 55, 38]), (43,[31, 54, 39]), (30,[35, 56, 38]), (5,[31, 33, 48]), (5,[35, 52, 44]), (8,[40, 47, 56]), (10,[40, 32, 52]), (1,[40, 47, 39]), (1,[40, 51, 33]), (3,[40, 54, 52]), (14,[50, 54, 39]), (5,[50, 37, 33]), (39,[40, 56, 39]), (1,[40, 33, 39]), (16,[40, 52, 38]), (12,[40, 52, 48]), (16,[47, 36, 51]), (49,[32, 51, 33]), (17,[47, 54, 33]), (28,[47, 55, 39]), (40,[32, 37, 33]), (44,[47, 56, 38]), (11,[47, 33, 44]), (5,[47, 45, 39]), (9,[47, 38, 38]), (8,[47, 38, 39]), (2,[42, 51, 33]), (15,[55, 33, 39]), (16,[54, 46, 39]), (9,[54, 38, 39]), (18,[55, 44, 39]), (6,[37, 33, 52]), (4,[56, 33, 46]), (1,[56, 33, 44]), (19,[37, 33, 39]), (38,[56, 52, 38]), (8,[33, 52, 39]), (4,[33, 38, 39]), (6,[33, 44, 48]), (11,[52, 52, 44]), (14,[46, 38, 38])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage0.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage0.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (64603043781347/125500000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((64603043781347/125500000000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (108599/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((108599/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (33004729388701/62750000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((33004729388701/62750000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (63697892280909/125500000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((63697892280909/125500000000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, false, (294505337203/1000000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,8)) ≤ (((294505337203/1000000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (94899/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((94899/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (58659/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((58659/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (81547/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((81547/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation25.terms (by
      have hcap := p.radial_depth.2
      have hside := (p.square 3).2.2.2
      norm_num [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation28.terms (by
      have h := p.upper_area.1
      norm_num [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (733371/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (328507/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (328507/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (126531353/502000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (564737/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (89223/200000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (12971/40000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (64385513/251000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (175409/200000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (365079/1000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (101431/125000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (266629/1000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (328507/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (43301/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (335127/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (156699/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact weighted_false p hbox hs hstate65


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(64385513/251000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨0,(126531353/502000000),true⟩)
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
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmmpmmll
