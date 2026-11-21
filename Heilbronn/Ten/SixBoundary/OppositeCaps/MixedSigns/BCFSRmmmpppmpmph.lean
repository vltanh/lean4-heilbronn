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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpppmpmp

/-! The scalar contradiction of the BC/FS route Rmmmpppmpmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpmph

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

def splitBox : Box := [((130637/1000000),(464067/1000000)), ((125939/1000000),(236383/500000)), ((600437/1000000),(104517/125000)), ((436937/1000000),(192931/250000)), ((227047/500000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((961057/2000000),(689373/1000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((204183/1000000),(53897/100000)), ((125939/1000000),(248497/500000)), ((4039/5000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-113769810503/400000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-38409454857/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-6695571073/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((83845403737/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-12045452483/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-134358767167/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17339724053/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-13548159567/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-161588791731/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11016244057/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((92711292331/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2424665847/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨139, false, (32367291143/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨125, false, (19714126327/25000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨235, false, (710197/1000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨38, false, (65837011851/125000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨23, false, (329578991199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (37903022303/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (6277360099/40000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (76372576637/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3145508531/10000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (235301411761/2000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (251418291301/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((251418291301/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (67930383961/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((67930383961/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (32765159353/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((32765159353/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (32367291143/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((32367291143/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (47843748671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((47843748671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (104517/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((104517/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (95718061819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((95718061819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (128124851333/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((128124851333/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (413754886477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((413754886477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (161411465527/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((161411465527/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (19714126327/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((19714126327/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (10710282237/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10710282237/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (154305212387/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((154305212387/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (710197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((710197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (430050345153/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((430050345153/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (8307878843/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((8307878843/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (395915753273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((395915753273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (65837011851/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((65837011851/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (77180265099/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((77180265099/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (104517/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((104517/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (90163761669/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((90163761669/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (249739295849/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((249739295849/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (64139402579/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((64139402579/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (304758384631/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((304758384631/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (329578991199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((329578991199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (37903022303/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-37903022303/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (118313160047/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-118313160047/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (6277360099/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-6277360099/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (57069616039/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-57069616039/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (20483/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-20483/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (134358767167/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-134358767167/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (250032154261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-250032154261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (76372576637/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-76372576637/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3145508531/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3145508531/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (235301411761/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-235301411761/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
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
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(1,[46, 258]), (-1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C108

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    signed_clause hs C108.terms (by
      have h := p.upper_area.1
      norm_num [C108.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 81, 66], ⟨25, true, (6073/20000)⟩⟩, ⟨.polynomial 1, [72, 68, 49], ⟨245, true, (84403/250000)⟩⟩, ⟨.polynomial 2, [68, 66, 40], ⟨125, true, (454717/1000000)⟩⟩, ⟨.polynomial 3, [90, 81, 89, 82, 23], ⟨15, true, (57139/500000)⟩⟩, ⟨.polynomial 4, [96, 64, 93, 67, 13], ⟨29, true, (2187/20000)⟩⟩, ⟨.polynomial 5, [79, 73, 78, 74, 13], ⟨234, true, (103527/1000000)⟩⟩, ⟨.polynomial 6, [78, 73, 77, 3, 20], ⟨126, true, (128687/1000000)⟩⟩, ⟨.polynomial 7, [78, 72, 75, 74, 21], ⟨269, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (131143/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨234, true, (103527/1000000)⟩, ⟨29, true, (2187/20000)⟩, ⟨15, true, (57139/500000)⟩, ⟨125, true, (454717/1000000)⟩, ⟨245, true, (84403/250000)⟩, ⟨25, true, (6073/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 64, 92, 67, 32], ⟨358, true, (7643/50000)⟩⟩, ⟨.polynomial 9, [97, 63, 94, 67, 31], ⟨346, true, (23229/200000)⟩⟩, ⟨.polynomial 10, [97, 64, 95, 65, 32], ⟨356, true, (175813/1000000)⟩⟩, ⟨.polynomial 11, [5, 51, 79, 67, 17], ⟨248, true, (96859/1000000)⟩⟩, ⟨.polynomial 12, [0, 57, 80, 58, 26], ⟨489, true, (53297/500000)⟩⟩, ⟨.polynomial 13, [71, 59, 69, 62, 20], ⟨148, true, (33369/250000)⟩⟩, ⟨.polynomial 14, [101, 80, 95, 90, 40], ⟨357, true, (141081/1000000)⟩⟩, ⟨.polynomial 15, [101, 58, 93, 73, 18], ⟨14, true, (46459/250000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (46459/250000)⟩, ⟨357, true, (141081/1000000)⟩, ⟨148, true, (33369/250000)⟩, ⟨489, true, (53297/500000)⟩, ⟨248, true, (96859/1000000)⟩, ⟨356, true, (175813/1000000)⟩, ⟨346, true, (23229/200000)⟩, ⟨358, true, (7643/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [100, 62, 96, 72, 20], ⟨48, true, (6423/50000)⟩⟩, ⟨.polynomial 17, [91, 4, 77, 73, 19], ⟨248, true, (113619/1000000)⟩⟩, ⟨.polynomial 18, [13, 61, 96, 86, 36], ⟨129, true, (11441/100000)⟩⟩, ⟨.polynomial 19, [92, 48, 79, 70, 21], ⟨279, true, (138087/1000000)⟩⟩, ⟨.polynomial 20, [78, 102, 74, 103, 10, 16, 43], ⟨146, true, (12453/62500)⟩⟩, ⟨.polynomial 21, [79, 102, 65, 108, 78, 17, 40], ⟨137, true, (90533/500000)⟩⟩, ⟨.polynomial 22, [108, 89, 76, 21, 107, 19, 38], ⟨16, true, (67921/500000)⟩⟩, ⟨.polynomial 23, [65, 18, 100, 91, 6, 15, 31], ⟨46, true, (419/4000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (419/4000)⟩, ⟨16, true, (67921/500000)⟩, ⟨137, true, (90533/500000)⟩, ⟨146, true, (12453/62500)⟩, ⟨279, true, (138087/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113619/1000000)⟩, ⟨48, true, (6423/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 78, 91, 82, 95, 79, 39], ⟨456, true, (190969/1000000)⟩⟩, ⟨.polynomial 25, [96, 3, 87, 83, 95, 79, 40], ⟨467, true, (2158/15625)⟩⟩, ⟨.polynomial 26, [58, 101, 86, 80, 7, 78, 35], ⟨369, true, (3819/31250)⟩⟩, ⟨.polynomial 27, [26, 71, 93, 11, 108, 99, 28], ⟨27, true, (84671/500000)⟩⟩, ⟨.polynomial 28, [110, 72, 64, 12, 109, 7, 29], ⟨67, true, (22729/200000)⟩⟩, ⟨.polynomial 29, [58, 87, 79, 73, 80, 15, 29], ⟨378, true, (20091/125000)⟩⟩, ⟨.polynomial 30, [59, 9, 60, 74, 61, 16, 30], ⟨678, true, (56569/500000)⟩⟩, ⟨.polynomial 31, [118, 75, 27, 88, 117, 78, 36], ⟨47, true, (129671/1000000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (129671/1000000)⟩, ⟨678, true, (56569/500000)⟩, ⟨378, true, (20091/125000)⟩, ⟨67, true, (22729/200000)⟩, ⟨27, true, (84671/500000)⟩, ⟨369, true, (3819/31250)⟩, ⟨467, true, (2158/15625)⟩, ⟨456, true, (190969/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [23, 9, 112, 86, 116, 71, 55], ⟨168, true, (160403/1000000)⟩⟩, ⟨.polynomial 33, [15, 66, 20, 97, 93, 77, 45], ⟨178, true, (118701/1000000)⟩⟩, ⟨.polynomial 34, [125, 10, 105], ⟨24, true, (1163/4000)⟩⟩, ⟨.polynomial 35, [7, 116, 101], ⟨25, true, (177671/500000)⟩⟩, ⟨.polynomial 36, [59, 121, 25], ⟨56, false, (567323/1000000)⟩⟩, ⟨.polynomial 37, [60, 118, 22], ⟨37, false, (120411/200000)⟩⟩, ⟨.polynomial 38, [123, 15, 92], ⟨13, true, (160921/500000)⟩⟩, ⟨.polynomial 39, [7, 120, 86], ⟨45, true, (315671/1000000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (315671/1000000)⟩, ⟨13, true, (160921/500000)⟩, ⟨37, false, (120411/200000)⟩, ⟨56, false, (567323/1000000)⟩, ⟨25, true, (177671/500000)⟩, ⟨24, true, (1163/4000)⟩, ⟨178, true, (118701/1000000)⟩, ⟨168, true, (160403/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (315671/1000000)⟩, ⟨13, true, (160921/500000)⟩, ⟨37, false, (120411/200000)⟩, ⟨56, false, (567323/1000000)⟩, ⟨25, true, (177671/500000)⟩, ⟨24, true, (1163/4000)⟩, ⟨178, true, (118701/1000000)⟩, ⟨168, true, (160403/1000000)⟩, ⟨678, true, (56569/500000)⟩, ⟨378, true, (20091/125000)⟩, ⟨67, true, (22729/200000)⟩, ⟨27, true, (84671/500000)⟩, ⟨369, true, (3819/31250)⟩, ⟨467, true, (2158/15625)⟩, ⟨456, true, (190969/1000000)⟩, ⟨46, true, (419/4000)⟩, ⟨16, true, (67921/500000)⟩, ⟨279, true, (138087/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113619/1000000)⟩, ⟨48, true, (6423/50000)⟩, ⟨357, true, (141081/1000000)⟩, ⟨148, true, (33369/250000)⟩, ⟨356, true, (175813/1000000)⟩, ⟨346, true, (23229/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨125, true, (454717/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨139, false, (32367291143/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨125, false, (19714126327/25000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨235, false, (710197/1000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨38, false, (65837011851/125000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨23, false, (329578991199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 29, 30, 32, 33, 37, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 73, 74, 75, 76, 77, 78, 81, 83, 84, 85, 86, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 106, 107, 108, 111, 112, 114, 115, 117, 118, 121, 124, 125, 127, 129, 131, 132, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [89, 10, 60], ⟨56, true, (59929/200000)⟩⟩, ⟨.polynomial 41, [87, 82, 24], ⟨235, true, (361813/1000000)⟩⟩, ⟨.polynomial 42, [88, 27, 14], ⟨239, true, (346351/1000000)⟩⟩, ⟨.polynomial 43, [86, 84, 17], ⟨245, true, (376969/1000000)⟩⟩, ⟨.polynomial 44, [87, 82, 17], ⟨247, true, (20257/62500)⟩⟩, ⟨.polynomial 45, [85, 22, 63], ⟨259, true, (324087/1000000)⟩⟩, ⟨.polynomial 46, [84, 83, 14], ⟨278, true, (149569/500000)⟩⟩, ⟨.polynomial 47, [28, 76, 65], ⟨359, true, (327081/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (327081/1000000)⟩, ⟨278, true, (149569/500000)⟩, ⟨259, true, (324087/1000000)⟩, ⟨247, true, (20257/62500)⟩, ⟨245, true, (376969/1000000)⟩, ⟨239, true, (346351/1000000)⟩, ⟨235, true, (361813/1000000)⟩, ⟨56, true, (59929/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [17, 77, 64], ⟨389, true, (43341/125000)⟩⟩, ⟨.polynomial 49, [15, 66, 65], ⟨189, true, (304701/1000000)⟩⟩, ⟨.polynomial 50, [5, 64], ⟨47, true, (131001/1000000)⟩⟩, ⟨.polynomial 51, [12, 13], ⟨17, true, (132431/1000000)⟩⟩, ⟨.polynomial 52, [71, 15], ⟨59, true, (4971/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 96, 28, 107, 103, 98, 86], ⟨368, true, (121379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [67, 94, 103, 25, 110, 64], ⟨37, false, (290089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [68, 95, 104, 26, 70, 58], ⟨237, false, (552033/1000000)⟩⟩]
def state6 : List Endpoint := [⟨237, false, (552033/1000000)⟩, ⟨37, false, (290089/500000)⟩, ⟨368, true, (121379/1000000)⟩, ⟨59, true, (4971/40000)⟩, ⟨17, true, (132431/1000000)⟩, ⟨47, true, (131001/1000000)⟩, ⟨189, true, (304701/1000000)⟩, ⟨389, true, (43341/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 96, 105, 27, 108, 14], ⟨357, true, (153089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [70, 97, 106, 28, 17, 13], ⟨457, true, (10043/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 98, 107, 29, 38, 37, 85], ⟨478, true, (101131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 96, 106, 113, 8, 14, 0], ⟨467, true, (14821/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 97, 107, 114, 8, 99, 26], ⟨167, true, (149189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [71, 44, 20, 112, 68, 13], ⟨369, false, (95903/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [71, 93, 38, 113, 42, 95, 44], ⟨468, true, (104437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 5, 112, 12, 111, 87, 84], ⟨179, true, (118069/1000000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (118069/1000000)⟩, ⟨468, true, (104437/1000000)⟩, ⟨369, false, (95903/250000)⟩, ⟨167, true, (149189/1000000)⟩, ⟨467, true, (14821/100000)⟩, ⟨478, true, (101131/1000000)⟩, ⟨457, true, (10043/100000)⟩, ⟨357, true, (153089/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 95, 50, 110, 20, 99, 92], ⟨456, true, (213321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 96, 51, 111, 42, 94, 1], ⟨679, true, (10357/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 97, 52, 112, 102, 17, 16], ⟨689, true, (372121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [11, 97, 105, 113, 122, 28, 15], ⟨16, true, (27639/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 3, 109, 111, 110, 22], ⟨269, true, (6861/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [70, 4, 110, 112, 67, 58], ⟨156, false, (649243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 93, 47, 25, 115, 103, 21], ⟨378, true, (37417/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 4, 2, 108, 27, 98, 97], ⟨456, true, (26737/125000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (26737/125000)⟩, ⟨378, true, (37417/200000)⟩, ⟨156, false, (649243/1000000)⟩, ⟨269, true, (6861/50000)⟩, ⟨16, true, (27639/200000)⟩, ⟨689, true, (372121/1000000)⟩, ⟨679, true, (10357/100000)⟩, ⟨456, true, (213321/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (26737/125000)⟩, ⟨378, true, (37417/200000)⟩, ⟨156, false, (649243/1000000)⟩, ⟨269, true, (6861/50000)⟩, ⟨16, true, (27639/200000)⟩, ⟨689, true, (372121/1000000)⟩, ⟨679, true, (10357/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (104437/1000000)⟩, ⟨369, false, (95903/250000)⟩, ⟨167, true, (149189/1000000)⟩, ⟨467, true, (14821/100000)⟩, ⟨478, true, (101131/1000000)⟩, ⟨357, true, (153089/1000000)⟩, ⟨37, false, (290089/500000)⟩, ⟨368, true, (121379/1000000)⟩, ⟨59, true, (4971/40000)⟩, ⟨278, true, (149569/500000)⟩, ⟨245, true, (376969/1000000)⟩, ⟨239, true, (346351/1000000)⟩, ⟨235, true, (361813/1000000)⟩, ⟨56, true, (59929/200000)⟩, ⟨25, true, (177671/500000)⟩, ⟨24, true, (1163/4000)⟩, ⟨178, true, (118701/1000000)⟩, ⟨168, true, (160403/1000000)⟩, ⟨369, true, (3819/31250)⟩, ⟨46, true, (419/4000)⟩, ⟨279, true, (138087/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113619/1000000)⟩, ⟨356, true, (175813/1000000)⟩, ⟨346, true, (23229/200000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨125, true, (454717/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨139, false, (32367291143/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨235, false, (710197/1000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨38, false, (65837011851/125000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 25, 28, 29, 30, 31, 36, 37, 38, 39, 44, 47, 49, 50, 51, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 92, 93, 94, 95, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [42, 61, 28, 17, 18, 69, 68], ⟨457, true, (61607/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [38, 62, 71, 2, 20, 77], ⟨279, true, (29529/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 67, 69, 1, 25, 24, 94], ⟨27, true, (21467/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 68, 70, 2, 30, 24, 7], ⟨67, true, (29137/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 69, 71, 3, 36, 35, 75], ⟨367, true, (27783/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 12, 71, 72, 13, 30, 10], ⟨678, true, (20537/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 16, 69, 71, 81, 80, 38], ⟨347, true, (2748/15625)⟩⟩, ⟨.polynomial 53, [83, 65], ⟨89, true, (425391/1000000)⟩⟩]
def state9 : List Endpoint := [⟨89, true, (425391/1000000)⟩, ⟨347, true, (2748/15625)⟩, ⟨678, true, (20537/125000)⟩, ⟨367, true, (27783/250000)⟩, ⟨67, true, (29137/200000)⟩, ⟨27, true, (21467/125000)⟩, ⟨279, true, (29529/200000)⟩, ⟨457, true, (61607/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [97, 60], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 55, [98, 63], ⟨58, true, (205377/500000)⟩⟩, ⟨.polynomial 56, [5, 73], ⟨35, true, (355491/500000)⟩⟩, ⟨.polynomial 57, [88, 17], ⟨249, true, (35171/50000)⟩⟩, ⟨.polynomial 58, [89, 18], ⟨289, true, (35171/50000)⟩⟩, ⟨.polynomial 0, [10, 100, 92], ⟨25, true, (44717/125000)⟩⟩, ⟨.polynomial 59, [102, 18, 85], ⟨13, true, (64839/200000)⟩⟩, ⟨.polynomial 60, [103, 100, 30], ⟨38, true, (307379/1000000)⟩⟩]
def state10 : List Endpoint := [⟨38, true, (307379/1000000)⟩, ⟨13, true, (64839/200000)⟩, ⟨25, true, (44717/125000)⟩, ⟨289, true, (35171/50000)⟩, ⟨249, true, (35171/50000)⟩, ⟨35, true, (355491/500000)⟩, ⟨58, true, (205377/500000)⟩, ⟨34, true, (322933/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [103, 12, 79], ⟨56, true, (66337/200000)⟩⟩, ⟨.polynomial 62, [101, 20, 43], ⟨239, true, (88107/250000)⟩⟩, ⟨.polynomial 1, [99, 98, 18], ⟨245, true, (49987/125000)⟩⟩, ⟨.polynomial 63, [100, 96, 30], ⟨247, true, (33421/100000)⟩⟩, ⟨.polynomial 64, [99, 18, 82], ⟨259, true, (66729/200000)⟩⟩, ⟨.polynomial 65, [34, 91, 83], ⟨359, true, (339089/1000000)⟩⟩, ⟨.polynomial 66, [23, 92, 83], ⟨389, true, (74617/200000)⟩⟩, ⟨.polynomial 67, [22, 90, 88], ⟨145, true, (154607/500000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (154607/500000)⟩, ⟨389, true, (74617/200000)⟩, ⟨359, true, (339089/1000000)⟩, ⟨259, true, (66729/200000)⟩, ⟨247, true, (33421/100000)⟩, ⟨245, true, (49987/125000)⟩, ⟨239, true, (88107/250000)⟩, ⟨56, true, (66337/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [91, 90, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 69, [90, 88, 35], ⟨156, true, (335189/1000000)⟩⟩, ⟨.polynomial 70, [50, 33, 87], ⟨189, true, (32977/100000)⟩⟩, ⟨.polynomial 3, [16, 113, 12, 43, 80], ⟨15, true, (26877/200000)⟩⟩, ⟨.polynomial 4, [120, 15, 118, 57, 71], ⟨29, true, (29407/250000)⟩⟩, ⟨.polynomial 7, [110, 8, 17, 109, 76], ⟨269, true, (69889/500000)⟩⟩, ⟨.polynomial 71, [111, 17, 60, 0, 75], ⟨268, true, (93013/1000000)⟩⟩, ⟨.polynomial 8, [20, 104, 15, 106, 88], ⟨358, true, (161497/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (161497/1000000)⟩, ⟨268, true, (93013/1000000)⟩, ⟨269, true, (69889/500000)⟩, ⟨29, true, (29407/250000)⟩, ⟨15, true, (26877/200000)⟩, ⟨189, true, (32977/100000)⟩, ⟨156, true, (335189/1000000)⟩, ⟨149, true, (304069/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (161497/1000000)⟩, ⟨268, true, (93013/1000000)⟩, ⟨269, true, (69889/500000)⟩, ⟨29, true, (29407/250000)⟩, ⟨15, true, (26877/200000)⟩, ⟨189, true, (32977/100000)⟩, ⟨156, true, (335189/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (154607/500000)⟩, ⟨389, true, (74617/200000)⟩, ⟨359, true, (339089/1000000)⟩, ⟨247, true, (33421/100000)⟩, ⟨245, true, (49987/125000)⟩, ⟨239, true, (88107/250000)⟩, ⟨56, true, (66337/200000)⟩, ⟨38, true, (307379/1000000)⟩, ⟨13, true, (64839/200000)⟩, ⟨25, true, (44717/125000)⟩, ⟨289, true, (35171/50000)⟩, ⟨249, true, (35171/50000)⟩, ⟨35, true, (355491/500000)⟩, ⟨58, true, (205377/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (425391/1000000)⟩, ⟨347, true, (2748/15625)⟩, ⟨678, true, (20537/125000)⟩, ⟨457, true, (61607/500000)⟩, ⟨378, true, (37417/200000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨369, false, (95903/250000)⟩, ⟨478, true, (101131/1000000)⟩, ⟨37, false, (290089/500000)⟩, ⟨368, true, (121379/1000000)⟩, ⟨235, true, (361813/1000000)⟩, ⟨248, true, (113619/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨125, true, (454717/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨139, false, (32367291143/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨235, false, (710197/1000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 33, 39, 41, 44, 46, 47, 52, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [22, 70, 86, 73, 56], ⟨346, true, (117407/1000000)⟩⟩, ⟨.polynomial 10, [21, 71, 87, 72, 57], ⟨356, true, (178371/1000000)⟩⟩, ⟨.polynomial 12, [36, 69, 21, 70, 51], ⟨489, true, (55061/500000)⟩⟩, ⟨.polynomial 13, [76, 71, 75, 11, 46], ⟨148, true, (138959/1000000)⟩⟩, ⟨.polynomial 14, [24, 81, 89, 37, 63], ⟨357, true, (155551/1000000)⟩⟩, ⟨.polynomial 72, [25, 69, 9, 15, 47], ⟨59, true, (66789/500000)⟩⟩, ⟨.polynomial 15, [22, 13, 90, 79, 46], ⟨14, true, (21787/100000)⟩⟩, ⟨.polynomial 16, [22, 75, 28, 79, 48], ⟨48, true, (17449/125000)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (17449/125000)⟩, ⟨14, true, (21787/100000)⟩, ⟨59, true, (66789/500000)⟩, ⟨357, true, (155551/1000000)⟩, ⟨148, true, (138959/1000000)⟩, ⟨489, true, (55061/500000)⟩, ⟨356, true, (178371/1000000)⟩, ⟨346, true, (117407/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [89, 5, 26, 80, 47], ⟨248, true, (115457/1000000)⟩⟩, ⟨.polynomial 18, [12, 16, 93, 28, 62], ⟨129, true, (60897/500000)⟩⟩, ⟨.polynomial 19, [23, 71, 28, 79, 49], ⟨279, true, (37461/250000)⟩⟩, ⟨.polynomial 73, [30, 72, 0, 8, 55], ⟨479, true, (46861/500000)⟩⟩, ⟨.polynomial 74, [86, 95, 80, 98, 84, 26, 53], ⟨46, true, (114403/1000000)⟩⟩, ⟨.polynomial 22, [29, 91, 83, 30, 99, 49, 64], ⟨16, true, (148843/1000000)⟩⟩, ⟨.polynomial 75, [19, 100, 37, 84, 98, 46, 43], ⟨18, true, (212501/1000000)⟩⟩, ⟨.polynomial 76, [22, 97, 5, 14, 34, 85, 63], ⟨369, true, (63021/500000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (63021/500000)⟩, ⟨18, true, (212501/1000000)⟩, ⟨16, true, (148843/1000000)⟩, ⟨46, true, (114403/1000000)⟩, ⟨479, true, (46861/500000)⟩, ⟨279, true, (37461/250000)⟩, ⟨129, true, (60897/500000)⟩, ⟨248, true, (115457/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [7, 0, 13, 98, 35, 48, 60], ⟨346, true, (3939/31250)⟩⟩, ⟨.polynomial 26, [22, 99, 35, 87, 7, 49, 62], ⟨369, true, (6699/50000)⟩⟩, ⟨.polynomial 27, [35, 84, 95, 11, 103, 98, 56], ⟨27, true, (2301/12500)⟩⟩, ⟨.polynomial 31, [39, 85, 23, 43, 35, 45, 61], ⟨47, true, (155119/1000000)⟩⟩, ⟨.polynomial 78, [101, 8, 29, 31, 33, 50, 64], ⟨347, true, (193403/1000000)⟩⟩, ⟨.polynomial 79, [12, 83, 18, 98, 39, 47, 68], ⟨578, true, (3079/25000)⟩⟩, ⟨.polynomial 32, [22, 8, 43, 92, 37, 28, 79], ⟨168, true, (24707/125000)⟩⟩, ⟨.polynomial 33, [14, 51, 20, 99, 41, 89, 70], ⟨178, true, (24859/200000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (24859/200000)⟩, ⟨168, true, (24707/125000)⟩, ⟨578, true, (3079/25000)⟩, ⟨347, true, (193403/1000000)⟩, ⟨47, true, (155119/1000000)⟩, ⟨27, true, (2301/12500)⟩, ⟨369, true, (6699/50000)⟩, ⟨346, true, (3939/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [44, 0, 28, 51, 40, 2, 66], ⟨78, true, (183511/1000000)⟩⟩, ⟨.polynomial 81, [45, 53, 29, 94, 41, 87, 67], ⟨79, true, (75701/500000)⟩⟩, ⟨.polynomial 82, [112, 13, 9], ⟨34, true, (333451/1000000)⟩⟩, ⟨.polynomial 36, [84, 113, 41], ⟨356, false, (411451/1000000)⟩⟩, ⟨.polynomial 38, [114, 14, 98], ⟨13, true, (334843/1000000)⟩⟩, ⟨.polynomial 83, [4, 3, 90], ⟨89, true, (427913/1000000)⟩⟩, ⟨.polynomial 41, [112, 108, 28], ⟨235, true, (364371/1000000)⟩⟩, ⟨.polynomial 42, [113, 33, 13], ⟨239, true, (183379/500000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (183379/500000)⟩, ⟨235, true, (364371/1000000)⟩, ⟨89, true, (427913/1000000)⟩, ⟨13, true, (334843/1000000)⟩, ⟨356, false, (411451/1000000)⟩, ⟨34, true, (333451/1000000)⟩, ⟨79, true, (75701/500000)⟩, ⟨78, true, (183511/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨239, true, (183379/500000)⟩, ⟨235, true, (364371/1000000)⟩, ⟨89, true, (427913/1000000)⟩, ⟨13, true, (334843/1000000)⟩, ⟨356, false, (411451/1000000)⟩, ⟨34, true, (333451/1000000)⟩, ⟨79, true, (75701/500000)⟩, ⟨178, true, (24859/200000)⟩, ⟨168, true, (24707/125000)⟩, ⟨578, true, (3079/25000)⟩, ⟨347, true, (193403/1000000)⟩, ⟨47, true, (155119/1000000)⟩, ⟨27, true, (2301/12500)⟩, ⟨369, true, (6699/50000)⟩, ⟨346, true, (3939/31250)⟩, ⟨18, true, (212501/1000000)⟩, ⟨16, true, (148843/1000000)⟩, ⟨46, true, (114403/1000000)⟩, ⟨479, true, (46861/500000)⟩, ⟨279, true, (37461/250000)⟩, ⟨129, true, (60897/500000)⟩, ⟨248, true, (115457/1000000)⟩, ⟨48, true, (17449/125000)⟩, ⟨59, true, (66789/500000)⟩, ⟨357, true, (155551/1000000)⟩, ⟨148, true, (138959/1000000)⟩, ⟨356, true, (178371/1000000)⟩, ⟨268, true, (93013/1000000)⟩, ⟨145, true, (154607/500000)⟩, ⟨389, true, (74617/200000)⟩, ⟨247, true, (33421/100000)⟩, ⟨245, true, (49987/125000)⟩, ⟨56, true, (66337/200000)⟩, ⟨38, true, (307379/1000000)⟩, ⟨289, true, (35171/50000)⟩, ⟨249, true, (35171/50000)⟩, ⟨35, true, (355491/500000)⟩, ⟨678, true, (20537/125000)⟩, ⟨457, true, (61607/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨37, false, (290089/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 33, 40, 41, 43, 44, 46, 47, 50, 51, 52, 57, 58, 60, 63, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [78, 19, 63], ⟨259, true, (83961/250000)⟩⟩, ⟨.polynomial 46, [77, 28, 38], ⟨278, true, (350309/1000000)⟩⟩, ⟨.polynomial 84, [12, 72, 20], ⟨349, true, (3041/8000)⟩⟩, ⟨.polynomial 47, [27, 73, 66], ⟨359, true, (341551/1000000)⟩⟩, ⟨.polynomial 85, [71, 22, 43], ⟨149, true, (304791/1000000)⟩⟩, ⟨.polynomial 49, [12, 44, 67], ⟨189, true, (83841/250000)⟩⟩, ⟨.polynomial 51, [9, 46], ⟨17, true, (72471/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 87, 24, 94, 40, 88, 80], ⟨368, true, (125709/1000000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (125709/1000000)⟩, ⟨17, true, (72471/500000)⟩, ⟨189, true, (83841/250000)⟩, ⟨149, true, (304791/1000000)⟩, ⟨359, true, (341551/1000000)⟩, ⟨349, true, (3041/8000)⟩, ⟨278, true, (350309/1000000)⟩, ⟨259, true, (83961/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 86, 93, 20, 44, 9], ⟨357, true, (77961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 87, 94, 21, 31, 30, 78], ⟨478, true, (103011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 37, 93, 97, 21, 40, 0], ⟨467, true, (77881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [70, 38, 94, 98, 4, 88, 18], ⟨167, true, (15503/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [70, 38, 44, 98, 68, 8], ⟨369, false, (351661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 84, 29, 99, 35, 86, 38], ⟨468, true, (5347/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 52, 99, 25, 98, 9, 79], ⟨179, true, (24309/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 86, 56, 97, 46, 90, 43], ⟨456, true, (13833/62500)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (13833/62500)⟩, ⟨179, true, (24309/200000)⟩, ⟨468, true, (5347/50000)⟩, ⟨369, false, (351661/1000000)⟩, ⟨167, true, (15503/100000)⟩, ⟨467, true, (77881/500000)⟩, ⟨478, true, (103011/1000000)⟩, ⟨357, true, (77961/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 87, 57, 98, 51, 13, 11], ⟨469, true, (380561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 88, 58, 99, 36, 87, 2], ⟨679, true, (52933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 89, 59, 100, 52, 47, 12], ⟨689, true, (79737/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 3, 98, 99, 54, 18], ⟨269, true, (70037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [71, 3, 0, 100, 41, 54], ⟨268, true, (46673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 39, 40, 51, 102, 94, 50], ⟨378, true, (100047/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 3, 2, 1, 53, 91, 90], ⟨456, true, (29123/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 85, 42, 21, 54, 92, 91], ⟨457, true, (125653/1000000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (125653/1000000)⟩, ⟨456, true, (29123/125000)⟩, ⟨378, true, (100047/500000)⟩, ⟨268, true, (46673/500000)⟩, ⟨269, true, (70037/500000)⟩, ⟨689, true, (79737/200000)⟩, ⟨679, true, (52933/500000)⟩, ⟨469, true, (380561/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [68, 86, 94, 2, 24, 58], ⟨279, true, (75939/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 91, 92, 1, 30, 61, 28], ⟨37, true, (19919/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 92, 93, 2, 43, 58, 42], ⟨67, true, (159549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [70, 93, 94, 3, 41, 53, 98], ⟨367, true, (22653/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 13, 46, 95, 50, 43, 30], ⟨78, true, (103253/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 14, 47, 96, 15, 37, 10], ⟨678, true, (88903/500000)⟩⟩, ⟨.polynomial 86, [24, 74], ⟨139, true, (108273/500000)⟩⟩, ⟨.polynomial 56, [3, 95], ⟨35, true, (142623/200000)⟩⟩]
def state20 : List Endpoint := [⟨35, true, (142623/200000)⟩, ⟨139, true, (108273/500000)⟩, ⟨678, true, (88903/500000)⟩, ⟨78, true, (103253/500000)⟩, ⟨367, true, (22653/200000)⟩, ⟨67, true, (159549/1000000)⟩, ⟨37, true, (19919/50000)⟩, ⟨279, true, (75939/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨35, true, (142623/200000)⟩, ⟨139, true, (108273/500000)⟩, ⟨678, true, (88903/500000)⟩, ⟨78, true, (103253/500000)⟩, ⟨367, true, (22653/200000)⟩, ⟨67, true, (159549/1000000)⟩, ⟨37, true, (19919/50000)⟩, ⟨279, true, (75939/500000)⟩, ⟨457, true, (125653/1000000)⟩, ⟨456, true, (29123/125000)⟩, ⟨378, true, (100047/500000)⟩, ⟨268, true, (46673/500000)⟩, ⟨269, true, (70037/500000)⟩, ⟨689, true, (79737/200000)⟩, ⟨679, true, (52933/500000)⟩, ⟨179, true, (24309/200000)⟩, ⟨369, false, (351661/1000000)⟩, ⟨167, true, (15503/100000)⟩, ⟨467, true, (77881/500000)⟩, ⟨478, true, (103011/1000000)⟩, ⟨357, true, (77961/500000)⟩, ⟨368, true, (125709/1000000)⟩, ⟨235, true, (364371/1000000)⟩, ⟨13, true, (334843/1000000)⟩, ⟨356, false, (411451/1000000)⟩, ⟨79, true, (75701/500000)⟩, ⟨178, true, (24859/200000)⟩, ⟨578, true, (3079/25000)⟩, ⟨347, true, (193403/1000000)⟩, ⟨369, true, (6699/50000)⟩, ⟨129, true, (60897/500000)⟩, ⟨248, true, (115457/1000000)⟩, ⟨59, true, (66789/500000)⟩, ⟨37, false, (290089/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 33, 35, 36, 38, 39, 41, 42, 45, 52, 53, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [69, 14], ⟨249, true, (176429/250000)⟩⟩, ⟨.polynomial 58, [70, 15], ⟨289, true, (176429/250000)⟩⟩, ⟨.polynomial 87, [82, 78, 13], ⟨28, true, (139673/500000)⟩⟩, ⟨.polynomial 88, [54, 9, 81], ⟨357, false, (86189/250000)⟩⟩, ⟨.polynomial 60, [83, 80, 25], ⟨38, true, (311709/1000000)⟩⟩, ⟨.polynomial 61, [83, 10, 62], ⟨56, true, (345549/1000000)⟩⟩, ⟨.polynomial 89, [84, 9, 33], ⟨58, true, (211333/500000)⟩⟩, ⟨.polynomial 90, [10, 32, 62], ⟨89, true, (112727/250000)⟩⟩]
def state21 : List Endpoint := [⟨89, true, (112727/250000)⟩, ⟨58, true, (211333/500000)⟩, ⟨56, true, (345549/1000000)⟩, ⟨38, true, (311709/1000000)⟩, ⟨357, false, (86189/250000)⟩, ⟨28, true, (139673/500000)⟩, ⟨289, true, (176429/250000)⟩, ⟨249, true, (176429/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 91, [83, 77, 12], ⟨237, true, (59853/200000)⟩⟩, ⟨.polynomial 62, [84, 21, 38], ⟨239, true, (183527/500000)⟩⟩, ⟨.polynomial 1, [83, 82, 19], ⟨245, true, (52373/125000)⟩⟩, ⟨.polynomial 63, [84, 80, 29], ⟨247, true, (170881/500000)⟩⟩, ⟨.polynomial 64, [83, 19, 68], ⟨259, true, (168939/500000)⟩⟩, ⟨.polynomial 65, [33, 76, 69], ⟨359, true, (170961/500000)⟩⟩, ⟨.polynomial 66, [24, 77, 69], ⟨389, true, (193047/500000)⟩⟩, ⟨.polynomial 67, [23, 75, 74], ⟨145, true, (311653/1000000)⟩⟩]
def state22 : List Endpoint := [⟨145, true, (311653/1000000)⟩, ⟨389, true, (193047/500000)⟩, ⟨359, true, (170961/500000)⟩, ⟨259, true, (168939/500000)⟩, ⟨247, true, (170881/500000)⟩, ⟨245, true, (52373/125000)⟩, ⟨239, true, (183527/500000)⟩, ⟨237, true, (59853/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [75, 73, 33], ⟨156, true, (34103/100000)⟩⟩, ⟨.polynomial 70, [43, 32, 72], ⟨189, true, (8471/25000)⟩⟩, ⟨.polynomial 3, [18, 95, 41, 50, 67], ⟨15, true, (140241/1000000)⟩⟩, ⟨.polynomial 4, [100, 17, 16, 49, 61], ⟨29, true, (60213/500000)⟩⟩, ⟨.polynomial 7, [93, 7, 19, 92, 65], ⟨269, true, (70329/500000)⟩⟩, ⟨.polynomial 71, [94, 19, 52, 0, 65], ⟨268, true, (93667/1000000)⟩⟩, ⟨.polynomial 10, [22, 86, 101, 87, 72], ⟨356, true, (44673/250000)⟩⟩, ⟨.polynomial 12, [54, 84, 22, 85, 68], ⟨489, true, (110679/1000000)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (110679/1000000)⟩, ⟨356, true, (44673/250000)⟩, ⟨268, true, (93667/1000000)⟩, ⟨269, true, (70329/500000)⟩, ⟨29, true, (60213/500000)⟩, ⟨15, true, (140241/1000000)⟩, ⟨189, true, (8471/25000)⟩, ⟨156, true, (34103/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [91, 86, 90, 8, 64], ⟨148, true, (69701/500000)⟩⟩, ⟨.polynomial 14, [25, 96, 103, 47, 78], ⟨357, true, (156231/1000000)⟩⟩, ⟨.polynomial 72, [26, 84, 7, 12, 65], ⟨59, true, (27333/200000)⟩⟩, ⟨.polynomial 92, [106, 10, 21, 91, 51], ⟨16, true, (155187/1000000)⟩⟩, ⟨.polynomial 93, [34, 99, 106, 19, 24], ⟨27, true, (188193/1000000)⟩⟩, ⟨.polynomial 16, [24, 91, 22, 95, 67], ⟨48, true, (142749/1000000)⟩⟩, ⟨.polynomial 17, [104, 6, 28, 96, 67], ⟨248, true, (115861/1000000)⟩⟩, ⟨.polynomial 94, [11, 13, 108, 29, 78], ⟨129, true, (123749/1000000)⟩⟩]
def state24 : List Endpoint := [⟨129, true, (123749/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨48, true, (142749/1000000)⟩, ⟨27, true, (188193/1000000)⟩, ⟨16, true, (155187/1000000)⟩, ⟨59, true, (27333/200000)⟩, ⟨357, true, (156231/1000000)⟩, ⟨148, true, (69701/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [22, 87, 30, 95, 69], ⟨279, true, (76123/500000)⟩⟩, ⟨.polynomial 73, [32, 88, 0, 9, 74], ⟨479, true, (47183/500000)⟩⟩, ⟨.polynomial 74, [102, 110, 96, 113, 100, 28, 72], ⟨46, true, (58549/500000)⟩⟩, ⟨.polynomial 75, [17, 114, 27, 99, 112, 56, 51], ⟨18, true, (242101/1000000)⟩⟩, ⟨.polynomial 77, [5, 65, 12, 111, 35, 57, 77], ⟨346, true, (131033/1000000)⟩⟩, ⟨.polynomial 26, [19, 112, 35, 101, 5, 58, 79], ⟨369, true, (136191/1000000)⟩⟩, ⟨.polynomial 31, [38, 98, 19, 66, 61, 46, 77], ⟨47, true, (6483/40000)⟩⟩, ⟨.polynomial 78, [113, 5, 24, 27, 29, 58, 80], ⟨347, true, (204263/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (204263/1000000)⟩, ⟨47, true, (6483/40000)⟩, ⟨369, true, (136191/1000000)⟩, ⟨346, true, (131033/1000000)⟩, ⟨18, true, (242101/1000000)⟩, ⟨46, true, (58549/500000)⟩, ⟨479, true, (47183/500000)⟩, ⟨279, true, (76123/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, true, (204263/1000000)⟩, ⟨47, true, (6483/40000)⟩, ⟨369, true, (136191/1000000)⟩, ⟨346, true, (131033/1000000)⟩, ⟨18, true, (242101/1000000)⟩, ⟨46, true, (58549/500000)⟩, ⟨479, true, (47183/500000)⟩, ⟨279, true, (76123/500000)⟩, ⟨129, true, (123749/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨48, true, (142749/1000000)⟩, ⟨27, true, (188193/1000000)⟩, ⟨16, true, (155187/1000000)⟩, ⟨59, true, (27333/200000)⟩, ⟨357, true, (156231/1000000)⟩, ⟨148, true, (69701/500000)⟩, ⟨489, true, (110679/1000000)⟩, ⟨356, true, (44673/250000)⟩, ⟨268, true, (93667/1000000)⟩, ⟨269, true, (70329/500000)⟩, ⟨15, true, (140241/1000000)⟩, ⟨389, true, (193047/500000)⟩, ⟨247, true, (170881/500000)⟩, ⟨245, true, (52373/125000)⟩, ⟨56, true, (345549/1000000)⟩, ⟨38, true, (311709/1000000)⟩, ⟨289, true, (176429/250000)⟩, ⟨249, true, (176429/250000)⟩, ⟨35, true, (142623/200000)⟩, ⟨139, true, (108273/500000)⟩, ⟨678, true, (88903/500000)⟩, ⟨78, true, (103253/500000)⟩, ⟨67, true, (159549/1000000)⟩, ⟨457, true, (125653/1000000)⟩, ⟨456, true, (29123/125000)⟩, ⟨689, true, (79737/200000)⟩, ⟨179, true, (24309/200000)⟩, ⟨368, true, (125709/1000000)⟩, ⟨13, true, (334843/1000000)⟩, ⟨37, false, (290089/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 28, 29, 34, 35, 38, 39, 40, 41, 42, 43, 45, 48, 49, 53, 55, 61, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [9, 62, 16, 77, 26, 33, 50], ⟨578, true, (25111/200000)⟩⟩, ⟨.polynomial 33, [10, 37, 17, 77, 27, 67, 51], ⟨178, true, (62613/500000)⟩⟩, ⟨.polynomial 95, [40, 37, 31, 84, 85, 39, 57], ⟨168, true, (20879/100000)⟩⟩, ⟨.polynomial 81, [31, 39, 23, 72, 41, 65, 48], ⟨79, true, (156503/1000000)⟩⟩, ⟨.polynomial 82, [89, 9, 7], ⟨34, true, (341131/1000000)⟩⟩, ⟨.polynomial 36, [62, 90, 29], ⟨356, false, (397587/1000000)⟩⟩, ⟨.polynomial 38, [91, 18, 76], ⟨13, true, (341187/1000000)⟩⟩, ⟨.polynomial 83, [38, 3, 68], ⟨89, true, (456009/1000000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (456009/1000000)⟩, ⟨13, true, (341187/1000000)⟩, ⟨356, false, (397587/1000000)⟩, ⟨34, true, (341131/1000000)⟩, ⟨79, true, (156503/1000000)⟩, ⟨168, true, (20879/100000)⟩, ⟨178, true, (62613/500000)⟩, ⟨578, true, (25111/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [89, 86, 25], ⟨235, true, (91173/250000)⟩⟩, ⟨.polynomial 42, [90, 28, 11], ⟨239, true, (369849/1000000)⟩⟩, ⟨.polynomial 45, [87, 17, 72], ⟨259, true, (169123/500000)⟩⟩, ⟨.polynomial 46, [86, 29, 41], ⟨278, true, (364473/1000000)⟩⟩, ⟨.polynomial 84, [12, 81, 18], ⟨349, true, (391629/1000000)⟩⟩, ⟨.polynomial 47, [27, 82, 75], ⟨359, true, (342231/1000000)⟩⟩, ⟨.polynomial 85, [80, 20, 50], ⟨149, true, (308911/1000000)⟩⟩, ⟨.polynomial 49, [13, 51, 76], ⟨189, true, (339771/1000000)⟩⟩]
def state27 : List Endpoint := [⟨189, true, (339771/1000000)⟩, ⟨149, true, (308911/1000000)⟩, ⟨359, true, (342231/1000000)⟩, ⟨349, true, (391629/1000000)⟩, ⟨278, true, (364473/1000000)⟩, ⟨259, true, (169123/500000)⟩, ⟨239, true, (369849/1000000)⟩, ⟨235, true, (91173/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [9, 55], ⟨17, true, (18461/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 96, 22, 103, 42, 97, 89], ⟨368, true, (12637/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 95, 102, 29, 46, 9], ⟨357, true, (78139/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 96, 103, 30, 29, 28, 87], ⟨478, true, (12941/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 38, 102, 106, 21, 42, 0], ⟨467, true, (31773/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 39, 103, 107, 4, 97, 19], ⟨167, true, (31231/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [79, 39, 46, 107, 15, 42], ⟨16, true, (783/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [80, 40, 47, 108, 78, 9], ⟨369, false, (42307/125000)⟩⟩]
def state28 : List Endpoint := [⟨369, false, (42307/125000)⟩, ⟨16, true, (783/5000)⟩, ⟨167, true, (31231/200000)⟩, ⟨467, true, (31773/200000)⟩, ⟨478, true, (12941/125000)⟩, ⟨357, true, (78139/500000)⟩, ⟨368, true, (12637/100000)⟩, ⟨17, true, (18461/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [80, 94, 1, 109, 81, 44], ⟨56, false, (563133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 95, 2, 110, 35, 97, 40], ⟨468, true, (53741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 96, 3, 111, 22, 95, 62], ⟨679, true, (6679/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [81, 60, 111, 28, 110, 12, 91], ⟨179, true, (122101/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 91, 60, 112, 38, 96, 2], ⟨478, true, (103607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 99, 69, 110, 56, 16, 14], ⟨469, true, (77189/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 100, 70, 111, 56, 51, 14], ⟨689, true, (404567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [82, 65, 109, 110, 58, 20], ⟨269, true, (140707/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (140707/1000000)⟩, ⟨689, true, (404567/1000000)⟩, ⟨469, true, (77189/200000)⟩, ⟨478, true, (103607/1000000)⟩, ⟨179, true, (122101/1000000)⟩, ⟨679, true, (6679/62500)⟩, ⟨468, true, (53741/500000)⟩, ⟨56, false, (563133/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [82, 2, 0, 111, 41, 58], ⟨268, true, (93739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 39, 40, 55, 113, 105, 54], ⟨378, true, (207601/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 3, 2, 1, 57, 102, 101], ⟨456, true, (60971/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [82, 96, 42, 23, 58, 103, 102], ⟨457, true, (31921/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [79, 97, 105, 2, 26, 62], ⟨279, true, (152643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [79, 102, 103, 1, 32, 65, 30], ⟨37, true, (202401/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [80, 103, 104, 2, 43, 62, 15], ⟨67, true, (82737/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [81, 104, 105, 3, 42, 56, 109], ⟨367, true, (114173/1000000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (114173/1000000)⟩, ⟨67, true, (82737/500000)⟩, ⟨37, true, (202401/500000)⟩, ⟨279, true, (152643/1000000)⟩, ⟨457, true, (31921/250000)⟩, ⟨456, true, (60971/250000)⟩, ⟨378, true, (207601/1000000)⟩, ⟨268, true, (93739/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨367, true, (114173/1000000)⟩, ⟨67, true, (82737/500000)⟩, ⟨37, true, (202401/500000)⟩, ⟨279, true, (152643/1000000)⟩, ⟨457, true, (31921/250000)⟩, ⟨456, true, (60971/250000)⟩, ⟨378, true, (207601/1000000)⟩, ⟨268, true, (93739/1000000)⟩, ⟨269, true, (140707/1000000)⟩, ⟨689, true, (404567/1000000)⟩, ⟨478, true, (103607/1000000)⟩, ⟨179, true, (122101/1000000)⟩, ⟨679, true, (6679/62500)⟩, ⟨468, true, (53741/500000)⟩, ⟨369, false, (42307/125000)⟩, ⟨16, true, (783/5000)⟩, ⟨167, true, (31231/200000)⟩, ⟨467, true, (31773/200000)⟩, ⟨357, true, (78139/500000)⟩, ⟨368, true, (12637/100000)⟩, ⟨189, true, (339771/1000000)⟩, ⟨235, true, (91173/250000)⟩, ⟨89, true, (456009/1000000)⟩, ⟨356, false, (397587/1000000)⟩, ⟨79, true, (156503/1000000)⟩, ⟨168, true, (20879/100000)⟩, ⟨178, true, (62613/500000)⟩, ⟨578, true, (25111/200000)⟩, ⟨347, true, (204263/1000000)⟩, ⟨369, true, (136191/1000000)⟩, ⟨18, true, (242101/1000000)⟩, ⟨479, true, (47183/500000)⟩, ⟨129, true, (123749/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨48, true, (142749/1000000)⟩, ⟨59, true, (27333/200000)⟩, ⟨37, false, (290089/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 31, 32, 34, 36, 37, 38, 39, 40, 42, 44, 46, 48, 49, 50, 53, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [38, 11, 31, 63, 34, 30, 22], ⟨78, true, (219331/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 12, 32, 64, 14, 26, 10], ⟨678, true, (567/3125)⟩⟩, ⟨.polynomial 86, [22, 42], ⟨139, true, (219391/1000000)⟩⟩, ⟨.polynomial 56, [3, 63], ⟨35, true, (714023/1000000)⟩⟩, ⟨.polynomial 57, [76, 16], ⟨249, true, (353357/500000)⟩⟩, ⟨.polynomial 58, [77, 17], ⟨289, true, (353357/500000)⟩⟩, ⟨.polynomial 87, [89, 85, 13], ⟨28, true, (279739/1000000)⟩⟩, ⟨.polynomial 88, [61, 9, 88], ⟨357, false, (169167/500000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (169167/500000)⟩, ⟨28, true, (279739/1000000)⟩, ⟨289, true, (353357/500000)⟩, ⟨249, true, (353357/500000)⟩, ⟨35, true, (714023/1000000)⟩, ⟨139, true, (219391/1000000)⟩, ⟨678, true, (567/3125)⟩, ⟨78, true, (219331/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [90, 23, 75], ⟨13, true, (1713/5000)⟩⟩, ⟨.polynomial 60, [91, 88, 28], ⟨38, true, (31237/100000)⟩⟩, ⟨.polynomial 61, [91, 11, 70], ⟨56, true, (175737/500000)⟩⟩, ⟨.polynomial 89, [92, 10, 38], ⟨58, true, (218943/500000)⟩⟩, ⟨.polynomial 90, [11, 36, 70], ⟨89, true, (234417/500000)⟩⟩, ⟨.polynomial 91, [91, 85, 13], ⟨237, true, (300173/1000000)⟩⟩, ⟨.polynomial 62, [92, 22, 43], ⟨239, true, (184949/500000)⟩⟩, ⟨.polynomial 1, [91, 90, 20], ⟨245, true, (107471/250000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (107471/250000)⟩, ⟨239, true, (184949/500000)⟩, ⟨237, true, (300173/1000000)⟩, ⟨89, true, (234417/500000)⟩, ⟨58, true, (218943/500000)⟩, ⟨56, true, (175737/500000)⟩, ⟨38, true, (31237/100000)⟩, ⟨13, true, (1713/5000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [92, 88, 33], ⟨247, true, (68973/200000)⟩⟩, ⟨.polynomial 64, [91, 20, 76], ⟨259, true, (338643/1000000)⟩⟩, ⟨.polynomial 65, [36, 84, 77], ⟨359, true, (171139/500000)⟩⟩, ⟨.polynomial 66, [25, 85, 77], ⟨389, true, (393601/1000000)⟩⟩, ⟨.polynomial 67, [24, 83, 82], ⟨145, true, (78421/250000)⟩⟩, ⟨.polynomial 69, [83, 81, 37], ⟨156, true, (68431/200000)⟩⟩, ⟨.polynomial 70, [48, 33, 80], ⟨189, true, (340327/1000000)⟩⟩, ⟨.polynomial 3, [19, 103, 14, 58, 75], ⟨15, true, (142991/1000000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (142991/1000000)⟩, ⟨189, true, (340327/1000000)⟩, ⟨156, true, (68431/200000)⟩, ⟨145, true, (78421/250000)⟩, ⟨389, true, (393601/1000000)⟩, ⟨359, true, (171139/500000)⟩, ⟨259, true, (338643/1000000)⟩, ⟨247, true, (68973/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [108, 18, 17, 56, 69], ⟨29, true, (121257/1000000)⟩⟩, ⟨.polynomial 7, [101, 7, 20, 100, 73], ⟨269, true, (28179/200000)⟩⟩, ⟨.polynomial 71, [102, 20, 59, 0, 73], ⟨268, true, (9387/100000)⟩⟩, ⟨.polynomial 10, [23, 94, 109, 95, 80], ⟨356, true, (178829/1000000)⟩⟩, ⟨.polynomial 12, [61, 92, 23, 93, 76], ⟨489, true, (27717/250000)⟩⟩, ⟨.polynomial 13, [99, 94, 98, 8, 72], ⟨148, true, (13977/100000)⟩⟩, ⟨.polynomial 14, [26, 104, 111, 51, 86], ⟨357, true, (15641/100000)⟩⟩, ⟨.polynomial 72, [27, 92, 7, 12, 73], ⟨59, true, (4311/31250)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (4311/31250)⟩, ⟨357, true, (15641/100000)⟩, ⟨148, true, (13977/100000)⟩, ⟨489, true, (27717/250000)⟩, ⟨356, true, (178829/1000000)⟩, ⟨268, true, (9387/100000)⟩, ⟨269, true, (28179/200000)⟩, ⟨29, true, (121257/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [114, 10, 21, 99, 55], ⟨16, true, (162247/1000000)⟩⟩, ⟨.polynomial 93, [35, 107, 114, 19, 25], ⟨27, true, (9689/50000)⟩⟩, ⟨.polynomial 16, [24, 99, 22, 103, 75], ⟨48, true, (36459/250000)⟩⟩, ⟨.polynomial 17, [112, 6, 29, 104, 75], ⟨248, true, (11603/100000)⟩⟩, ⟨.polynomial 94, [11, 13, 116, 30, 86], ⟨129, true, (62197/500000)⟩⟩, ⟨.polynomial 19, [22, 95, 31, 103, 77], ⟨279, true, (152791/1000000)⟩⟩, ⟨.polynomial 73, [33, 96, 0, 9, 82], ⟨479, true, (47287/500000)⟩⟩, ⟨.polynomial 74, [110, 118, 104, 121, 108, 28, 80], ⟨46, true, (473/4000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (473/4000)⟩, ⟨479, true, (47287/500000)⟩, ⟨279, true, (152791/1000000)⟩, ⟨129, true, (62197/500000)⟩, ⟨248, true, (11603/100000)⟩, ⟨48, true, (36459/250000)⟩, ⟨27, true, (9689/50000)⟩, ⟨16, true, (162247/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨46, true, (473/4000)⟩, ⟨479, true, (47287/500000)⟩, ⟨279, true, (152791/1000000)⟩, ⟨129, true, (62197/500000)⟩, ⟨248, true, (11603/100000)⟩, ⟨48, true, (36459/250000)⟩, ⟨27, true, (9689/50000)⟩, ⟨16, true, (162247/1000000)⟩, ⟨59, true, (4311/31250)⟩, ⟨357, true, (15641/100000)⟩, ⟨148, true, (13977/100000)⟩, ⟨489, true, (27717/250000)⟩, ⟨356, true, (178829/1000000)⟩, ⟨268, true, (9387/100000)⟩, ⟨269, true, (28179/200000)⟩, ⟨15, true, (142991/1000000)⟩, ⟨189, true, (340327/1000000)⟩, ⟨389, true, (393601/1000000)⟩, ⟨247, true, (68973/200000)⟩, ⟨245, true, (107471/250000)⟩, ⟨239, true, (184949/500000)⟩, ⟨89, true, (234417/500000)⟩, ⟨56, true, (175737/500000)⟩, ⟨38, true, (31237/100000)⟩, ⟨13, true, (1713/5000)⟩, ⟨289, true, (353357/500000)⟩, ⟨249, true, (353357/500000)⟩, ⟨35, true, (714023/1000000)⟩, ⟨139, true, (219391/1000000)⟩, ⟨678, true, (567/3125)⟩, ⟨78, true, (219331/1000000)⟩, ⟨67, true, (82737/500000)⟩, ⟨457, true, (31921/250000)⟩, ⟨456, true, (60971/250000)⟩, ⟨689, true, (404567/1000000)⟩, ⟨478, true, (103607/1000000)⟩, ⟨179, true, (122101/1000000)⟩, ⟨369, false, (42307/125000)⟩, ⟨368, true, (12637/100000)⟩, ⟨347, true, (204263/1000000)⟩, ⟨369, true, (136191/1000000)⟩, ⟨37, false, (290089/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 23, 24, 25, 27, 29, 30, 31, 34, 35, 36, 37, 38, 39, 41, 44, 45, 49, 50, 51, 54, 59, 68, 69, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [16, 87, 21, 72, 85, 38, 37], ⟨18, true, (128531/500000)⟩⟩, ⟨.polynomial 77, [5, 41, 12, 84, 27, 39, 50], ⟨346, true, (2641/20000)⟩⟩, ⟨.polynomial 26, [18, 85, 27, 74, 5, 40, 52], ⟨369, true, (34167/250000)⟩⟩, ⟨.polynomial 31, [30, 71, 18, 42, 27, 35, 50], ⟨47, true, (166667/1000000)⟩⟩, ⟨.polynomial 78, [86, 5, 21, 22, 24, 39, 53], ⟨347, true, (41841/200000)⟩⟩, ⟨.polynomial 79, [9, 69, 16, 84, 30, 37, 57], ⟨578, true, (127379/1000000)⟩⟩, ⟨.polynomial 33, [10, 42, 17, 84, 31, 74, 58], ⟨178, true, (125487/1000000)⟩⟩, ⟨.polynomial 95, [31, 41, 35, 91, 92, 45, 64], ⟨168, true, (53913/250000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (53913/250000)⟩, ⟨178, true, (125487/1000000)⟩, ⟨578, true, (127379/1000000)⟩, ⟨347, true, (41841/200000)⟩, ⟨47, true, (166667/1000000)⟩, ⟨369, true, (34167/250000)⟩, ⟨346, true, (2641/20000)⟩, ⟨18, true, (128531/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 81, [35, 44, 23, 79, 32, 72, 55], ⟨79, true, (158279/1000000)⟩⟩, ⟨.polynomial 82, [96, 9, 7], ⟨34, true, (3433/10000)⟩⟩, ⟨.polynomial 36, [69, 97, 32], ⟨356, false, (195831/500000)⟩⟩, ⟨.polynomial 38, [98, 18, 83], ⟨13, true, (348247/1000000)⟩⟩, ⟨.polynomial 83, [42, 3, 75], ⟨89, true, (47061/100000)⟩⟩, ⟨.polynomial 41, [96, 93, 25], ⟨235, true, (364829/1000000)⟩⟩, ⟨.polynomial 42, [97, 28, 11], ⟨239, true, (370563/1000000)⟩⟩, ⟨.polynomial 45, [94, 17, 79], ⟨259, true, (338791/1000000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (338791/1000000)⟩, ⟨239, true, (370563/1000000)⟩, ⟨235, true, (364829/1000000)⟩, ⟨89, true, (47061/100000)⟩, ⟨13, true, (348247/1000000)⟩, ⟨356, false, (195831/500000)⟩, ⟨34, true, (3433/10000)⟩, ⟨79, true, (158279/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 46, [93, 29, 45], ⟨278, true, (36831/100000)⟩⟩, ⟨.polynomial 84, [12, 88, 18], ⟨349, true, (396779/1000000)⟩⟩, ⟨.polynomial 47, [27, 89, 82], ⟨359, true, (34241/100000)⟩⟩, ⟨.polynomial 85, [87, 20, 55], ⟨149, true, (12387/40000)⟩⟩, ⟨.polynomial 49, [13, 56, 83], ⟨189, true, (85147/250000)⟩⟩, ⟨.polynomial 51, [9, 62], ⟨17, true, (18843/125000)⟩⟩, ⟨.polynomial 96, [3, 67], ⟨589, true, (1923/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 104, 23, 111, 46, 105, 97], ⟨368, true, (126471/1000000)⟩⟩]
def state38 : List Endpoint := [⟨368, true, (126471/1000000)⟩, ⟨589, true, (1923/15625)⟩, ⟨17, true, (18843/125000)⟩, ⟨189, true, (85147/250000)⟩, ⟨149, true, (12387/40000)⟩, ⟨359, true, (34241/100000)⟩, ⟨349, true, (396779/1000000)⟩, ⟨278, true, (36831/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [85, 103, 110, 30, 51, 10], ⟨357, true, (156429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [86, 104, 111, 31, 30, 29, 95], ⟨478, true, (13/125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 39, 110, 114, 22, 44, 0], ⟨467, true, (257/1600)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 40, 111, 115, 5, 105, 20], ⟨167, true, (78451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [87, 40, 50, 115, 16, 43], ⟨16, true, (162291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [88, 41, 51, 116, 86, 10], ⟨369, false, (13313/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [88, 102, 1, 117, 89, 45], ⟨56, false, (562719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 103, 2, 118, 36, 105, 41], ⟨468, true, (54001/500000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (54001/500000)⟩, ⟨56, false, (562719/1000000)⟩, ⟨369, false, (13313/40000)⟩, ⟨16, true, (162291/1000000)⟩, ⟨167, true, (78451/500000)⟩, ⟨467, true, (257/1600)⟩, ⟨478, true, (13/125)⟩, ⟨357, true, (156429/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 104, 3, 119, 23, 103, 68], ⟨679, true, (21443/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [89, 65, 119, 29, 118, 13, 99], ⟨179, true, (30551/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 99, 65, 120, 39, 104, 2], ⟨478, true, (104211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [89, 107, 77, 118, 61, 17, 15], ⟨469, true, (387659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [90, 108, 78, 119, 61, 53, 15], ⟨689, true, (406807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [90, 70, 117, 118, 63, 21], ⟨269, true, (28183/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [90, 2, 0, 119, 42, 63], ⟨268, true, (939/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 40, 41, 57, 121, 113, 56], ⟨378, true, (211603/1000000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (211603/1000000)⟩, ⟨268, true, (939/10000)⟩, ⟨269, true, (28183/200000)⟩, ⟨689, true, (406807/1000000)⟩, ⟨469, true, (387659/1000000)⟩, ⟨478, true, (104211/1000000)⟩, ⟨179, true, (30551/250000)⟩, ⟨679, true, (21443/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨378, true, (211603/1000000)⟩, ⟨268, true, (939/10000)⟩, ⟨269, true, (28183/200000)⟩, ⟨689, true, (406807/1000000)⟩, ⟨478, true, (104211/1000000)⟩, ⟨179, true, (30551/250000)⟩, ⟨679, true, (21443/200000)⟩, ⟨468, true, (54001/500000)⟩, ⟨369, false, (13313/40000)⟩, ⟨16, true, (162291/1000000)⟩, ⟨167, true, (78451/500000)⟩, ⟨467, true, (257/1600)⟩, ⟨357, true, (156429/1000000)⟩, ⟨368, true, (126471/1000000)⟩, ⟨589, true, (1923/15625)⟩, ⟨189, true, (85147/250000)⟩, ⟨278, true, (36831/100000)⟩, ⟨239, true, (370563/1000000)⟩, ⟨235, true, (364829/1000000)⟩, ⟨89, true, (47061/100000)⟩, ⟨13, true, (348247/1000000)⟩, ⟨356, false, (195831/500000)⟩, ⟨34, true, (3433/10000)⟩, ⟨79, true, (158279/1000000)⟩, ⟨168, true, (53913/250000)⟩, ⟨178, true, (125487/1000000)⟩, ⟨578, true, (127379/1000000)⟩, ⟨347, true, (41841/200000)⟩, ⟨369, true, (34167/250000)⟩, ⟨346, true, (2641/20000)⟩, ⟨18, true, (128531/500000)⟩, ⟨46, true, (473/4000)⟩, ⟨479, true, (47287/500000)⟩, ⟨279, true, (152791/1000000)⟩, ⟨129, true, (62197/500000)⟩, ⟨248, true, (11603/100000)⟩, ⟨48, true, (36459/250000)⟩, ⟨59, true, (4311/31250)⟩, ⟨356, true, (178829/1000000)⟩, ⟨245, true, (107471/250000)⟩, ⟨56, true, (175737/500000)⟩, ⟨289, true, (353357/500000)⟩, ⟨35, true, (714023/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 52, 59, 62, 65, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 3, 2, 1, 39, 71, 70], ⟨456, true, (249793/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 65, 34, 17, 40, 72, 71], ⟨457, true, (32211/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [48, 66, 74, 2, 22, 32, 88], ⟨17, true, (152507/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [49, 67, 75, 3, 20, 44], ⟨279, true, (76443/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 72, 73, 2, 26, 46, 24], ⟨37, true, (81583/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 73, 74, 3, 36, 45, 14], ⟨67, true, (168603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 74, 75, 4, 35, 44, 79], ⟨367, true, (11437/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [51, 12, 39, 76, 43, 37, 26], ⟨78, true, (113411/500000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (113411/500000)⟩, ⟨367, true, (11437/100000)⟩, ⟨67, true, (168603/1000000)⟩, ⟨37, true, (81583/200000)⟩, ⟨279, true, (76443/500000)⟩, ⟨17, true, (152507/1000000)⟩, ⟨457, true, (32211/250000)⟩, ⟨456, true, (249793/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [52, 13, 40, 77, 15, 32, 11], ⟨678, true, (183513/1000000)⟩⟩, ⟨.polynomial 86, [24, 55], ⟨139, true, (219919/1000000)⟩⟩, ⟨.polynomial 56, [3, 76], ⟨35, true, (35711/50000)⟩⟩, ⟨.polynomial 57, [89, 17], ⟨249, true, (141413/200000)⟩⟩, ⟨.polynomial 58, [90, 18], ⟨289, true, (141413/200000)⟩⟩, ⟨.polynomial 87, [102, 98, 14], ⟨28, true, (2799/10000)⟩⟩, ⟨.polynomial 88, [74, 9, 101], ⟨357, false, (335221/1000000)⟩⟩, ⟨.polynomial 59, [103, 24, 88], ⟨13, true, (348291/1000000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (348291/1000000)⟩, ⟨357, false, (335221/1000000)⟩, ⟨28, true, (2799/10000)⟩, ⟨289, true, (141413/200000)⟩, ⟨249, true, (141413/200000)⟩, ⟨35, true, (35711/50000)⟩, ⟨139, true, (219919/1000000)⟩, ⟨678, true, (183513/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [104, 101, 29], ⟨38, true, (312471/1000000)⟩⟩, ⟨.polynomial 61, [104, 11, 83], ⟨56, true, (354603/1000000)⟩⟩, ⟨.polynomial 89, [105, 10, 44], ⟨58, true, (447201/1000000)⟩⟩, ⟨.polynomial 90, [11, 42, 83], ⟨89, true, (478101/1000000)⟩⟩, ⟨.polynomial 91, [104, 98, 13], ⟨237, true, (30037/100000)⟩⟩, ⟨.polynomial 62, [105, 23, 49], ⟨239, true, (370583/1000000)⟩⟩, ⟨.polynomial 1, [104, 103, 21], ⟨245, true, (435793/1000000)⟩⟩, ⟨.polynomial 63, [105, 101, 34], ⟨247, true, (2773/8000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (2773/8000)⟩, ⟨245, true, (435793/1000000)⟩, ⟨239, true, (370583/1000000)⟩, ⟨237, true, (30037/100000)⟩, ⟨89, true, (478101/1000000)⟩, ⟨58, true, (447201/1000000)⟩, ⟨56, true, (354603/1000000)⟩, ⟨38, true, (312471/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [104, 20, 89], ⟨259, true, (169443/500000)⟩⟩, ⟨.polynomial 65, [37, 97, 90], ⟨359, true, (342429/1000000)⟩⟩, ⟨.polynomial 66, [26, 98, 90], ⟨389, true, (397603/1000000)⟩⟩, ⟨.polynomial 67, [25, 96, 95], ⟨145, true, (78711/250000)⟩⟩, ⟨.polynomial 69, [96, 94, 38], ⟨156, true, (171451/500000)⟩⟩, ⟨.polynomial 97, [95, 94, 35], ⟨569, true, (58643/200000)⟩⟩, ⟨.polynomial 70, [55, 35, 94], ⟨189, true, (340691/1000000)⟩⟩, ⟨.polynomial 3, [20, 117, 15, 68, 89], ⟨15, true, (144563/1000000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (144563/1000000)⟩, ⟨189, true, (340691/1000000)⟩, ⟨569, true, (58643/200000)⟩, ⟨156, true, (171451/500000)⟩, ⟨145, true, (78711/250000)⟩, ⟨389, true, (397603/1000000)⟩, ⟨359, true, (342429/1000000)⟩, ⟨259, true, (169443/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨15, true, (144563/1000000)⟩, ⟨189, true, (340691/1000000)⟩, ⟨569, true, (58643/200000)⟩, ⟨156, true, (171451/500000)⟩, ⟨145, true, (78711/250000)⟩, ⟨389, true, (397603/1000000)⟩, ⟨359, true, (342429/1000000)⟩, ⟨259, true, (169443/500000)⟩, ⟨247, true, (2773/8000)⟩, ⟨245, true, (435793/1000000)⟩, ⟨239, true, (370583/1000000)⟩, ⟨237, true, (30037/100000)⟩, ⟨89, true, (478101/1000000)⟩, ⟨58, true, (447201/1000000)⟩, ⟨56, true, (354603/1000000)⟩, ⟨38, true, (312471/1000000)⟩, ⟨13, true, (348291/1000000)⟩, ⟨357, false, (335221/1000000)⟩, ⟨28, true, (2799/10000)⟩, ⟨289, true, (141413/200000)⟩, ⟨249, true, (141413/200000)⟩, ⟨35, true, (35711/50000)⟩, ⟨139, true, (219919/1000000)⟩, ⟨678, true, (183513/1000000)⟩, ⟨78, true, (113411/500000)⟩, ⟨67, true, (168603/1000000)⟩, ⟨37, true, (81583/200000)⟩, ⟨17, true, (152507/1000000)⟩, ⟨457, true, (32211/250000)⟩, ⟨456, true, (249793/1000000)⟩, ⟨689, true, (406807/1000000)⟩, ⟨478, true, (104211/1000000)⟩, ⟨179, true, (30551/250000)⟩, ⟨369, false, (13313/40000)⟩, ⟨368, true, (126471/1000000)⟩, ⟨589, true, (1923/15625)⟩, ⟨235, true, (364829/1000000)⟩, ⟨356, false, (195831/500000)⟩, ⟨347, true, (41841/200000)⟩, ⟨369, true, (34167/250000)⟩, ⟨129, true, (62197/500000)⟩, ⟨248, true, (11603/100000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 35, 36, 37, 40, 45, 46, 50, 53, 59, 60, 66, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 4, [89, 19, 18, 40, 50], ⟨29, true, (121539/1000000)⟩⟩, ⟨.polynomial 7, [82, 8, 21, 81, 54], ⟨269, true, (8811/62500)⟩⟩, ⟨.polynomial 71, [83, 21, 43, 0, 54], ⟨268, true, (18789/200000)⟩⟩, ⟨.polynomial 10, [24, 75, 90, 76, 61], ⟨356, true, (89429/500000)⟩⟩, ⟨.polynomial 12, [45, 73, 24, 74, 57], ⟨489, true, (55469/500000)⟩⟩, ⟨.polynomial 13, [80, 75, 79, 9, 53], ⟨148, true, (139981/1000000)⟩⟩, ⟨.polynomial 14, [27, 85, 92, 42, 67], ⟨357, true, (78229/500000)⟩⟩, ⟨.polynomial 72, [28, 73, 7, 13, 54], ⟨59, true, (138643/1000000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (138643/1000000)⟩, ⟨357, true, (78229/500000)⟩, ⟨148, true, (139981/1000000)⟩, ⟨489, true, (55469/500000)⟩, ⟨356, true, (89429/500000)⟩, ⟨268, true, (18789/200000)⟩, ⟨269, true, (8811/62500)⟩, ⟨29, true, (121539/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 92, [95, 11, 22, 80, 45], ⟨16, true, (82811/500000)⟩⟩, ⟨.polynomial 93, [35, 88, 95, 20, 26], ⟨27, true, (98249/500000)⟩⟩, ⟨.polynomial 16, [25, 80, 23, 84, 56], ⟨48, true, (147667/1000000)⟩⟩, ⟨.polynomial 17, [93, 6, 30, 85, 56], ⟨248, true, (11609/100000)⟩⟩, ⟨.polynomial 94, [11, 13, 97, 31, 67], ⟨129, true, (24919/200000)⟩⟩, ⟨.polynomial 19, [23, 76, 32, 84, 58], ⟨279, true, (76469/500000)⟩⟩, ⟨.polynomial 73, [34, 77, 0, 9, 63], ⟨479, true, (47321/500000)⟩⟩, ⟨.polynomial 74, [91, 99, 85, 102, 89, 29, 61], ⟨46, true, (59429/500000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (59429/500000)⟩, ⟨479, true, (47321/500000)⟩, ⟨279, true, (76469/500000)⟩, ⟨129, true, (24919/200000)⟩, ⟨248, true, (11609/100000)⟩, ⟨48, true, (147667/1000000)⟩, ⟨27, true, (98249/500000)⟩, ⟨16, true, (82811/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 98, [46, 25, 51, 97, 18, 4, 68], ⟨568, true, (127433/500000)⟩⟩, ⟨.polynomial 75, [18, 104, 29, 89, 102, 51, 50], ⟨18, true, (264131/1000000)⟩⟩, ⟨.polynomial 77, [6, 57, 13, 101, 38, 52, 67], ⟨346, true, (132263/1000000)⟩⟩, ⟨.polynomial 26, [20, 102, 38, 91, 6, 53, 69], ⟨369, true, (68397/500000)⟩⟩, ⟨.polynomial 31, [41, 88, 20, 58, 36, 48, 67], ⟨47, true, (169279/1000000)⟩⟩, ⟨.polynomial 78, [103, 6, 26, 29, 31, 52, 70], ⟨347, true, (211929/1000000)⟩⟩, ⟨.polynomial 79, [10, 86, 17, 101, 41, 50, 74], ⟨578, true, (128383/1000000)⟩⟩, ⟨.polynomial 33, [11, 55, 18, 101, 42, 91, 75], ⟨178, true, (1962/15625)⟩⟩]
def state47 : List Endpoint := [⟨178, true, (1962/15625)⟩, ⟨578, true, (128383/1000000)⟩, ⟨347, true, (211929/1000000)⟩, ⟨47, true, (169279/1000000)⟩, ⟨369, true, (68397/500000)⟩, ⟨346, true, (132263/1000000)⟩, ⟨18, true, (264131/1000000)⟩, ⟨568, true, (127433/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 95, [40, 54, 46, 108, 109, 58, 81], ⟨168, true, (219619/1000000)⟩⟩, ⟨.polynomial 81, [46, 57, 25, 96, 41, 89, 72], ⟨79, true, (159203/1000000)⟩⟩, ⟨.polynomial 35, [16, 112, 105], ⟨25, true, (191249/500000)⟩⟩, ⟨.polynomial 82, [114, 11, 8], ⟨34, true, (344121/1000000)⟩⟩, ⟨.polynomial 36, [87, 115, 42], ⟨356, false, (388533/1000000)⟩⟩, ⟨.polynomial 38, [116, 20, 101], ⟨13, true, (175811/500000)⟩⟩, ⟨.polynomial 99, [116, 54, 7], ⟨58, true, (89641/200000)⟩⟩, ⟨.polynomial 83, [55, 5, 94], ⟨89, true, (19161/40000)⟩⟩]
def state48 : List Endpoint := [⟨89, true, (19161/40000)⟩, ⟨58, true, (89641/200000)⟩, ⟨13, true, (175811/500000)⟩, ⟨356, false, (388533/1000000)⟩, ⟨34, true, (344121/1000000)⟩, ⟨25, true, (191249/500000)⟩, ⟨79, true, (159203/1000000)⟩, ⟨168, true, (219619/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [115, 112, 28], ⟨235, true, (182429/500000)⟩⟩, ⟨.polynomial 42, [116, 31, 13], ⟨239, true, (37077/100000)⟩⟩, ⟨.polynomial 100, [114, 31, 17], ⟨258, true, (441811/1000000)⟩⟩, ⟨.polynomial 45, [114, 21, 99], ⟨259, true, (169469/500000)⟩⟩, ⟨.polynomial 46, [113, 33, 59], ⟨278, true, (185229/500000)⟩⟩, ⟨.polynomial 84, [15, 108, 22], ⟨349, true, (399571/1000000)⟩⟩, ⟨.polynomial 47, [31, 109, 102], ⟨359, true, (171229/500000)⟩⟩, ⟨.polynomial 85, [107, 24, 71], ⟨149, true, (154923/500000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (154923/500000)⟩, ⟨359, true, (171229/500000)⟩, ⟨349, true, (399571/1000000)⟩, ⟨278, true, (185229/500000)⟩, ⟨259, true, (169469/500000)⟩, ⟨258, true, (441811/1000000)⟩, ⟨239, true, (37077/100000)⟩, ⟨235, true, (182429/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨149, true, (154923/500000)⟩, ⟨359, true, (171229/500000)⟩, ⟨349, true, (399571/1000000)⟩, ⟨278, true, (185229/500000)⟩, ⟨259, true, (169469/500000)⟩, ⟨258, true, (441811/1000000)⟩, ⟨239, true, (37077/100000)⟩, ⟨235, true, (182429/500000)⟩, ⟨89, true, (19161/40000)⟩, ⟨58, true, (89641/200000)⟩, ⟨13, true, (175811/500000)⟩, ⟨356, false, (388533/1000000)⟩, ⟨34, true, (344121/1000000)⟩, ⟨25, true, (191249/500000)⟩, ⟨79, true, (159203/1000000)⟩, ⟨168, true, (219619/1000000)⟩, ⟨178, true, (1962/15625)⟩, ⟨347, true, (211929/1000000)⟩, ⟨47, true, (169279/1000000)⟩, ⟨369, true, (68397/500000)⟩, ⟨346, true, (132263/1000000)⟩, ⟨18, true, (264131/1000000)⟩, ⟨568, true, (127433/500000)⟩, ⟨46, true, (59429/500000)⟩, ⟨479, true, (47321/500000)⟩, ⟨279, true, (76469/500000)⟩, ⟨129, true, (24919/200000)⟩, ⟨248, true, (11609/100000)⟩, ⟨48, true, (147667/1000000)⟩, ⟨27, true, (98249/500000)⟩, ⟨16, true, (82811/500000)⟩, ⟨59, true, (138643/1000000)⟩, ⟨148, true, (139981/1000000)⟩, ⟨356, true, (89429/500000)⟩, ⟨268, true, (18789/200000)⟩, ⟨15, true, (144563/1000000)⟩, ⟨389, true, (397603/1000000)⟩, ⟨247, true, (2773/8000)⟩, ⟨245, true, (435793/1000000)⟩, ⟨56, true, (354603/1000000)⟩, ⟨38, true, (312471/1000000)⟩, ⟨289, true, (141413/200000)⟩, ⟨249, true, (141413/200000)⟩, ⟨35, true, (35711/50000)⟩, ⟨67, true, (168603/1000000)⟩, ⟨37, true, (81583/200000)⟩, ⟨17, true, (152507/1000000)⟩, ⟨457, true, (32211/250000)⟩, ⟨456, true, (249793/1000000)⟩, ⟨179, true, (30551/250000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 40, 45, 48, 49, 54, 55, 59, 60, 61, 65, 66, 67, 68, 69, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [16, 49, 71], ⟨189, true, (85193/250000)⟩⟩, ⟨.polynomial 96, [2, 54], ⟨589, true, (123089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 91, 25, 98, 42, 92, 84], ⟨368, true, (63243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 90, 97, 32, 46, 10], ⟨357, true, (78231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 91, 98, 33, 13, 9], ⟨578, true, (129049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 39, 97, 101, 51, 91, 21], ⟨167, true, (19661/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [73, 39, 45, 101, 71, 7], ⟨369, false, (5154/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [74, 3, 101, 52, 105, 20], ⟨27, true, (49237/250000)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (49237/250000)⟩, ⟨369, false, (5154/15625)⟩, ⟨167, true, (19661/125000)⟩, ⟨578, true, (129049/1000000)⟩, ⟨357, true, (78231/500000)⟩, ⟨368, true, (63243/500000)⟩, ⟨589, true, (123089/1000000)⟩, ⟨189, true, (85193/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [74, 88, 38, 103, 75, 43], ⟨56, false, (281241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 89, 39, 104, 37, 91, 41], ⟨468, true, (10831/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 90, 40, 105, 24, 89, 59], ⟨679, true, (10737/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 58, 105, 29, 104, 11, 85], ⟨179, true, (122227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 85, 56, 106, 40, 90, 2], ⟨478, true, (104569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 93, 63, 104, 55, 15, 13], ⟨469, true, (97101/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 94, 64, 105, 55, 50, 13], ⟨689, true, (101953/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [76, 63, 103, 104, 57, 19], ⟨269, true, (140983/1000000)⟩⟩]
def state51 : List Endpoint := [⟨269, true, (140983/1000000)⟩, ⟨689, true, (101953/250000)⟩, ⟨469, true, (97101/250000)⟩, ⟨478, true, (104569/1000000)⟩, ⟨179, true, (122227/1000000)⟩, ⟨679, true, (10737/100000)⟩, ⟨468, true, (10831/100000)⟩, ⟨56, false, (281241/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [76, 2, 0, 105, 43, 57], ⟨268, true, (23489/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 41, 42, 54, 107, 99, 53], ⟨378, true, (42759/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [76, 33, 1, 68, 55, 94, 5], ⟨467, true, (16211/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [76, 4, 3, 2, 57, 97, 96], ⟨456, true, (252937/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [77, 91, 45, 23, 58, 98, 97], ⟨457, true, (129473/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [74, 92, 100, 3, 31, 42, 114], ⟨17, true, (15399/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [75, 93, 101, 4, 28, 63], ⟨279, true, (30593/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 98, 99, 2, 35, 66, 33], ⟨37, true, (409243/1000000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (409243/1000000)⟩, ⟨279, true, (30593/200000)⟩, ⟨17, true, (15399/100000)⟩, ⟨457, true, (129473/1000000)⟩, ⟨456, true, (252937/1000000)⟩, ⟨467, true, (16211/100000)⟩, ⟨378, true, (42759/200000)⟩, ⟨268, true, (23489/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [76, 99, 100, 3, 47, 63, 54], ⟨67, true, (85171/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [77, 100, 101, 4, 45, 58, 105], ⟨367, true, (28603/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [77, 14, 50, 102, 54, 47, 34], ⟨78, true, (28859/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [78, 15, 51, 103, 17, 42, 12], ⟨678, true, (184653/1000000)⟩⟩, ⟨.polynomial 86, [27, 81], ⟨139, true, (110019/500000)⟩⟩, ⟨.polynomial 56, [3, 102], ⟨35, true, (357131/500000)⟩⟩, ⟨.polynomial 57, [115, 19], ⟨249, true, (35361/50000)⟩⟩, ⟨.polynomial 58, [116, 20], ⟨289, true, (35361/50000)⟩⟩]
def state53 : List Endpoint := [⟨289, true, (35361/50000)⟩, ⟨249, true, (35361/50000)⟩, ⟨35, true, (357131/500000)⟩, ⟨139, true, (110019/500000)⟩, ⟨678, true, (184653/1000000)⟩, ⟨78, true, (28859/125000)⟩, ⟨367, true, (28603/250000)⟩, ⟨67, true, (85171/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨289, true, (35361/50000)⟩, ⟨249, true, (35361/50000)⟩, ⟨35, true, (357131/500000)⟩, ⟨139, true, (110019/500000)⟩, ⟨678, true, (184653/1000000)⟩, ⟨78, true, (28859/125000)⟩, ⟨67, true, (85171/500000)⟩, ⟨37, true, (409243/1000000)⟩, ⟨279, true, (30593/200000)⟩, ⟨17, true, (15399/100000)⟩, ⟨457, true, (129473/1000000)⟩, ⟨456, true, (252937/1000000)⟩, ⟨467, true, (16211/100000)⟩, ⟨378, true, (42759/200000)⟩, ⟨268, true, (23489/250000)⟩, ⟨269, true, (140983/1000000)⟩, ⟨689, true, (101953/250000)⟩, ⟨478, true, (104569/1000000)⟩, ⟨179, true, (122227/1000000)⟩, ⟨679, true, (10737/100000)⟩, ⟨27, true, (49237/250000)⟩, ⟨369, false, (5154/15625)⟩, ⟨167, true, (19661/125000)⟩, ⟨578, true, (129049/1000000)⟩, ⟨357, true, (78231/500000)⟩, ⟨368, true, (63243/500000)⟩, ⟨589, true, (123089/1000000)⟩, ⟨235, true, (182429/500000)⟩, ⟨13, true, (175811/500000)⟩, ⟨356, false, (388533/1000000)⟩, ⟨79, true, (159203/1000000)⟩, ⟨178, true, (1962/15625)⟩, ⟨347, true, (211929/1000000)⟩, ⟨369, true, (68397/500000)⟩, ⟨568, true, (127433/500000)⟩, ⟨129, true, (24919/200000)⟩, ⟨248, true, (11609/100000)⟩, ⟨59, true, (138643/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 39, 42, 43, 46, 48, 49, 51, 54, 58, 59, 63, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [20, 82, 75], ⟨25, true, (95737/250000)⟩⟩, ⟨.polynomial 87, [85, 81, 15], ⟨28, true, (69989/250000)⟩⟩, ⟨.polynomial 60, [85, 82, 27], ⟨38, true, (156243/500000)⟩⟩, ⟨.polynomial 61, [85, 9, 64], ⟨56, true, (178171/500000)⟩⟩, ⟨.polynomial 89, [86, 9, 27], ⟨58, true, (452921/1000000)⟩⟩, ⟨.polynomial 90, [10, 35, 64], ⟨89, true, (19323/40000)⟩⟩, ⟨.polynomial 62, [85, 21, 39], ⟨239, true, (370777/1000000)⟩⟩, ⟨.polynomial 1, [84, 83, 18], ⟨245, true, (438937/1000000)⟩⟩]
def state54 : List Endpoint := [⟨245, true, (438937/1000000)⟩, ⟨239, true, (370777/1000000)⟩, ⟨89, true, (19323/40000)⟩, ⟨58, true, (452921/1000000)⟩, ⟨56, true, (178171/500000)⟩, ⟨38, true, (156243/500000)⟩, ⟨28, true, (69989/250000)⟩, ⟨25, true, (95737/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 63, [85, 81, 20], ⟨247, true, (34811/100000)⟩⟩, ⟨.polynomial 101, [85, 23, 43], ⟨258, true, (220911/500000)⟩⟩, ⟨.polynomial 64, [85, 18, 70], ⟨259, true, (67793/200000)⟩⟩, ⟨.polynomial 65, [35, 78, 71], ⟨359, true, (171231/500000)⟩⟩, ⟨.polynomial 66, [25, 79, 71], ⟨389, true, (79959/200000)⟩⟩, ⟨.polynomial 67, [23, 77, 76], ⟨145, true, (315473/1000000)⟩⟩, ⟨.polynomial 69, [77, 75, 36], ⟨156, true, (42911/125000)⟩⟩, ⟨.polynomial 97, [76, 75, 34], ⟨569, true, (29337/100000)⟩⟩]
def state55 : List Endpoint := [⟨569, true, (29337/100000)⟩, ⟨156, true, (42911/125000)⟩, ⟨145, true, (315473/1000000)⟩, ⟨389, true, (79959/200000)⟩, ⟨359, true, (171231/500000)⟩, ⟨259, true, (67793/200000)⟩, ⟨258, true, (220911/500000)⟩, ⟨247, true, (34811/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 70, [47, 34, 75], ⟨189, true, (68159/200000)⟩⟩, ⟨.polynomial 102, [103, 99, 16, 24, 72], ⟨27, true, (12361/62500)⟩⟩, ⟨.polynomial 3, [20, 99, 46, 55, 71], ⟨15, true, (29091/200000)⟩⟩, ⟨.polynomial 4, [104, 19, 17, 54, 65], ⟨29, true, (121633/1000000)⟩⟩, ⟨.polynomial 7, [97, 9, 21, 96, 69], ⟨269, true, (141007/1000000)⟩⟩, ⟨.polynomial 71, [98, 21, 57, 0, 69], ⟨268, true, (11747/125000)⟩⟩, ⟨.polynomial 10, [24, 90, 105, 91, 76], ⟨356, true, (35773/200000)⟩⟩, ⟨.polynomial 12, [59, 88, 24, 89, 72], ⟨489, true, (110967/1000000)⟩⟩]
def state56 : List Endpoint := [⟨489, true, (110967/1000000)⟩, ⟨356, true, (35773/200000)⟩, ⟨268, true, (11747/125000)⟩, ⟨269, true, (141007/1000000)⟩, ⟨29, true, (121633/1000000)⟩, ⟨15, true, (29091/200000)⟩, ⟨27, true, (12361/62500)⟩, ⟨189, true, (68159/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 13, [95, 90, 94, 10, 68], ⟨148, true, (28019/200000)⟩⟩, ⟨.polynomial 14, [27, 100, 107, 52, 82], ⟨357, true, (39117/250000)⟩⟩, ⟨.polynomial 103, [108, 16, 21, 101, 83], ⟨578, true, (64867/500000)⟩⟩, ⟨.polynomial 72, [29, 89, 8, 15, 70], ⟨59, true, (139019/1000000)⟩⟩, ⟨.polynomial 92, [111, 13, 24, 96, 57], ⟨16, true, (20933/125000)⟩⟩, ⟨.polynomial 16, [26, 95, 24, 99, 71], ⟨48, true, (148781/1000000)⟩⟩, ⟨.polynomial 17, [108, 6, 30, 100, 71], ⟨248, true, (29029/250000)⟩⟩, ⟨.polynomial 94, [11, 14, 112, 31, 82], ⟨129, true, (124663/1000000)⟩⟩]
def state57 : List Endpoint := [⟨129, true, (124663/1000000)⟩, ⟨248, true, (29029/250000)⟩, ⟨48, true, (148781/1000000)⟩, ⟨16, true, (20933/125000)⟩, ⟨59, true, (139019/1000000)⟩, ⟨578, true, (64867/500000)⟩, ⟨357, true, (39117/250000)⟩, ⟨148, true, (28019/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 19, [25, 91, 32, 99, 73], ⟨279, true, (38247/250000)⟩⟩, ⟨.polynomial 73, [34, 92, 0, 9, 78], ⟨479, true, (9467/100000)⟩⟩, ⟨.polynomial 74, [106, 114, 100, 117, 104, 30, 76], ⟨46, true, (29799/250000)⟩⟩, ⟨.polynomial 98, [51, 27, 61, 112, 19, 4, 83], ⟨568, true, (51373/200000)⟩⟩, ⟨.polynomial 75, [19, 119, 30, 104, 117, 61, 57], ⟨18, true, (33493/125000)⟩⟩, ⟨.polynomial 77, [6, 70, 13, 116, 38, 62, 82], ⟨346, true, (132321/1000000)⟩⟩, ⟨.polynomial 26, [21, 117, 38, 106, 6, 63, 84], ⟨369, true, (34209/250000)⟩⟩, ⟨.polynomial 31, [41, 103, 20, 71, 67, 49, 82], ⟨47, true, (170759/1000000)⟩⟩]
def state58 : List Endpoint := [⟨47, true, (170759/1000000)⟩, ⟨369, true, (34209/250000)⟩, ⟨346, true, (132321/1000000)⟩, ⟨18, true, (33493/125000)⟩, ⟨568, true, (51373/200000)⟩, ⟨46, true, (29799/250000)⟩, ⟨479, true, (9467/100000)⟩, ⟨279, true, (38247/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨47, true, (170759/1000000)⟩, ⟨369, true, (34209/250000)⟩, ⟨346, true, (132321/1000000)⟩, ⟨18, true, (33493/125000)⟩, ⟨568, true, (51373/200000)⟩, ⟨46, true, (29799/250000)⟩, ⟨479, true, (9467/100000)⟩, ⟨279, true, (38247/250000)⟩, ⟨129, true, (124663/1000000)⟩, ⟨248, true, (29029/250000)⟩, ⟨48, true, (148781/1000000)⟩, ⟨16, true, (20933/125000)⟩, ⟨59, true, (139019/1000000)⟩, ⟨578, true, (64867/500000)⟩, ⟨357, true, (39117/250000)⟩, ⟨148, true, (28019/200000)⟩, ⟨489, true, (110967/1000000)⟩, ⟨356, true, (35773/200000)⟩, ⟨268, true, (11747/125000)⟩, ⟨269, true, (141007/1000000)⟩, ⟨15, true, (29091/200000)⟩, ⟨27, true, (12361/62500)⟩, ⟨389, true, (79959/200000)⟩, ⟨247, true, (34811/100000)⟩, ⟨245, true, (438937/1000000)⟩, ⟨239, true, (370777/1000000)⟩, ⟨56, true, (178171/500000)⟩, ⟨38, true, (156243/500000)⟩, ⟨289, true, (35361/50000)⟩, ⟨249, true, (35361/50000)⟩, ⟨35, true, (357131/500000)⟩, ⟨139, true, (110019/500000)⟩, ⟨678, true, (184653/1000000)⟩, ⟨78, true, (28859/125000)⟩, ⟨67, true, (85171/500000)⟩, ⟨37, true, (409243/1000000)⟩, ⟨17, true, (15399/100000)⟩, ⟨457, true, (129473/1000000)⟩, ⟨456, true, (252937/1000000)⟩, ⟨689, true, (101953/250000)⟩, ⟨478, true, (104569/1000000)⟩, ⟨179, true, (122227/1000000)⟩, ⟨368, true, (63243/500000)⟩, ⟨13, true, (175811/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 27, 31, 32, 33, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 56, 57, 58, 65, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 78, [83, 6, 22, 23, 25, 40, 51], ⟨347, true, (26707/125000)⟩⟩, ⟨.polynomial 33, [10, 42, 17, 80, 29, 71, 55], ⟨178, true, (157/1250)⟩⟩, ⟨.polynomial 95, [45, 41, 33, 87, 88, 44, 61], ⟨168, true, (6931/31250)⟩⟩, ⟨.polynomial 81, [33, 44, 23, 76, 46, 69, 52], ⟨79, true, (159699/1000000)⟩⟩, ⟨.polynomial 35, [25, 91, 84], ⟨25, true, (11993/31250)⟩⟩, ⟨.polynomial 82, [93, 10, 7], ⟨34, true, (344517/1000000)⟩⟩, ⟨.polynomial 36, [67, 94, 32], ⟨356, false, (193397/500000)⟩⟩, ⟨.polynomial 38, [95, 18, 81], ⟨13, true, (44183/125000)⟩⟩]
def state59 : List Endpoint := [⟨13, true, (44183/125000)⟩, ⟨356, false, (193397/500000)⟩, ⟨34, true, (344517/1000000)⟩, ⟨25, true, (11993/31250)⟩, ⟨79, true, (159699/1000000)⟩, ⟨168, true, (6931/31250)⟩, ⟨178, true, (157/1250)⟩, ⟨347, true, (26707/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 99, [95, 41, 21], ⟨58, true, (226803/500000)⟩⟩, ⟨.polynomial 83, [42, 5, 74], ⟨89, true, (483571/1000000)⟩⟩, ⟨.polynomial 41, [94, 91, 27], ⟨235, true, (72973/200000)⟩⟩, ⟨.polynomial 42, [95, 30, 12], ⟨239, true, (370843/1000000)⟩⟩, ⟨.polynomial 100, [93, 30, 16], ⟨258, true, (443841/1000000)⟩⟩, ⟨.polynomial 45, [93, 20, 79], ⟨259, true, (84747/250000)⟩⟩, ⟨.polynomial 46, [92, 32, 46], ⟨278, true, (371629/1000000)⟩⟩, ⟨.polynomial 84, [14, 88, 21], ⟨349, true, (200663/500000)⟩⟩]
def state60 : List Endpoint := [⟨349, true, (200663/500000)⟩, ⟨278, true, (371629/1000000)⟩, ⟨259, true, (84747/250000)⟩, ⟨258, true, (443841/1000000)⟩, ⟨239, true, (370843/1000000)⟩, ⟨235, true, (72973/200000)⟩, ⟨89, true, (483571/1000000)⟩, ⟨58, true, (226803/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [30, 89, 82], ⟨359, true, (85617/250000)⟩⟩, ⟨.polynomial 85, [87, 23, 58], ⟨149, true, (309897/1000000)⟩⟩, ⟨.polynomial 49, [16, 59, 83], ⟨189, true, (340827/1000000)⟩⟩, ⟨.polynomial 96, [2, 66], ⟨589, true, (123093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 102, 25, 109, 47, 103, 96], ⟨368, true, (126489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 101, 108, 42, 51, 10], ⟨357, true, (156469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [85, 102, 109, 43, 13, 9], ⟨578, true, (65063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 41, 108, 112, 59, 102, 21], ⟨167, true, (157589/1000000)⟩⟩]
def state61 : List Endpoint := [⟨167, true, (157589/1000000)⟩, ⟨578, true, (65063/500000)⟩, ⟨357, true, (156469/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨589, true, (123093/1000000)⟩, ⟨189, true, (340827/1000000)⟩, ⟨149, true, (309897/1000000)⟩, ⟨359, true, (85617/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [85, 41, 50, 112, 83, 7], ⟨369, false, (20513/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [86, 3, 112, 60, 116, 20], ⟨27, true, (198181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [86, 100, 37, 114, 87, 46], ⟨56, false, (140587/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 101, 38, 115, 37, 103, 42], ⟨468, true, (21699/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 102, 39, 116, 24, 101, 69], ⟨679, true, (13431/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 66, 116, 29, 115, 11, 97], ⟨179, true, (122233/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 97, 64, 117, 40, 102, 2], ⟨478, true, (104787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 105, 75, 115, 60, 15, 13], ⟨469, true, (194413/500000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (194413/500000)⟩, ⟨478, true, (104787/1000000)⟩, ⟨179, true, (122233/1000000)⟩, ⟨679, true, (13431/125000)⟩, ⟨468, true, (21699/200000)⟩, ⟨56, false, (140587/250000)⟩, ⟨27, true, (198181/1000000)⟩, ⟨369, false, (20513/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 106, 76, 116, 60, 54, 13], ⟨689, true, (408327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 71, 114, 115, 62, 19], ⟨269, true, (14101/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [88, 2, 0, 116, 43, 62], ⟨268, true, (4699/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 41, 42, 58, 118, 111, 57], ⟨378, true, (107593/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [88, 33, 1, 80, 59, 106, 5], ⟨467, true, (20401/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [88, 4, 3, 2, 61, 109, 108], ⟨456, true, (15913/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [89, 103, 45, 23, 62, 110, 109], ⟨457, true, (129807/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [86, 104, 112, 3, 31, 42, 125], ⟨17, true, (19349/125000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (19349/125000)⟩, ⟨457, true, (129807/1000000)⟩, ⟨456, true, (15913/62500)⟩, ⟨467, true, (20401/125000)⟩, ⟨378, true, (107593/500000)⟩, ⟨268, true, (4699/50000)⟩, ⟨269, true, (14101/100000)⟩, ⟨689, true, (408327/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨17, true, (19349/125000)⟩, ⟨457, true, (129807/1000000)⟩, ⟨456, true, (15913/62500)⟩, ⟨467, true, (20401/125000)⟩, ⟨378, true, (107593/500000)⟩, ⟨268, true, (4699/50000)⟩, ⟨269, true, (14101/100000)⟩, ⟨689, true, (408327/1000000)⟩, ⟨478, true, (104787/1000000)⟩, ⟨179, true, (122233/1000000)⟩, ⟨679, true, (13431/125000)⟩, ⟨468, true, (21699/200000)⟩, ⟨27, true, (198181/1000000)⟩, ⟨369, false, (20513/62500)⟩, ⟨167, true, (157589/1000000)⟩, ⟨578, true, (65063/500000)⟩, ⟨357, true, (156469/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨589, true, (123093/1000000)⟩, ⟨189, true, (340827/1000000)⟩, ⟨239, true, (370843/1000000)⟩, ⟨235, true, (72973/200000)⟩, ⟨89, true, (483571/1000000)⟩, ⟨13, true, (44183/125000)⟩, ⟨356, false, (193397/500000)⟩, ⟨34, true, (344517/1000000)⟩, ⟨79, true, (159699/1000000)⟩, ⟨168, true, (6931/31250)⟩, ⟨178, true, (157/1250)⟩, ⟨347, true, (26707/125000)⟩, ⟨369, true, (34209/250000)⟩, ⟨346, true, (132321/1000000)⟩, ⟨18, true, (33493/125000)⟩, ⟨568, true, (51373/200000)⟩, ⟨46, true, (29799/250000)⟩, ⟨479, true, (9467/100000)⟩, ⟨129, true, (124663/1000000)⟩, ⟨248, true, (29029/250000)⟩, ⟨48, true, (148781/1000000)⟩, ⟨16, true, (20933/125000)⟩, ⟨59, true, (139019/1000000)⟩, ⟨356, true, (35773/200000)⟩, ⟨56, true, (178171/500000)⟩, ⟨289, true, (35361/50000)⟩, ⟨35, true, (357131/500000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 57, 66, 68, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 65, 73, 4, 20, 43], ⟨279, true, (152997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 70, 71, 2, 26, 45, 24], ⟨37, true, (51241/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 71, 72, 3, 36, 44, 41], ⟨67, true, (42827/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [50, 72, 73, 4, 34, 44, 77], ⟨367, true, (114423/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [50, 13, 39, 74, 42, 36, 26], ⟨78, true, (46627/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 14, 40, 75, 16, 32, 12], ⟨678, true, (185279/1000000)⟩⟩, ⟨.polynomial 86, [25, 54], ⟨139, true, (220073/1000000)⟩⟩, ⟨.polynomial 56, [3, 74], ⟨35, true, (714273/1000000)⟩⟩]
def state64 : List Endpoint := [⟨35, true, (714273/1000000)⟩, ⟨139, true, (220073/1000000)⟩, ⟨678, true, (185279/1000000)⟩, ⟨78, true, (46627/200000)⟩, ⟨367, true, (114423/1000000)⟩, ⟨67, true, (42827/250000)⟩, ⟨37, true, (51241/125000)⟩, ⟨279, true, (152997/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 57, [86, 18], ⟨249, true, (353649/500000)⟩⟩, ⟨.polynomial 58, [87, 19], ⟨289, true, (353649/500000)⟩⟩, ⟨.polynomial 0, [22, 97, 90], ⟨25, true, (384181/1000000)⟩⟩, ⟨.polynomial 87, [100, 96, 16], ⟨28, true, (13999/50000)⟩⟩, ⟨.polynomial 60, [100, 97, 29], ⟨38, true, (312489/1000000)⟩⟩, ⟨.polynomial 61, [100, 10, 80], ⟨56, true, (89327/250000)⟩⟩, ⟨.polynomial 89, [101, 9, 29], ⟨58, true, (456261/1000000)⟩⟩, ⟨.polynomial 90, [10, 41, 80], ⟨89, true, (242917/500000)⟩⟩]
def state65 : List Endpoint := [⟨89, true, (242917/500000)⟩, ⟨58, true, (456261/1000000)⟩, ⟨56, true, (89327/250000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨28, true, (13999/50000)⟩, ⟨25, true, (384181/1000000)⟩, ⟨289, true, (353649/500000)⟩, ⟨249, true, (353649/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [100, 22, 46], ⟨239, true, (185423/500000)⟩⟩, ⟨.polynomial 1, [99, 98, 19], ⟨245, true, (13769/31250)⟩⟩, ⟨.polynomial 63, [100, 96, 21], ⟨247, true, (43651/125000)⟩⟩, ⟨.polynomial 101, [100, 24, 52], ⟨258, true, (88769/200000)⟩⟩, ⟨.polynomial 64, [100, 19, 86], ⟨259, true, (338997/1000000)⟩⟩, ⟨.polynomial 65, [37, 94, 87], ⟨359, true, (342469/1000000)⟩⟩, ⟨.polynomial 66, [26, 95, 87], ⟨389, true, (200593/500000)⟩⟩, ⟨.polynomial 67, [24, 93, 92], ⟨145, true, (315807/1000000)⟩⟩]
def state66 : List Endpoint := [⟨145, true, (315807/1000000)⟩, ⟨389, true, (200593/500000)⟩, ⟨359, true, (342469/1000000)⟩, ⟨259, true, (338997/1000000)⟩, ⟨258, true, (88769/200000)⟩, ⟨247, true, (43651/125000)⟩, ⟨245, true, (13769/31250)⟩, ⟨239, true, (185423/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [93, 91, 38], ⟨156, true, (343589/1000000)⟩⟩, ⟨.polynomial 97, [92, 91, 35], ⟨569, true, (36681/125000)⟩⟩, ⟨.polynomial 70, [54, 35, 91], ⟨189, true, (340833/1000000)⟩⟩, ⟨.polynomial 102, [118, 114, 16, 25, 89], ⟨27, true, (99347/500000)⟩⟩, ⟨.polynomial 3, [20, 114, 51, 68, 88], ⟨15, true, (145947/1000000)⟩⟩, ⟨.polynomial 4, [119, 19, 17, 65, 82], ⟨29, true, (30417/250000)⟩⟩, ⟨.polynomial 7, [112, 9, 21, 111, 86], ⟨269, true, (70511/500000)⟩⟩, ⟨.polynomial 71, [113, 21, 68, 0, 86], ⟨268, true, (9399/100000)⟩⟩]
def state67 : List Endpoint := [⟨268, true, (9399/100000)⟩, ⟨269, true, (70511/500000)⟩, ⟨29, true, (30417/250000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨27, true, (99347/500000)⟩, ⟨189, true, (340833/1000000)⟩, ⟨569, true, (36681/125000)⟩, ⟨156, true, (343589/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨268, true, (9399/100000)⟩, ⟨269, true, (70511/500000)⟩, ⟨29, true, (30417/250000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨27, true, (99347/500000)⟩, ⟨189, true, (340833/1000000)⟩, ⟨569, true, (36681/125000)⟩, ⟨156, true, (343589/1000000)⟩, ⟨145, true, (315807/1000000)⟩, ⟨389, true, (200593/500000)⟩, ⟨359, true, (342469/1000000)⟩, ⟨258, true, (88769/200000)⟩, ⟨247, true, (43651/125000)⟩, ⟨245, true, (13769/31250)⟩, ⟨239, true, (185423/500000)⟩, ⟨89, true, (242917/500000)⟩, ⟨58, true, (456261/1000000)⟩, ⟨56, true, (89327/250000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨25, true, (384181/1000000)⟩, ⟨289, true, (353649/500000)⟩, ⟨249, true, (353649/500000)⟩, ⟨35, true, (714273/1000000)⟩, ⟨139, true, (220073/1000000)⟩, ⟨678, true, (185279/1000000)⟩, ⟨78, true, (46627/200000)⟩, ⟨67, true, (42827/250000)⟩, ⟨37, true, (51241/125000)⟩, ⟨17, true, (19349/125000)⟩, ⟨457, true, (129807/1000000)⟩, ⟨456, true, (15913/62500)⟩, ⟨689, true, (408327/1000000)⟩, ⟨478, true, (104787/1000000)⟩, ⟨179, true, (122233/1000000)⟩, ⟨468, true, (21699/200000)⟩, ⟨369, false, (20513/62500)⟩, ⟨368, true, (126489/1000000)⟩, ⟨589, true, (123093/1000000)⟩, ⟨235, true, (72973/200000)⟩, ⟨13, true, (44183/125000)⟩, ⟨356, false, (193397/500000)⟩, ⟨347, true, (26707/125000)⟩, ⟨369, true, (34209/250000)⟩, ⟨248, true, (29029/250000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 39, 40, 41, 43, 45, 49, 50, 53, 55, 56, 61, 62, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 10, [22, 73, 87, 74, 60], ⟨356, true, (89433/500000)⟩⟩, ⟨.polynomial 12, [44, 71, 22, 72, 56], ⟨489, true, (110981/1000000)⟩⟩, ⟨.polynomial 13, [78, 73, 77, 10, 52], ⟨148, true, (28031/200000)⟩⟩, ⟨.polynomial 14, [25, 82, 89, 41, 66], ⟨357, true, (156471/1000000)⟩⟩, ⟨.polynomial 103, [90, 15, 20, 83, 67], ⟨578, true, (8157/62500)⟩⟩, ⟨.polynomial 72, [27, 72, 8, 15, 54], ⟨59, true, (139223/1000000)⟩⟩, ⟨.polynomial 92, [93, 13, 23, 79, 46], ⟨16, true, (84261/500000)⟩⟩, ⟨.polynomial 16, [25, 78, 23, 82, 55], ⟨48, true, (149431/1000000)⟩⟩]
def state68 : List Endpoint := [⟨48, true, (149431/1000000)⟩, ⟨16, true, (84261/500000)⟩, ⟨59, true, (139223/1000000)⟩, ⟨578, true, (8157/62500)⟩, ⟨357, true, (156471/1000000)⟩, ⟨148, true, (28031/200000)⟩, ⟨489, true, (110981/1000000)⟩, ⟨356, true, (89433/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 17, [90, 6, 28, 83, 55], ⟨248, true, (116129/1000000)⟩⟩, ⟨.polynomial 94, [11, 14, 94, 29, 66], ⟨129, true, (124691/1000000)⟩⟩, ⟨.polynomial 19, [24, 74, 30, 82, 57], ⟨279, true, (153009/1000000)⟩⟩, ⟨.polynomial 73, [32, 75, 0, 9, 62], ⟨479, true, (23671/250000)⟩⟩, ⟨.polynomial 98, [43, 25, 49, 93, 18, 3, 66], ⟨568, true, (257919/1000000)⟩⟩, ⟨.polynomial 104, [47, 32, 97, 26, 5, 93, 66], ⟨46, true, (59819/500000)⟩⟩, ⟨.polynomial 75, [19, 101, 29, 87, 99, 50, 49], ⟨18, true, (270083/1000000)⟩⟩, ⟨.polynomial 77, [6, 57, 13, 98, 36, 51, 66], ⟨346, true, (16543/125000)⟩⟩]
def state69 : List Endpoint := [⟨346, true, (16543/125000)⟩, ⟨18, true, (270083/1000000)⟩, ⟨46, true, (59819/500000)⟩, ⟨568, true, (257919/1000000)⟩, ⟨479, true, (23671/250000)⟩, ⟨279, true, (153009/1000000)⟩, ⟨129, true, (124691/1000000)⟩, ⟨248, true, (116129/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 26, [21, 99, 36, 89, 6, 52, 68], ⟨369, true, (68427/500000)⟩⟩, ⟨.polynomial 31, [39, 86, 20, 58, 56, 46, 66], ⟨47, true, (171613/1000000)⟩⟩, ⟨.polynomial 78, [100, 6, 27, 30, 32, 50, 69], ⟨347, true, (6713/31250)⟩⟩, ⟨.polynomial 33, [10, 52, 17, 97, 39, 88, 73], ⟨178, true, (7851/62500)⟩⟩, ⟨.polynomial 95, [59, 51, 43, 104, 105, 56, 79], ⟨168, true, (8919/40000)⟩⟩, ⟨.polynomial 81, [43, 54, 24, 93, 60, 86, 70], ⟨79, true, (31993/200000)⟩⟩, ⟨.polynomial 34, [110, 8, 103], ⟨24, true, (152819/500000)⟩⟩, ⟨.polynomial 35, [27, 109, 102], ⟨25, true, (192347/500000)⟩⟩]
def state70 : List Endpoint := [⟨25, true, (192347/500000)⟩, ⟨24, true, (152819/500000)⟩, ⟨79, true, (31993/200000)⟩, ⟨168, true, (8919/40000)⟩, ⟨178, true, (7851/62500)⟩, ⟨347, true, (6713/31250)⟩, ⟨47, true, (171613/1000000)⟩, ⟨369, true, (68427/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 82, [111, 10, 8], ⟨34, true, (172491/500000)⟩⟩, ⟨.polynomial 36, [86, 112, 42], ⟨356, false, (96457/250000)⟩⟩, ⟨.polynomial 38, [113, 19, 99], ⟨13, true, (177261/500000)⟩⟩, ⟨.polynomial 99, [113, 52, 22], ⟨58, true, (456647/1000000)⟩⟩, ⟨.polynomial 83, [53, 6, 92], ⟨89, true, (4861/10000)⟩⟩, ⟨.polynomial 41, [112, 109, 28], ⟨235, true, (182433/500000)⟩⟩, ⟨.polynomial 42, [113, 31, 13], ⟨239, true, (92719/250000)⟩⟩, ⟨.polynomial 100, [111, 31, 18], ⟨258, true, (444909/1000000)⟩⟩]
def state71 : List Endpoint := [⟨258, true, (444909/1000000)⟩, ⟨239, true, (92719/250000)⟩, ⟨235, true, (182433/500000)⟩, ⟨89, true, (4861/10000)⟩, ⟨58, true, (456647/1000000)⟩, ⟨13, true, (177261/500000)⟩, ⟨356, false, (96457/250000)⟩, ⟨34, true, (172491/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 45, [111, 21, 97], ⟨259, true, (339009/1000000)⟩⟩, ⟨.polynomial 46, [110, 33, 57], ⟨278, true, (372269/1000000)⟩⟩, ⟨.polynomial 84, [15, 106, 22], ⟨349, true, (161/400)⟩⟩, ⟨.polynomial 47, [31, 107, 100], ⟨359, true, (342471/1000000)⟩⟩, ⟨.polynomial 85, [105, 24, 69], ⟨149, true, (309917/1000000)⟩⟩, ⟨.polynomial 49, [17, 70, 101], ⟨189, true, (340849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [101, 117, 124, 42, 10, 6], ⟨578, true, (65361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [101, 39, 123, 127, 67, 117, 19], ⟨167, true, (631/4000)⟩⟩]
def state72 : List Endpoint := [⟨167, true, (631/4000)⟩, ⟨578, true, (65361/500000)⟩, ⟨189, true, (340849/1000000)⟩, ⟨149, true, (309917/1000000)⟩, ⟨359, true, (342471/1000000)⟩, ⟨349, true, (161/400)⟩, ⟨278, true, (372269/1000000)⟩, ⟨259, true, (339009/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨167, true, (631/4000)⟩, ⟨578, true, (65361/500000)⟩, ⟨189, true, (340849/1000000)⟩, ⟨149, true, (309917/1000000)⟩, ⟨359, true, (342471/1000000)⟩, ⟨349, true, (161/400)⟩, ⟨278, true, (372269/1000000)⟩, ⟨259, true, (339009/1000000)⟩, ⟨239, true, (92719/250000)⟩, ⟨235, true, (182433/500000)⟩, ⟨89, true, (4861/10000)⟩, ⟨13, true, (177261/500000)⟩, ⟨356, false, (96457/250000)⟩, ⟨34, true, (172491/500000)⟩, ⟨25, true, (192347/500000)⟩, ⟨24, true, (152819/500000)⟩, ⟨79, true, (31993/200000)⟩, ⟨168, true, (8919/40000)⟩, ⟨178, true, (7851/62500)⟩, ⟨347, true, (6713/31250)⟩, ⟨47, true, (171613/1000000)⟩, ⟨369, true, (68427/500000)⟩, ⟨346, true, (16543/125000)⟩, ⟨18, true, (270083/1000000)⟩, ⟨46, true, (59819/500000)⟩, ⟨568, true, (257919/1000000)⟩, ⟨479, true, (23671/250000)⟩, ⟨279, true, (153009/1000000)⟩, ⟨129, true, (124691/1000000)⟩, ⟨248, true, (116129/1000000)⟩, ⟨48, true, (149431/1000000)⟩, ⟨16, true, (84261/500000)⟩, ⟨59, true, (139223/1000000)⟩, ⟨357, true, (156471/1000000)⟩, ⟨148, true, (28031/200000)⟩, ⟨356, true, (89433/500000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨389, true, (200593/500000)⟩, ⟨247, true, (43651/125000)⟩, ⟨245, true, (13769/31250)⟩, ⟨56, true, (89327/250000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨289, true, (353649/500000)⟩, ⟨249, true, (353649/500000)⟩, ⟨35, true, (714273/1000000)⟩, ⟨67, true, (42827/250000)⟩, ⟨37, true, (51241/125000)⟩, ⟨457, true, (129807/1000000)⟩, ⟨456, true, (15913/62500)⟩, ⟨179, true, (122233/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 49, 52, 53, 57, 58, 60, 61, 62, 66, 67, 69, 70, 73, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [68, 35, 40, 94, 66, 4], ⟨369, false, (327293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [69, 34, 94, 47, 97, 15], ⟨27, true, (39789/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [69, 82, 33, 96, 70, 38], ⟨56, false, (281137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 83, 34, 97, 33, 85, 37], ⟨468, true, (54301/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 84, 35, 98, 20, 83, 53], ⟨679, true, (107489/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 52, 98, 25, 97, 8, 79], ⟨179, true, (30559/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 79, 51, 99, 36, 84, 2], ⟨478, true, (52457/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 87, 58, 97, 50, 12, 10], ⟨469, true, (77819/200000)⟩⟩]
def state73 : List Endpoint := [⟨469, true, (77819/200000)⟩, ⟨478, true, (52457/500000)⟩, ⟨179, true, (30559/250000)⟩, ⟨679, true, (107489/1000000)⟩, ⟨468, true, (54301/500000)⟩, ⟨56, false, (281137/500000)⟩, ⟨27, true, (39789/200000)⟩, ⟨369, false, (327293/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 88, 59, 98, 50, 45, 10], ⟨689, true, (408643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [71, 57, 96, 97, 24, 23], ⟨26, true, (23261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 58, 97, 98, 53, 17], ⟨269, true, (141023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [72, 3, 0, 99, 40, 53], ⟨268, true, (11749/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 38, 39, 50, 101, 94, 49], ⟨378, true, (216127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [72, 30, 1, 64, 51, 89, 6], ⟨467, true, (10243/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 5, 3, 2, 53, 92, 91], ⟨456, true, (127757/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 86, 42, 21, 54, 93, 92], ⟨457, true, (25997/200000)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (25997/200000)⟩, ⟨456, true, (127757/500000)⟩, ⟨467, true, (10243/62500)⟩, ⟨378, true, (216127/1000000)⟩, ⟨268, true, (11749/125000)⟩, ⟨269, true, (141023/1000000)⟩, ⟨26, true, (23261/250000)⟩, ⟨689, true, (408643/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [70, 87, 95, 3, 27, 39, 108], ⟨17, true, (77623/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [71, 88, 96, 4, 25, 59], ⟨279, true, (153013/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 93, 94, 2, 31, 62, 29], ⟨37, true, (410461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 94, 95, 3, 43, 59, 50], ⟨67, true, (172003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [73, 95, 96, 4, 42, 55, 100], ⟨367, true, (114427/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 15, 47, 97, 51, 44, 31], ⟨78, true, (14651/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 16, 48, 98, 18, 39, 13], ⟨678, true, (185631/1000000)⟩⟩, ⟨.polynomial 86, [25, 77], ⟨139, true, (27511/125000)⟩⟩]
def state75 : List Endpoint := [⟨139, true, (27511/125000)⟩, ⟨678, true, (185631/1000000)⟩, ⟨78, true, (14651/62500)⟩, ⟨367, true, (114427/1000000)⟩, ⟨67, true, (172003/1000000)⟩, ⟨37, true, (410461/1000000)⟩, ⟨279, true, (153013/1000000)⟩, ⟨17, true, (77623/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨139, true, (27511/125000)⟩, ⟨678, true, (185631/1000000)⟩, ⟨78, true, (14651/62500)⟩, ⟨367, true, (114427/1000000)⟩, ⟨67, true, (172003/1000000)⟩, ⟨37, true, (410461/1000000)⟩, ⟨279, true, (153013/1000000)⟩, ⟨17, true, (77623/500000)⟩, ⟨457, true, (25997/200000)⟩, ⟨456, true, (127757/500000)⟩, ⟨467, true, (10243/62500)⟩, ⟨378, true, (216127/1000000)⟩, ⟨268, true, (11749/125000)⟩, ⟨269, true, (141023/1000000)⟩, ⟨26, true, (23261/250000)⟩, ⟨689, true, (408643/1000000)⟩, ⟨478, true, (52457/500000)⟩, ⟨179, true, (30559/250000)⟩, ⟨679, true, (107489/1000000)⟩, ⟨468, true, (54301/500000)⟩, ⟨27, true, (39789/200000)⟩, ⟨369, false, (327293/1000000)⟩, ⟨167, true, (631/4000)⟩, ⟨578, true, (65361/500000)⟩, ⟨359, true, (342471/1000000)⟩, ⟨235, true, (182433/500000)⟩, ⟨13, true, (177261/500000)⟩, ⟨356, false, (96457/250000)⟩, ⟨79, true, (31993/200000)⟩, ⟨178, true, (7851/62500)⟩, ⟨347, true, (6713/31250)⟩, ⟨369, true, (68427/500000)⟩, ⟨46, true, (59819/500000)⟩, ⟨568, true, (257919/1000000)⟩, ⟨129, true, (124691/1000000)⟩, ⟨248, true, (116129/1000000)⟩, ⟨59, true, (139223/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 28, 33, 35, 36, 40, 42, 43, 45, 48, 49, 52, 53, 56, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 56, [3, 61], ⟨35, true, (714277/1000000)⟩⟩, ⟨.polynomial 57, [73, 19], ⟨249, true, (707339/1000000)⟩⟩, ⟨.polynomial 58, [74, 20], ⟨289, true, (707339/1000000)⟩⟩, ⟨.polynomial 105, [17, 35, 79], ⟨24, true, (152841/500000)⟩⟩, ⟨.polynomial 0, [24, 85, 78], ⟨25, true, (76989/200000)⟩⟩, ⟨.polynomial 87, [19, 84, 17], ⟨28, true, (70009/250000)⟩⟩, ⟨.polynomial 61, [87, 10, 67], ⟨56, true, (358003/1000000)⟩⟩, ⟨.polynomial 89, [88, 9, 30], ⟨58, true, (229069/500000)⟩⟩]
def state76 : List Endpoint := [⟨58, true, (229069/500000)⟩, ⟨56, true, (358003/1000000)⟩, ⟨28, true, (70009/250000)⟩, ⟨25, true, (76989/200000)⟩, ⟨24, true, (152841/500000)⟩, ⟨289, true, (707339/1000000)⟩, ⟨249, true, (707339/1000000)⟩, ⟨35, true, (714277/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 90, [10, 36, 67], ⟨89, true, (487381/1000000)⟩⟩, ⟨.polynomial 62, [87, 22, 40], ⟨239, true, (370877/1000000)⟩⟩, ⟨.polynomial 1, [86, 85, 19], ⟨245, true, (220757/500000)⟩⟩, ⟨.polynomial 63, [87, 83, 21], ⟨247, true, (5467/15625)⟩⟩, ⟨.polynomial 101, [87, 24, 45], ⟨258, true, (444911/1000000)⟩⟩, ⟨.polynomial 64, [87, 19, 73], ⟨259, true, (339013/1000000)⟩⟩, ⟨.polynomial 66, [25, 81, 73], ⟨389, true, (402127/1000000)⟩⟩, ⟨.polynomial 67, [23, 79, 78], ⟨145, true, (63197/200000)⟩⟩]
def state77 : List Endpoint := [⟨145, true, (63197/200000)⟩, ⟨389, true, (402127/1000000)⟩, ⟨259, true, (339013/1000000)⟩, ⟨258, true, (444911/1000000)⟩, ⟨247, true, (5467/15625)⟩, ⟨245, true, (220757/500000)⟩, ⟨239, true, (370877/1000000)⟩, ⟨89, true, (487381/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 69, [79, 77, 38], ⟨156, true, (11/32)⟩⟩, ⟨.polynomial 70, [46, 34, 76], ⟨189, true, (85213/250000)⟩⟩, ⟨.polynomial 102, [102, 99, 13, 23, 74], ⟨27, true, (99657/500000)⟩⟩, ⟨.polynomial 3, [18, 99, 45, 55, 73], ⟨15, true, (9139/62500)⟩⟩, ⟨.polynomial 106, [16, 95, 15, 96, 70], ⟨26, true, (23271/250000)⟩⟩, ⟨.polynomial 4, [104, 18, 15, 55, 68], ⟨29, true, (121691/1000000)⟩⟩, ⟨.polynomial 7, [98, 8, 20, 97, 72], ⟨269, true, (14103/100000)⟩⟩, ⟨.polynomial 71, [99, 20, 58, 0, 72], ⟨268, true, (46999/500000)⟩⟩]
def state78 : List Endpoint := [⟨268, true, (46999/500000)⟩, ⟨269, true, (14103/100000)⟩, ⟨29, true, (121691/1000000)⟩, ⟨26, true, (23271/250000)⟩, ⟨15, true, (9139/62500)⟩, ⟨27, true, (99657/500000)⟩, ⟨189, true, (85213/250000)⟩, ⟨156, true, (11/32)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 10, [23, 92, 106, 93, 79], ⟨356, true, (178867/1000000)⟩⟩, ⟨.polynomial 12, [60, 90, 23, 91, 75], ⟨489, true, (110989/1000000)⟩⟩, ⟨.polynomial 13, [97, 92, 96, 10, 71], ⟨148, true, (35047/250000)⟩⟩, ⟨.polynomial 14, [26, 101, 108, 52, 85], ⟨357, true, (19559/125000)⟩⟩, ⟨.polynomial 103, [109, 15, 20, 102, 86], ⟨578, true, (130939/1000000)⟩⟩, ⟨.polynomial 72, [28, 91, 9, 53, 73], ⟨59, true, (139337/1000000)⟩⟩, ⟨.polynomial 92, [112, 13, 23, 98, 57], ⟨16, true, (3383/20000)⟩⟩, ⟨.polynomial 16, [68, 97, 23, 101, 74], ⟨48, true, (37449/250000)⟩⟩]
def state79 : List Endpoint := [⟨48, true, (37449/250000)⟩, ⟨16, true, (3383/20000)⟩, ⟨59, true, (139337/1000000)⟩, ⟨578, true, (130939/1000000)⟩, ⟨357, true, (19559/125000)⟩, ⟨148, true, (35047/250000)⟩, ⟨489, true, (110989/1000000)⟩, ⟨356, true, (178867/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 17, [109, 6, 29, 102, 74], ⟨248, true, (14517/125000)⟩⟩, ⟨.polynomial 94, [11, 15, 113, 30, 85], ⟨129, true, (124707/1000000)⟩⟩, ⟨.polynomial 19, [24, 93, 31, 101, 76], ⟨279, true, (153019/1000000)⟩⟩, ⟨.polynomial 73, [33, 94, 0, 9, 81], ⟨479, true, (94691/1000000)⟩⟩, ⟨.polynomial 104, [55, 31, 115, 25, 4, 111, 84], ⟨46, true, (59969/500000)⟩⟩, ⟨.polynomial 75, [19, 119, 28, 105, 117, 75, 58], ⟨18, true, (271283/1000000)⟩⟩, ⟨.polynomial 77, [5, 69, 12, 116, 36, 76, 84], ⟨346, true, (66177/500000)⟩⟩, ⟨.polynomial 26, [21, 117, 36, 107, 5, 77, 86], ⟨369, true, (136863/1000000)⟩⟩]
def state80 : List Endpoint := [⟨369, true, (136863/1000000)⟩, ⟨346, true, (66177/500000)⟩, ⟨18, true, (271283/1000000)⟩, ⟨46, true, (59969/500000)⟩, ⟨479, true, (94691/1000000)⟩, ⟨279, true, (153019/1000000)⟩, ⟨129, true, (124707/1000000)⟩, ⟨248, true, (14517/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨369, true, (136863/1000000)⟩, ⟨346, true, (66177/500000)⟩, ⟨18, true, (271283/1000000)⟩, ⟨46, true, (59969/500000)⟩, ⟨479, true, (94691/1000000)⟩, ⟨279, true, (153019/1000000)⟩, ⟨129, true, (124707/1000000)⟩, ⟨248, true, (14517/125000)⟩, ⟨48, true, (37449/250000)⟩, ⟨16, true, (3383/20000)⟩, ⟨59, true, (139337/1000000)⟩, ⟨578, true, (130939/1000000)⟩, ⟨357, true, (19559/125000)⟩, ⟨148, true, (35047/250000)⟩, ⟨489, true, (110989/1000000)⟩, ⟨356, true, (178867/1000000)⟩, ⟨268, true, (46999/500000)⟩, ⟨269, true, (14103/100000)⟩, ⟨26, true, (23271/250000)⟩, ⟨15, true, (9139/62500)⟩, ⟨27, true, (99657/500000)⟩, ⟨389, true, (402127/1000000)⟩, ⟨259, true, (339013/1000000)⟩, ⟨247, true, (5467/15625)⟩, ⟨245, true, (220757/500000)⟩, ⟨239, true, (370877/1000000)⟩, ⟨56, true, (358003/1000000)⟩, ⟨289, true, (707339/1000000)⟩, ⟨249, true, (707339/1000000)⟩, ⟨35, true, (714277/1000000)⟩, ⟨139, true, (27511/125000)⟩, ⟨678, true, (185631/1000000)⟩, ⟨78, true, (14651/62500)⟩, ⟨67, true, (172003/1000000)⟩, ⟨37, true, (410461/1000000)⟩, ⟨17, true, (77623/500000)⟩, ⟨457, true, (25997/200000)⟩, ⟨456, true, (127757/500000)⟩, ⟨689, true, (408643/1000000)⟩, ⟨478, true, (52457/500000)⟩, ⟨179, true, (30559/250000)⟩, ⟨468, true, (54301/500000)⟩, ⟨13, true, (177261/500000)⟩, ⟨347, true, (6713/31250)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 28, 29, 30, 33, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 49, 55, 56, 57, 59, 66, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 31, [29, 71, 19, 43, 42, 36, 51], ⟨47, true, (86063/500000)⟩⟩, ⟨.polynomial 78, [84, 5, 22, 24, 26, 40, 54], ⟨347, true, (215563/1000000)⟩⟩, ⟨.polynomial 33, [9, 42, 16, 81, 29, 73, 58], ⟨178, true, (15703/125000)⟩⟩, ⟨.polynomial 95, [45, 41, 33, 88, 89, 48, 64], ⟨168, true, (13979/62500)⟩⟩, ⟨.polynomial 107, [28, 42, 76, 20, 26, 45, 60], ⟨568, true, (258541/1000000)⟩⟩, ⟨.polynomial 81, [34, 45, 24, 79, 47, 72, 56], ⟨79, true, (160117/1000000)⟩⟩, ⟨.polynomial 34, [24, 9, 88], ⟨24, true, (153011/500000)⟩⟩, ⟨.polynomial 35, [27, 94, 87], ⟨25, true, (192657/500000)⟩⟩]
def state81 : List Endpoint := [⟨25, true, (192657/500000)⟩, ⟨24, true, (153011/500000)⟩, ⟨79, true, (160117/1000000)⟩, ⟨568, true, (258541/1000000)⟩, ⟨168, true, (13979/62500)⟩, ⟨178, true, (15703/125000)⟩, ⟨347, true, (215563/1000000)⟩, ⟨47, true, (86063/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 82, [96, 11, 9], ⟨34, true, (86323/250000)⟩⟩, ⟨.polynomial 36, [72, 97, 35], ⟨356, false, (385133/1000000)⟩⟩, ⟨.polynomial 38, [98, 19, 85], ⟨13, true, (7103/20000)⟩⟩, ⟨.polynomial 99, [98, 43, 22], ⟨58, true, (91671/200000)⟩⟩, ⟨.polynomial 83, [44, 6, 78], ⟨89, true, (487533/1000000)⟩⟩, ⟨.polynomial 41, [97, 94, 28], ⟨235, true, (364867/1000000)⟩⟩, ⟨.polynomial 42, [98, 31, 14], ⟨239, true, (370893/1000000)⟩⟩, ⟨.polynomial 100, [96, 31, 10], ⟨258, true, (445539/1000000)⟩⟩]
def state82 : List Endpoint := [⟨258, true, (445539/1000000)⟩, ⟨239, true, (370893/1000000)⟩, ⟨235, true, (364867/1000000)⟩, ⟨89, true, (487533/1000000)⟩, ⟨58, true, (91671/200000)⟩, ⟨13, true, (7103/20000)⟩, ⟨356, false, (385133/1000000)⟩, ⟨34, true, (86323/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 46, [94, 32, 47], ⟨278, true, (372629/1000000)⟩⟩, ⟨.polynomial 84, [15, 91, 21], ⟨349, true, (201627/500000)⟩⟩, ⟨.polynomial 47, [30, 92, 85], ⟨359, true, (42809/125000)⟩⟩, ⟨.polynomial 85, [90, 23, 59], ⟨149, true, (309927/1000000)⟩⟩, ⟨.polynomial 49, [17, 60, 86], ⟨189, true, (17043/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [86, 101, 108, 41, 9, 5], ⟨578, true, (131061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 38, 107, 40, 57, 101, 19], ⟨167, true, (157841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [86, 35, 110, 57, 113, 15], ⟨27, true, (39899/200000)⟩⟩]
def state83 : List Endpoint := [⟨27, true, (39899/200000)⟩, ⟨167, true, (157841/1000000)⟩, ⟨578, true, (131061/1000000)⟩, ⟨189, true, (17043/50000)⟩, ⟨149, true, (309927/1000000)⟩, ⟨359, true, (42809/125000)⟩, ⟨349, true, (201627/500000)⟩, ⟨278, true, (372629/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [86, 99, 33, 112, 87, 43], ⟨56, false, (70279/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 100, 34, 113, 33, 101, 38], ⟨468, true, (54331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 101, 35, 114, 20, 100, 66], ⟨679, true, (13439/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 63, 114, 26, 113, 7, 96], ⟨179, true, (122237/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 96, 61, 115, 36, 101, 2], ⟨478, true, (20997/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 104, 75, 113, 57, 11, 9], ⟨469, true, (77853/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 105, 76, 114, 57, 51, 9], ⟨689, true, (408853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [88, 68, 112, 113, 24, 23], ⟨26, true, (4659/50000)⟩⟩]
def state84 : List Endpoint := [⟨26, true, (4659/50000)⟩, ⟨689, true, (408853/1000000)⟩, ⟨469, true, (77853/200000)⟩, ⟨478, true, (20997/200000)⟩, ⟨179, true, (122237/1000000)⟩, ⟨679, true, (13439/125000)⟩, ⟨468, true, (54331/500000)⟩, ⟨56, false, (70279/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨26, true, (4659/50000)⟩, ⟨689, true, (408853/1000000)⟩, ⟨469, true, (77853/200000)⟩, ⟨478, true, (20997/200000)⟩, ⟨179, true, (122237/1000000)⟩, ⟨679, true, (13439/125000)⟩, ⟨468, true, (54331/500000)⟩, ⟨27, true, (39899/200000)⟩, ⟨167, true, (157841/1000000)⟩, ⟨578, true, (131061/1000000)⟩, ⟨189, true, (17043/50000)⟩, ⟨359, true, (42809/125000)⟩, ⟨278, true, (372629/1000000)⟩, ⟨239, true, (370893/1000000)⟩, ⟨235, true, (364867/1000000)⟩, ⟨89, true, (487533/1000000)⟩, ⟨13, true, (7103/20000)⟩, ⟨356, false, (385133/1000000)⟩, ⟨34, true, (86323/250000)⟩, ⟨168, true, (13979/62500)⟩, ⟨178, true, (15703/125000)⟩, ⟨347, true, (215563/1000000)⟩, ⟨369, true, (136863/1000000)⟩, ⟨346, true, (66177/500000)⟩, ⟨18, true, (271283/1000000)⟩, ⟨46, true, (59969/500000)⟩, ⟨479, true, (94691/1000000)⟩, ⟨279, true, (153019/1000000)⟩, ⟨129, true, (124707/1000000)⟩, ⟨248, true, (14517/125000)⟩, ⟨48, true, (37449/250000)⟩, ⟨16, true, (3383/20000)⟩, ⟨59, true, (139337/1000000)⟩, ⟨357, true, (19559/125000)⟩, ⟨356, true, (178867/1000000)⟩, ⟨269, true, (14103/100000)⟩, ⟨389, true, (402127/1000000)⟩, ⟨247, true, (5467/15625)⟩, ⟨245, true, (220757/500000)⟩, ⟨56, true, (358003/1000000)⟩, ⟨289, true, (707339/1000000)⟩, ⟨35, true, (714277/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 17, 18, 19, 21, 22, 23, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 47, 49, 53, 55, 56, 58, 59, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [54, 2, 35, 78, 29, 40], ⟨268, true, (93999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 27, 28, 38, 80, 73, 37], ⟨378, true, (27093/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [54, 21, 1, 46, 39, 69, 5], ⟨467, true, (20537/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 4, 38, 2, 41, 72, 71], ⟨456, true, (256021/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 66, 31, 16, 42, 73, 72], ⟨457, true, (130081/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [52, 67, 75, 3, 21, 29, 87], ⟨17, true, (31101/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [53, 68, 76, 4, 19, 46], ⟨279, true, (153021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 73, 74, 2, 25, 48, 23], ⟨37, true, (102699/250000)⟩⟩]
def state85 : List Endpoint := [⟨37, true, (102699/250000)⟩, ⟨279, true, (153021/1000000)⟩, ⟨17, true, (31101/200000)⟩, ⟨457, true, (130081/1000000)⟩, ⟨456, true, (256021/1000000)⟩, ⟨467, true, (20537/125000)⟩, ⟨378, true, (27093/125000)⟩, ⟨268, true, (93999/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 74, 75, 3, 33, 47, 39], ⟨67, true, (172457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [55, 75, 76, 4, 32, 43, 80], ⟨367, true, (114429/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 14, 36, 77, 40, 34, 25], ⟨78, true, (117569/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [56, 15, 37, 78, 17, 30, 12], ⟨678, true, (92919/500000)⟩⟩, ⟨.polynomial 86, [22, 59], ⟨139, true, (44019/200000)⟩⟩, ⟨.polynomial 56, [3, 77], ⟨35, true, (714279/1000000)⟩⟩, ⟨.polynomial 57, [88, 19], ⟨249, true, (353681/500000)⟩⟩, ⟨.polynomial 58, [89, 20], ⟨289, true, (353681/500000)⟩⟩]
def state86 : List Endpoint := [⟨289, true, (353681/500000)⟩, ⟨249, true, (353681/500000)⟩, ⟨35, true, (714279/1000000)⟩, ⟨139, true, (44019/200000)⟩, ⟨678, true, (92919/500000)⟩, ⟨78, true, (117569/500000)⟩, ⟨367, true, (114429/1000000)⟩, ⟨67, true, (172457/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 105, [16, 41, 94], ⟨24, true, (153059/500000)⟩⟩, ⟨.polynomial 0, [24, 100, 93], ⟨25, true, (77099/200000)⟩⟩, ⟨.polynomial 87, [18, 99, 17], ⟨28, true, (280179/1000000)⟩⟩, ⟨.polynomial 61, [102, 10, 83], ⟨56, true, (358457/1000000)⟩⟩, ⟨.polynomial 89, [103, 9, 29], ⟨58, true, (459199/1000000)⟩⟩, ⟨.polynomial 1, [99, 98, 17], ⟨245, true, (442021/1000000)⟩⟩, ⟨.polynomial 63, [100, 96, 19], ⟨247, true, (43787/125000)⟩⟩, ⟨.polynomial 64, [99, 16, 86], ⟨259, true, (339021/1000000)⟩⟩]
def state87 : List Endpoint := [⟨259, true, (339021/1000000)⟩, ⟨247, true, (43787/125000)⟩, ⟨245, true, (442021/1000000)⟩, ⟨58, true, (459199/1000000)⟩, ⟨56, true, (358457/1000000)⟩, ⟨28, true, (280179/1000000)⟩, ⟨25, true, (77099/200000)⟩, ⟨24, true, (153059/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 66, [22, 94, 86], ⟨389, true, (50343/125000)⟩⟩, ⟨.polynomial 67, [20, 92, 91], ⟨145, true, (316081/1000000)⟩⟩, ⟨.polynomial 69, [92, 90, 34], ⟨156, true, (343841/1000000)⟩⟩, ⟨.polynomial 70, [47, 31, 89], ⟨189, true, (340861/1000000)⟩⟩, ⟨.polynomial 102, [114, 111, 10, 20, 88], ⟨27, true, (99869/500000)⟩⟩, ⟨.polynomial 3, [15, 111, 45, 61, 87], ⟨15, true, (73193/500000)⟩⟩, ⟨.polynomial 106, [13, 107, 12, 108, 85], ⟨26, true, (93217/1000000)⟩⟩, ⟨.polynomial 4, [116, 15, 12, 59, 83], ⟨29, true, (3043/25000)⟩⟩]
def state88 : List Endpoint := [⟨29, true, (3043/25000)⟩, ⟨26, true, (93217/1000000)⟩, ⟨15, true, (73193/500000)⟩, ⟨27, true, (99869/500000)⟩, ⟨189, true, (340861/1000000)⟩, ⟨156, true, (343841/1000000)⟩, ⟨145, true, (316081/1000000)⟩, ⟨389, true, (50343/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨29, true, (3043/25000)⟩, ⟨26, true, (93217/1000000)⟩, ⟨15, true, (73193/500000)⟩, ⟨27, true, (99869/500000)⟩, ⟨189, true, (340861/1000000)⟩, ⟨156, true, (343841/1000000)⟩, ⟨145, true, (316081/1000000)⟩, ⟨389, true, (50343/125000)⟩, ⟨259, true, (339021/1000000)⟩, ⟨247, true, (43787/125000)⟩, ⟨245, true, (442021/1000000)⟩, ⟨58, true, (459199/1000000)⟩, ⟨56, true, (358457/1000000)⟩, ⟨25, true, (77099/200000)⟩, ⟨289, true, (353681/500000)⟩, ⟨249, true, (353681/500000)⟩, ⟨35, true, (714279/1000000)⟩, ⟨139, true, (44019/200000)⟩, ⟨678, true, (92919/500000)⟩, ⟨67, true, (172457/1000000)⟩, ⟨17, true, (31101/200000)⟩, ⟨457, true, (130081/1000000)⟩, ⟨456, true, (256021/1000000)⟩, ⟨689, true, (408853/1000000)⟩, ⟨179, true, (122237/1000000)⟩, ⟨468, true, (54331/500000)⟩, ⟨359, true, (42809/125000)⟩, ⟨239, true, (370893/1000000)⟩, ⟨235, true, (364867/1000000)⟩, ⟨13, true, (7103/20000)⟩, ⟨356, false, (385133/1000000)⟩, ⟨347, true, (215563/1000000)⟩, ⟨369, true, (136863/1000000)⟩, ⟨248, true, (14517/125000)⟩, ⟨357, true, (19559/125000)⟩, ⟨356, true, (178867/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (134358767167/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 23, 26, 27, 28, 33, 36, 38, 43, 45, 46, 48, 49, 53, 54, 61, 65, 66, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 7, [71, 8, 15, 70, 48], ⟨269, true, (70517/500000)⟩⟩, ⟨.polynomial 71, [72, 15, 34, 0, 48], ⟨268, true, (47001/500000)⟩⟩, ⟨.polynomial 12, [35, 63, 17, 64, 50], ⟨489, true, (110993/1000000)⟩⟩, ⟨.polynomial 13, [69, 65, 68, 9, 46], ⟨148, true, (28041/200000)⟩⟩, ⟨.polynomial 92, [81, 9, 16, 68, 34], ⟨16, true, (169587/1000000)⟩⟩, ⟨.polynomial 16, [41, 67, 16, 70, 46], ⟨48, true, (75001/500000)⟩⟩, ⟨.polynomial 17, [78, 3, 20, 71, 46], ⟨248, true, (5807/50000)⟩⟩, ⟨.polynomial 94, [7, 11, 82, 21, 56], ⟨129, true, (62361/500000)⟩⟩]
def state89 : List Endpoint := [⟨129, true, (62361/500000)⟩, ⟨248, true, (5807/50000)⟩, ⟨48, true, (75001/500000)⟩, ⟨16, true, (169587/1000000)⟩, ⟨148, true, (28041/200000)⟩, ⟨489, true, (110993/1000000)⟩, ⟨268, true, (47001/500000)⟩, ⟨269, true, (70517/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 19, [35, 63, 22, 71, 48], ⟨279, true, (2391/15625)⟩⟩, ⟨.polynomial 73, [24, 64, 0, 6, 53], ⟨479, true, (18939/200000)⟩⟩, ⟨.polynomial 104, [35, 23, 84, 20, 4, 80, 56], ⟨46, true, (120123/1000000)⟩⟩, ⟨.polynomial 77, [4, 43, 8, 84, 26, 48, 55], ⟨346, true, (3309/25000)⟩⟩, ⟨.polynomial 26, [16, 85, 26, 76, 4, 49, 57], ⟨369, true, (136869/1000000)⟩⟩, ⟨.polynomial 31, [29, 73, 15, 44, 42, 34, 55], ⟨47, true, (172437/1000000)⟩⟩, ⟨.polynomial 33, [7, 38, 11, 82, 28, 74, 61], ⟨178, true, (31407/250000)⟩⟩, ⟨.polynomial 95, [44, 38, 32, 89, 90, 52, 66], ⟨168, true, (224083/1000000)⟩⟩]
def state90 : List Endpoint := [⟨168, true, (224083/1000000)⟩, ⟨178, true, (31407/250000)⟩, ⟨47, true, (172437/1000000)⟩, ⟨369, true, (136869/1000000)⟩, ⟨346, true, (3309/25000)⟩, ⟨46, true, (120123/1000000)⟩, ⟨479, true, (18939/200000)⟩, ⟨279, true, (2391/15625)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 81, [32, 40, 18, 79, 45, 72, 58], ⟨79, true, (80103/500000)⟩⟩, ⟨.polynomial 34, [18, 6, 88], ⟨24, true, (15317/50000)⟩⟩, ⟨.polynomial 35, [21, 94, 87], ⟨25, true, (192869/500000)⟩⟩, ⟨.polynomial 36, [72, 96, 31], ⟨356, false, (384679/1000000)⟩⟩, ⟨.polynomial 42, [93, 19, 7], ⟨239, true, (370903/1000000)⟩⟩, ⟨.polynomial 46, [88, 19, 39], ⟨278, true, (9321/25000)⟩⟩, ⟨.polynomial 85, [82, 12, 46], ⟨149, true, (77483/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 21, 97, 24, 43, 91, 8], ⟨167, true, (157893/1000000)⟩⟩]
def state91 : List Endpoint := [⟨167, true, (157893/1000000)⟩, ⟨149, true, (77483/250000)⟩, ⟨278, true, (9321/25000)⟩, ⟨239, true, (370903/1000000)⟩, ⟨356, false, (384679/1000000)⟩, ⟨25, true, (192869/500000)⟩, ⟨24, true, (15317/50000)⟩, ⟨79, true, (80103/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨167, true, (157893/1000000)⟩, ⟨149, true, (77483/250000)⟩, ⟨278, true, (9321/25000)⟩, ⟨239, true, (370903/1000000)⟩, ⟨356, false, (384679/1000000)⟩, ⟨25, true, (192869/500000)⟩, ⟨24, true, (15317/50000)⟩, ⟨79, true, (80103/500000)⟩, ⟨168, true, (224083/1000000)⟩, ⟨178, true, (31407/250000)⟩, ⟨47, true, (172437/1000000)⟩, ⟨346, true, (3309/25000)⟩, ⟨46, true, (120123/1000000)⟩, ⟨479, true, (18939/200000)⟩, ⟨279, true, (2391/15625)⟩, ⟨129, true, (62361/500000)⟩, ⟨248, true, (5807/50000)⟩, ⟨48, true, (75001/500000)⟩, ⟨16, true, (169587/1000000)⟩, ⟨148, true, (28041/200000)⟩, ⟨268, true, (47001/500000)⟩, ⟨15, true, (73193/500000)⟩, ⟨389, true, (50343/125000)⟩, ⟨247, true, (43787/125000)⟩, ⟨245, true, (442021/1000000)⟩, ⟨56, true, (358457/1000000)⟩, ⟨289, true, (353681/500000)⟩, ⟨67, true, (172457/1000000)⟩, ⟨457, true, (130081/1000000)⟩, ⟨456, true, (256021/1000000)⟩, ⟨179, true, (122237/1000000)⟩, ⟨359, true, (42809/125000)⟩, ⟨235, true, (364867/1000000)⟩, ⟨357, true, (19559/125000)⟩, ⟨356, true, (178867/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨126, true, (128687/1000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 31, 33, 34, 36, 38, 43, 45, 46, 48, 50, 52, 58, 59, 60, 61, 62, 63, 64, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [46, 57, 18, 68, 47, 21], ⟨56, false, (17569/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 58, 19, 69, 18, 59, 20], ⟨468, true, (21739/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 59, 20, 70, 9, 58, 32], ⟨679, true, (53763/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [48, 31, 70, 13, 69, 4, 54], ⟨179, true, (61119/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 54, 31, 71, 21, 59, 2], ⟨478, true, (4201/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [48, 34, 66, 67, 11, 10], ⟨26, true, (583/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [48, 19, 20, 29, 69, 64, 28], ⟨378, true, (43427/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [48, 15, 27, 44, 30, 60, 2], ⟨467, true, (164543/1000000)⟩⟩]
def state92 : List Endpoint := [⟨467, true, (164543/1000000)⟩, ⟨378, true, (43427/200000)⟩, ⟨26, true, (583/6250)⟩, ⟨478, true, (4201/40000)⟩, ⟨179, true, (61119/500000)⟩, ⟨679, true, (53763/500000)⟩, ⟨468, true, (21739/200000)⟩, ⟨56, false, (17569/31250)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [48, 56, 22, 10, 32, 63, 62], ⟨457, true, (26027/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 57, 65, 2, 12, 35], ⟨279, true, (76513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 62, 63, 1, 22, 35, 28], ⟨67, true, (86377/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 63, 64, 2, 22, 45, 68], ⟨367, true, (11443/100000)⟩⟩, ⟨.polynomial 56, [0, 62], ⟨35, true, (17857/25000)⟩⟩, ⟨.polynomial 57, [72, 10], ⟨249, true, (44211/62500)⟩⟩, ⟨.polynomial 58, [73, 11], ⟨289, true, (44211/62500)⟩⟩, ⟨.polynomial 87, [9, 80, 35], ⟨28, true, (140141/500000)⟩⟩]
def state93 : List Endpoint := [⟨28, true, (140141/500000)⟩, ⟨289, true, (44211/62500)⟩, ⟨249, true, (44211/62500)⟩, ⟨35, true, (17857/25000)⟩, ⟨367, true, (11443/100000)⟩, ⟨67, true, (86377/500000)⟩, ⟨279, true, (76513/500000)⟩, ⟨457, true, (26027/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨28, true, (140141/500000)⟩, ⟨289, true, (44211/62500)⟩, ⟨249, true, (44211/62500)⟩, ⟨35, true, (17857/25000)⟩, ⟨67, true, (86377/500000)⟩, ⟨279, true, (76513/500000)⟩, ⟨457, true, (26027/200000)⟩, ⟨467, true, (164543/1000000)⟩, ⟨179, true, (61119/500000)⟩, ⟨679, true, (53763/500000)⟩, ⟨167, true, (157893/1000000)⟩, ⟨239, true, (370903/1000000)⟩, ⟨356, false, (384679/1000000)⟩, ⟨178, true, (31407/250000)⟩, ⟨129, true, (62361/500000)⟩, ⟨248, true, (5807/50000)⟩, ⟨359, true, (42809/125000)⟩, ⟨235, true, (364867/1000000)⟩, ⟨357, true, (19559/125000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (430050345153/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 5, 6, 7, 8, 12, 13, 16, 19, 20, 25, 31, 32, 47, 48, 49, 51, 52, 55, 56, 57, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 61, [44, 4, 28], ⟨56, true, (179377/500000)⟩⟩, ⟨.polynomial 63, [41, 38, 8], ⟨247, true, (350543/1000000)⟩⟩, ⟨.polynomial 64, [40, 7, 29], ⟨259, true, (169513/500000)⟩⟩, ⟨.polynomial 67, [9, 34, 33], ⟨145, true, (63227/200000)⟩⟩, ⟨.polynomial 69, [34, 32, 14], ⟨156, true, (343893/1000000)⟩⟩, ⟨.polynomial 97, [33, 32, 14], ⟨569, true, (146763/500000)⟩⟩, ⟨.polynomial 70, [19, 14, 32], ⟨189, true, (170433/500000)⟩⟩, ⟨.polynomial 4, [53, 8, 7, 21, 30], ⟨29, true, (60871/500000)⟩⟩]
def state94 : List Endpoint := [⟨29, true, (60871/500000)⟩, ⟨189, true, (170433/500000)⟩, ⟨569, true, (146763/500000)⟩, ⟨156, true, (343893/1000000)⟩, ⟨145, true, (63227/200000)⟩, ⟨259, true, (169513/500000)⟩, ⟨247, true, (350543/1000000)⟩, ⟨56, true, (179377/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 7, [48, 5, 10, 47, 32], ⟨269, true, (35259/250000)⟩⟩, ⟨.polynomial 12, [24, 41, 11, 42, 33], ⟨489, true, (22199/200000)⟩⟩, ⟨.polynomial 92, [55, 5, 9, 45, 22], ⟨16, true, (169871/1000000)⟩⟩, ⟨.polynomial 94, [3, 4, 54, 12, 36], ⟨129, true, (124733/1000000)⟩⟩, ⟨.polynomial 19, [23, 38, 13, 46, 33], ⟨279, true, (38257/250000)⟩⟩, ⟨.polynomial 73, [15, 39, 0, 3, 35], ⟨479, true, (94697/1000000)⟩⟩, ⟨.polynomial 26, [7, 55, 15, 49, 2, 34, 37], ⟨369, true, (136873/1000000)⟩⟩, ⟨.polynomial 38, [60, 4, 50], ⟨13, true, (355871/1000000)⟩⟩]
def state95 : List Endpoint := [⟨13, true, (355871/1000000)⟩, ⟨369, true, (136873/1000000)⟩, ⟨479, true, (94697/1000000)⟩, ⟨279, true, (38257/250000)⟩, ⟨129, true, (124733/1000000)⟩, ⟨16, true, (169871/1000000)⟩, ⟨489, true, (22199/200000)⟩, ⟨269, true, (35259/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨13, true, (355871/1000000)⟩, ⟨369, true, (136873/1000000)⟩, ⟨479, true, (94697/1000000)⟩, ⟨279, true, (38257/250000)⟩, ⟨269, true, (35259/250000)⟩, ⟨569, true, (146763/500000)⟩, ⟨145, true, (63227/200000)⟩, ⟨247, true, (350543/1000000)⟩, ⟨56, true, (179377/500000)⟩, ⟨289, true, (44211/62500)⟩, ⟨249, true, (44211/62500)⟩, ⟨35, true, (17857/25000)⟩, ⟨179, true, (61119/500000)⟩, ⟨359, true, (42809/125000)⟩, ⟨235, true, (364867/1000000)⟩, ⟨357, true, (19559/125000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 7, 10, 12, 14, 15, 17, 18, 19, 24, 32, 33, 34, 35, 43, 44, 45, 47, 51, 52, 53, 54, 57, 58, 59, 61, 62, 63] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 42, [25, 4, 1], ⟨239, true, (370909/1000000)⟩⟩, ⟨.polynomial 45, [25, 4, 18], ⟨259, true, (84757/250000)⟩⟩, ⟨.polynomial 85, [22, 4, 14], ⟨149, true, (61987/200000)⟩⟩, ⟨.polynomial 108, [9], ⟨134, false, (136773/200000)⟩⟩]
def state96 : List Endpoint := [⟨134, false, (136773/200000)⟩, ⟨149, true, (61987/200000)⟩, ⟨259, true, (84757/250000)⟩, ⟨239, true, (370909/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-312489/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-17857/25000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-355871/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-364867/1000000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-370909/1000000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-44211/62500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-84757/250000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((136773/200000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-42809/125000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-61987/200000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-146763/500000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-19559/125000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-179377/500000),[])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-94697/1000000),[])]
def factor25 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-350543/1000000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor35 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-44211/62500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (312489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((312489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (17857/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((17857/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (355871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((355871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (364867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((364867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (370909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((370909/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (44211/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((44211/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (84757/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((84757/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (136773/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((136773/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (42809/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((42809/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (61987/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((61987/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨569, true, (146763/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((146763/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (19559/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((19559/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (179377/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((179377/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (94697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((94697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (350543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((350543/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (44211/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((44211/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((133541/1000000),(435599/1000000)), ((31737/250000),(452803/1000000)), ((313501/500000),(164283/200000)), ((120851/250000),(754833/1000000)), ((600513/1000000),(164283/200000)), ((70907/125000),(216531/250000)), ((305553/1000000),(571129/1000000)), ((153749/1000000),(77091/200000)), ((961057/2000000),(165481/250000)), ((150961/250000),(817309/1000000)), ((43213/50000),1), ((234073/1000000),(252751/500000)), ((31737/250000),(47723/100000)), ((83577/100000),1)]

def box0 : Box := [((130949/1000000),(443471/1000000)), ((125993/1000000),(465227/1000000)), ((152191/250000),(104517/125000)), ((436937/1000000),(192931/250000)), ((227047/500000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((961057/2000000),(689373/1000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((10581/50000),(53897/100000)), ((125993/1000000),(248497/500000)), ((4039/5000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(130949/1000000)⟩, ⟨1,1,true,(125993/1000000)⟩, ⟨2,11,true,(10581/50000)⟩, ⟨3,2,true,(152191/250000)⟩, ⟨4,0,false,(443471/1000000)⟩, ⟨5,12,true,(125993/1000000)⟩, ⟨6,1,false,(471269/1000000)⟩, ⟨7,1,false,(465227/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((130949/1000000),(443471/1000000)), ((125993/1000000),(465227/1000000)), ((152191/250000),(20849/25000)), ((28083/62500),(76561/100000)), ((116243/250000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((961057/2000000),(689373/1000000)), ((566371/1000000),(434859/500000)), ((836557/1000000),1), ((10581/50000),(8344/15625)), ((125993/1000000),(248497/500000)), ((202337/250000),1)]
def cutGroup1 : List Cut := [⟨8,10,true,(833369/1000000)⟩, ⟨8,13,true,(202337/250000)⟩, ⟨9,4,true,(116243/250000)⟩, ⟨10,2,false,(20849/25000)⟩, ⟨10,3,true,(28083/62500)⟩, ⟨10,10,true,(836557/1000000)⟩, ⟨10,11,false,(8344/15625)⟩, ⟨11,3,false,(76561/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((130949/1000000),(443471/1000000)), ((125993/1000000),(465227/1000000)), ((152191/250000),(20849/25000)), ((28083/62500),(76561/100000)), ((243101/500000),(104517/125000)), ((55667/100000),(869041/1000000)), ((267881/1000000),(58337/100000)), ((9351/62500),(209173/500000)), ((961057/2000000),(33969/50000)), ((566371/1000000),(869041/1000000)), ((836557/1000000),1), ((10581/50000),(8344/15625)), ((125993/1000000),(61371/125000)), ((406807/500000),1)]
def cutGroup2 : List Cut := [⟨12,12,false,(15427/31250)⟩, ⟨13,13,true,(406807/500000)⟩, ⟨14,5,false,(869041/1000000)⟩, ⟨15,12,false,(61371/125000)⟩, ⟨16,6,false,(58337/100000)⟩, ⟨17,9,false,(869041/1000000)⟩, ⟨18,4,true,(243101/500000)⟩, ⟨18,8,false,(33969/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((130949/1000000),(443471/1000000)), ((125993/1000000),(465227/1000000)), ((152191/250000),(20849/25000)), ((28083/62500),(76561/100000)), ((29823/50000),(104517/125000)), ((55667/100000),(869041/1000000)), ((58809/200000),(58337/100000)), ((150863/1000000),(402699/1000000)), ((961057/2000000),(33969/50000)), ((291671/500000),(41263/50000)), ((836557/1000000),1), ((10581/50000),(8344/15625)), ((125993/1000000),(61371/125000)), ((406807/500000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(58809/200000)⟩, ⟨20,4,true,(591077/1000000)⟩, ⟨21,9,true,(576743/1000000)⟩, ⟨22,7,false,(402699/1000000)⟩, ⟨23,7,true,(150863/1000000)⟩, ⟨24,9,false,(41263/50000)⟩, ⟨25,9,true,(291671/500000)⟩, ⟨26,4,true,(29823/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((65681/500000),(443471/1000000)), ((125993/1000000),(465227/1000000)), ((152191/250000),(832127/1000000)), ((28083/62500),(76561/100000)), ((29823/50000),(832127/1000000)), ((55667/100000),(868297/1000000)), ((58809/200000),(58337/100000)), ((150863/1000000),(402699/1000000)), ((961057/2000000),(169581/250000)), ((291671/500000),(41263/50000)), ((836557/1000000),1), ((10581/50000),(263951/500000)), ((63099/500000),(61371/125000)), ((406807/500000),1)]
def cutGroup4 : List Cut := [⟨26,8,false,(169581/250000)⟩, ⟨27,4,false,(20849/25000)⟩, ⟨28,0,true,(65681/500000)⟩, ⟨29,2,false,(832127/1000000)⟩, ⟨29,11,false,(263951/500000)⟩, ⟨30,4,false,(832127/1000000)⟩, ⟨31,5,false,(868297/1000000)⟩, ⟨32,12,true,(63099/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((131741/1000000),(440633/1000000)), ((126263/1000000),(465227/1000000)), ((620373/1000000),(832127/1000000)), ((28083/62500),(76561/100000)), ((29823/50000),(832127/1000000)), ((559503/1000000),(868297/1000000)), ((58809/200000),(58337/100000)), ((150863/1000000),(402699/1000000)), ((961057/2000000),(169581/250000)), ((291671/500000),(41263/50000)), ((836557/1000000),1), ((22831/100000),(263951/500000)), ((126263/1000000),(61371/125000)), ((406807/500000),1)]
def cutGroup5 : List Cut := [⟨33,1,true,(63099/500000)⟩, ⟨34,5,true,(559503/1000000)⟩, ⟨0,0,true,(131741/1000000)⟩, ⟨1,1,true,(126263/1000000)⟩, ⟨2,11,true,(22831/100000)⟩, ⟨3,2,true,(620373/1000000)⟩, ⟨4,0,false,(440633/1000000)⟩, ⟨5,12,true,(126263/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((131741/1000000),(440633/1000000)), ((126263/1000000),(230609/500000)), ((620373/1000000),(826913/1000000)), ((473287/1000000),(759967/1000000)), ((29823/50000),(832127/1000000)), ((559503/1000000),(868297/1000000)), ((58809/200000),(58337/100000)), ((150863/1000000),(402699/1000000)), ((961057/2000000),(169581/250000)), ((291671/500000),(41263/50000)), ((213763/250000),1), ((22831/100000),(520633/1000000)), ((126263/1000000),(97931/200000)), ((827221/1000000),1)]
def cutGroup6 : List Cut := [⟨7,1,false,(230609/500000)⟩, ⟨10,2,false,(826913/1000000)⟩, ⟨10,3,true,(473287/1000000)⟩, ⟨10,10,true,(213763/250000)⟩, ⟨10,11,false,(520633/1000000)⟩, ⟨11,3,false,(759967/1000000)⟩, ⟨12,12,false,(97931/200000)⟩, ⟨13,13,true,(827221/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((131741/1000000),(440633/1000000)), ((126263/1000000),(459603/1000000)), ((620373/1000000),(826913/1000000)), ((473287/1000000),(759967/1000000)), ((29823/50000),(832127/1000000)), ((559503/1000000),(868247/1000000)), ((75929/250000),(14403/25000)), ((150863/1000000),(402699/1000000)), ((961057/2000000),(334961/500000)), ((118949/200000),(41263/50000)), ((213763/250000),1), ((22831/100000),(520633/1000000)), ((126263/1000000),(121613/250000)), ((827221/1000000),1)]
def cutGroup7 : List Cut := [⟨14,5,false,(868247/1000000)⟩, ⟨15,12,false,(121613/250000)⟩, ⟨16,6,false,(14403/25000)⟩, ⟨18,8,false,(84343/125000)⟩, ⟨19,1,false,(459603/1000000)⟩, ⟨19,6,true,(75929/250000)⟩, ⟨20,8,false,(334961/500000)⟩, ⟨21,9,true,(118949/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((132733/1000000),(440633/1000000)), ((126263/1000000),(459603/1000000)), ((620373/1000000),(206269/250000)), ((473287/1000000),(759967/1000000)), ((149563/250000),(826913/1000000)), ((559503/1000000),(868247/1000000)), ((75929/250000),(14403/25000)), ((152421/1000000),(393723/1000000)), ((961057/2000000),(334961/500000)), ((118949/200000),(410839/500000)), ((213763/250000),1), ((22831/100000),(520633/1000000)), ((126263/1000000),(121613/250000)), ((827221/1000000),1)]
def cutGroup8 : List Cut := [⟨22,7,false,(19839/50000)⟩, ⟨23,7,true,(152421/1000000)⟩, ⟨35,7,false,(393723/1000000)⟩, ⟨24,9,false,(410839/500000)⟩, ⟨26,4,true,(149563/250000)⟩, ⟨27,4,false,(826913/1000000)⟩, ⟨28,0,true,(132733/1000000)⟩, ⟨29,2,false,(206269/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((3329/25000),(440633/1000000)), ((15843/125000),(459603/1000000)), ((620373/1000000),(206269/250000)), ((473287/1000000),(759967/1000000)), ((149563/250000),(206269/250000)), ((56457/100000),(433459/500000)), ((75929/250000),(14403/25000)), ((152421/1000000),(393723/1000000)), ((961057/2000000),(334961/500000)), ((118949/200000),(410839/500000)), ((213763/250000),1), ((22831/100000),(51499/100000)), ((126671/1000000),(121613/250000)), ((827221/1000000),1)]
def cutGroup9 : List Cut := [⟨29,11,false,(51499/100000)⟩, ⟨30,4,false,(206269/250000)⟩, ⟨31,5,false,(433459/500000)⟩, ⟨32,12,true,(126671/1000000)⟩, ⟨33,1,true,(126671/1000000)⟩, ⟨34,5,true,(56457/100000)⟩, ⟨0,0,true,(3329/25000)⟩, ⟨1,1,true,(15843/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3329/25000),(435599/1000000)), ((15843/125000),(454167/1000000)), ((313501/500000),(823159/1000000)), ((120851/250000),(759967/1000000)), ((149563/250000),(206269/250000)), ((56457/100000),(433459/500000)), ((75929/250000),(14403/25000)), ((152421/1000000),(393723/1000000)), ((961057/2000000),(334961/500000)), ((118949/200000),(410839/500000)), ((213763/250000),1), ((234073/1000000),(51499/100000)), ((15843/125000),(47723/100000)), ((827221/1000000),1)]
def cutGroup10 : List Cut := [⟨2,11,true,(234073/1000000)⟩, ⟨3,2,true,(313501/500000)⟩, ⟨4,0,false,(435599/1000000)⟩, ⟨5,12,true,(15843/125000)⟩, ⟨7,1,false,(454167/1000000)⟩, ⟨36,12,false,(47723/100000)⟩, ⟨10,2,false,(823159/1000000)⟩, ⟨10,3,true,(120851/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((3329/25000),(435599/1000000)), ((15843/125000),(452803/1000000)), ((313501/500000),(823159/1000000)), ((120851/250000),(754833/1000000)), ((149563/250000),(206269/250000)), ((56457/100000),(433413/500000)), ((75929/250000),(571129/1000000)), ((152421/1000000),(393723/1000000)), ((961057/2000000),(668263/1000000)), ((118949/200000),(410839/500000)), ((43213/50000),1), ((234073/1000000),(127659/250000)), ((15843/125000),(47723/100000)), ((83577/100000),1)]
def cutGroup11 : List Cut := [⟨10,10,true,(43213/50000)⟩, ⟨10,11,false,(127659/250000)⟩, ⟨11,3,false,(754833/1000000)⟩, ⟨13,13,true,(83577/100000)⟩, ⟨14,5,false,(433413/500000)⟩, ⟨16,6,false,(571129/1000000)⟩, ⟨18,8,false,(668263/1000000)⟩, ⟨19,1,false,(452803/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((3329/25000),(435599/1000000)), ((15843/125000),(452803/1000000)), ((313501/500000),(823159/1000000)), ((120851/250000),(754833/1000000)), ((600513/1000000),(206269/250000)), ((56457/100000),(433413/500000)), ((305553/1000000),(571129/1000000)), ((153749/1000000),(77091/200000)), ((961057/2000000),(165481/250000)), ((150961/250000),(817309/1000000)), ((43213/50000),1), ((234073/1000000),(127659/250000)), ((15843/125000),(47723/100000)), ((83577/100000),1)]
def cutGroup12 : List Cut := [⟨19,6,true,(305553/1000000)⟩, ⟨20,8,false,(165481/250000)⟩, ⟨21,9,true,(150961/250000)⟩, ⟨22,7,false,(24467/62500)⟩, ⟨23,7,true,(153749/1000000)⟩, ⟨35,7,false,(77091/200000)⟩, ⟨24,9,false,(817309/1000000)⟩, ⟨26,4,true,(600513/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((133541/1000000),(435599/1000000)), ((31737/250000),(452803/1000000)), ((313501/500000),(164283/200000)), ((120851/250000),(754833/1000000)), ((600513/1000000),(164283/200000)), ((56457/100000),(216531/250000)), ((305553/1000000),(571129/1000000)), ((153749/1000000),(77091/200000)), ((961057/2000000),(165481/250000)), ((150961/250000),(817309/1000000)), ((43213/50000),1), ((234073/1000000),(252751/500000)), ((31737/250000),(47723/100000)), ((83577/100000),1)]
def cutGroup13 : List Cut := [⟨27,4,false,(823159/1000000)⟩, ⟨28,0,true,(133541/1000000)⟩, ⟨29,2,false,(164283/200000)⟩, ⟨29,11,false,(252751/500000)⟩, ⟨30,4,false,(164283/200000)⟩, ⟨31,5,false,(216531/250000)⟩, ⟨32,12,true,(31737/250000)⟩, ⟨33,1,true,(31737/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨34,5,true,(70907/125000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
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
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  exact coordinate_bounds p hbox hs hstate96


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-629615371123/2000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((5382955777/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-94347259417/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12392118791/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-20260214147/2000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1542120911/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13861372411/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-71372378483/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-33477672773/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-50581089379/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-150096106953/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-57393009/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((33167141347/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((88990851273/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-64760278123/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((32206439237/50000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (59174892309/100000000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨139, false, (15654349841/25000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨259, false, (694467/1000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨235, false, (694467/1000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨56, false, (553861596479/1000000000000)⟩, ⟨49, false, (205511147969/250000000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨23, false, (302509130733/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (166130935423/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (171110386587/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (23117008513/125000000000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (9620832729/100000000000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (86073967103/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (30217740389/100000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (176452900363/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (9909942533/80000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (59174892309/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((59174892309/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11819017249/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11819017249/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (25081064529/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((25081064529/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (156444074277/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((156444074277/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (378897269579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((378897269579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (15654349841/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((15654349841/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (193194121239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((193194121239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (164283/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((164283/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (392992771337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((392992771337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (218263/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218263/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (102542969793/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((102542969793/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (694467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((694467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (48254168743/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((48254168743/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (218263/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218263/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (212998957533/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((212998957533/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (32206439237/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((32206439237/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (150373633977/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((150373633977/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (694467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((694467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (53356041479/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((53356041479/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (553861596479/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((553861596479/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (205511147969/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((205511147969/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (656361720281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((656361720281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (155090438183/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((155090438183/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (98603674549/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((98603674549/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (120350932989/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((120350932989/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (164283/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((164283/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (69782259611/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((69782259611/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (463443376773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((463443376773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (467251288109/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((467251288109/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (153342504647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((153342504647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (290074556451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((290074556451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (302509130733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((302509130733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (166130935423/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-166130935423/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (171110386587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-171110386587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (151014810341/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-151014810341/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (23117008513/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-23117008513/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (24918935471/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-24918935471/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (35717/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-35717/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (9620832729/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-9620832729/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (13861372411/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13861372411/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (132321890711/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-132321890711/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (86073967103/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-86073967103/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (30217740389/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-30217740389/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (176452900363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-176452900363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (9909942533/80000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-9909942533/80000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1338649/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(1,[128, 69]), (-1,[189, 26]), (-1,[289, 16]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (-1,[17, 245]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C135

namespace C136
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 7 0 1 8 9
def clause : Clause := [[(-1,[18, 379]), (-1,[189, 37]), (1,[89, 137]), (-1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(-1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C141

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (549/1000) (38/125) (38/125) (1338649/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (549/1000) (30217740389/100000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (30217740389/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-30217740389/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C135.terms (by
      have h := p.upper_area.2
      norm_num [C135.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    signed_clause hs C141.terms (by
      have h := p.upper_area.1
      norm_num [C141.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 78, 65], ⟨25, true, (154937/500000)⟩⟩, ⟨.polynomial 1, [26, 83, 80], ⟨356, false, (89883/200000)⟩⟩, ⟨.polynomial 2, [71, 68, 49], ⟨245, true, (35711/100000)⟩⟩, ⟨.polynomial 2, [18, 72, 69], ⟨456, false, (458129/1000000)⟩⟩, ⟨.polynomial 3, [69, 67, 45], ⟨125, true, (463227/1000000)⟩⟩, ⟨.polynomial 4, [94, 64, 91, 67, 15], ⟨29, true, (111397/1000000)⟩⟩, ⟨.polynomial 5, [76, 72, 75, 1, 21], ⟨126, true, (1433/10000)⟩⟩, ⟨.polynomial 6, [76, 71, 74, 73, 22], ⟨269, true, (70241/500000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (70241/500000)⟩, ⟨126, true, (1433/10000)⟩, ⟨29, true, (111397/1000000)⟩, ⟨125, true, (463227/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨245, true, (35711/100000)⟩, ⟨356, false, (89883/200000)⟩, ⟨25, true, (154937/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [92, 63, 89, 66, 34], ⟨358, true, (163891/1000000)⟩⟩, ⟨.polynomial 8, [94, 62, 91, 66, 33], ⟨346, true, (32891/250000)⟩⟩, ⟨.polynomial 9, [94, 63, 92, 64, 34], ⟨356, true, (50153/250000)⟩⟩, ⟨.polynomial 10, [84, 66, 83, 67, 15], ⟨234, true, (7117/62500)⟩⟩, ⟨.polynomial 11, [0, 58, 9, 67, 20], ⟨248, true, (22291/200000)⟩⟩, ⟨.polynomial 12, [0, 58, 80, 59, 28], ⟨489, true, (29073/250000)⟩⟩, ⟨.polynomial 13, [71, 60, 69, 62, 22], ⟨148, true, (183963/1000000)⟩⟩, ⟨.polynomial 14, [95, 80, 93, 12, 44], ⟨457, true, (49981/500000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (49981/500000)⟩, ⟨148, true, (183963/1000000)⟩, ⟨489, true, (29073/250000)⟩, ⟨248, true, (22291/200000)⟩, ⟨234, true, (7117/62500)⟩, ⟨356, true, (50153/250000)⟩, ⟨346, true, (32891/250000)⟩, ⟨358, true, (163891/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [100, 54, 94, 5, 35], ⟨357, true, (18777/125000)⟩⟩, ⟨.polynomial 16, [100, 60, 93, 74, 22], ⟨14, true, (198331/1000000)⟩⟩, ⟨.polynomial 17, [101, 57, 94, 72, 23], ⟨15, true, (8197/62500)⟩⟩, ⟨.polynomial 18, [100, 65, 96, 74, 25], ⟨48, true, (85369/500000)⟩⟩, ⟨.polynomial 19, [92, 6, 79, 75, 23], ⟨248, true, (120421/1000000)⟩⟩, ⟨.polynomial 20, [15, 64, 97, 88, 41], ⟨129, true, (116321/1000000)⟩⟩, ⟨.polynomial 21, [93, 54, 81, 72, 25], ⟨279, true, (72301/500000)⟩⟩, ⟨.polynomial 22, [90, 55, 0, 9, 32], ⟨479, true, (23297/250000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (23297/250000)⟩, ⟨279, true, (72301/500000)⟩, ⟨129, true, (116321/1000000)⟩, ⟨248, true, (120421/1000000)⟩, ⟨48, true, (85369/500000)⟩, ⟨15, true, (8197/62500)⟩, ⟨14, true, (198331/1000000)⟩, ⟨357, true, (18777/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [81, 103, 77, 104, 14, 5, 49], ⟨146, true, (14031/62500)⟩⟩, ⟨.polynomial 24, [82, 103, 69, 109, 81, 6, 46], ⟨137, true, (205901/1000000)⟩⟩, ⟨.polynomial 25, [84, 101, 72, 108, 81, 105, 32], ⟨46, true, (3313/25000)⟩⟩, ⟨.polynomial 26, [110, 93, 80, 26, 109, 22, 44], ⟨16, true, (35223/250000)⟩⟩, ⟨.polynomial 27, [25, 81, 94, 85, 97, 82, 44], ⟨456, true, (225667/1000000)⟩⟩, ⟨.polynomial 28, [98, 3, 90, 86, 97, 82, 45], ⟨467, true, (152029/1000000)⟩⟩, ⟨.polynomial 29, [11, 81, 70, 112, 107, 83, 28], ⟨18, true, (36991/200000)⟩⟩, ⟨.polynomial 30, [74, 105, 9, 21, 98, 84, 45], ⟨369, true, (12417/100000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (12417/100000)⟩, ⟨18, true, (36991/200000)⟩, ⟨467, true, (152029/1000000)⟩, ⟨456, true, (225667/1000000)⟩, ⟨16, true, (35223/250000)⟩, ⟨46, true, (3313/25000)⟩, ⟨137, true, (205901/1000000)⟩, ⟨146, true, (14031/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [31, 76, 97, 14, 110, 102, 34], ⟨27, true, (192349/1000000)⟩⟩, ⟨.polynomial 32, [112, 77, 71, 15, 111, 8, 35], ⟨67, true, (130117/1000000)⟩⟩, ⟨.polynomial 33, [66, 91, 83, 78, 84, 19, 35], ⟨378, true, (23639/125000)⟩⟩, ⟨.polynomial 34, [67, 10, 68, 79, 69, 20, 36], ⟨678, true, (67617/500000)⟩⟩, ⟨.polynomial 35, [120, 80, 17, 92, 119, 20, 43], ⟨47, true, (28411/200000)⟩⟩, ⟨.polynomial 36, [28, 9, 114, 90, 118, 79, 62], ⟨168, true, (171601/1000000)⟩⟩, ⟨.polynomial 37, [17, 73, 24, 101, 97, 82, 51], ⟨178, true, (123681/1000000)⟩⟩, ⟨.polynomial 38, [123, 74, 20, 89, 122, 75, 46], ⟨79, true, (125011/1000000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (125011/1000000)⟩, ⟨178, true, (123681/1000000)⟩, ⟨168, true, (171601/1000000)⟩, ⟨47, true, (28411/200000)⟩, ⟨678, true, (67617/500000)⟩, ⟨378, true, (23639/125000)⟩, ⟨67, true, (130117/1000000)⟩, ⟨27, true, (192349/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨79, true, (125011/1000000)⟩, ⟨178, true, (123681/1000000)⟩, ⟨168, true, (171601/1000000)⟩, ⟨47, true, (28411/200000)⟩, ⟨678, true, (67617/500000)⟩, ⟨378, true, (23639/125000)⟩, ⟨67, true, (130117/1000000)⟩, ⟨27, true, (192349/1000000)⟩, ⟨369, true, (12417/100000)⟩, ⟨18, true, (36991/200000)⟩, ⟨467, true, (152029/1000000)⟩, ⟨456, true, (225667/1000000)⟩, ⟨16, true, (35223/250000)⟩, ⟨46, true, (3313/25000)⟩, ⟨479, true, (23297/250000)⟩, ⟨279, true, (72301/500000)⟩, ⟨248, true, (120421/1000000)⟩, ⟨48, true, (85369/500000)⟩, ⟨15, true, (8197/62500)⟩, ⟨357, true, (18777/125000)⟩, ⟨457, true, (49981/500000)⟩, ⟨148, true, (183963/1000000)⟩, ⟨356, true, (50153/250000)⟩, ⟨346, true, (32891/250000)⟩, ⟨269, true, (70241/500000)⟩, ⟨126, true, (1433/10000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨189, false, (59174892309/100000000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨139, false, (15654349841/25000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨259, false, (694467/1000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨235, false, (694467/1000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨49, false, (205511147969/250000000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨23, false, (302509130733/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (23117008513/125000000000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (86073967103/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 23, 24, 25, 29, 30, 32, 33, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 81, 84, 85, 86, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 110, 112, 114, 115, 116, 117, 118, 122, 124, 128, 129, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [93, 13, 83], ⟨24, true, (7963/25000)⟩⟩, ⟨.polynomial 40, [8, 91, 81], ⟨25, true, (378349/1000000)⟩⟩, ⟨.polynomial 41, [93, 15, 25], ⟨34, true, (89271/250000)⟩⟩, ⟨.polynomial 42, [54, 94, 25], ⟨56, false, (527803/1000000)⟩⟩, ⟨.polynomial 43, [55, 94, 23], ⟨37, false, (578199/1000000)⟩⟩, ⟨.polynomial 44, [96, 17, 75], ⟨13, true, (81723/250000)⟩⟩, ⟨.polynomial 45, [97, 12, 75], ⟨37, true, (316117/1000000)⟩⟩, ⟨.polynomial 46, [10, 97, 27], ⟨45, true, (335017/1000000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (335017/1000000)⟩, ⟨37, true, (316117/1000000)⟩, ⟨13, true, (81723/250000)⟩, ⟨37, false, (578199/1000000)⟩, ⟨56, false, (527803/1000000)⟩, ⟨34, true, (89271/250000)⟩, ⟨25, true, (378349/1000000)⟩, ⟨24, true, (7963/25000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [98, 14, 70], ⟨56, true, (316117/1000000)⟩⟩, ⟨.polynomial 48, [95, 90, 31], ⟨235, true, (96653/250000)⟩⟩, ⟨.polynomial 49, [96, 34, 18], ⟨239, true, (89413/250000)⟩⟩, ⟨.polynomial 50, [94, 92, 22], ⟨245, true, (411667/1000000)⟩⟩, ⟨.polynomial 51, [95, 90, 22], ⟨247, true, (338029/1000000)⟩⟩, ⟨.polynomial 52, [93, 28, 73], ⟨259, true, (165301/500000)⟩⟩, ⟨.polynomial 53, [92, 91, 18], ⟨278, true, (160617/500000)⟩⟩, ⟨.polynomial 54, [88, 83, 29], ⟨349, true, (92781/250000)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (92781/250000)⟩, ⟨278, true, (160617/500000)⟩, ⟨259, true, (165301/500000)⟩, ⟨247, true, (338029/1000000)⟩, ⟨245, true, (411667/1000000)⟩, ⟨239, true, (89413/250000)⟩, ⟨235, true, (96653/250000)⟩, ⟨56, true, (316117/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [35, 84, 76], ⟨359, true, (42027/125000)⟩⟩, ⟨.polynomial 56, [22, 85, 75], ⟨389, true, (46889/125000)⟩⟩, ⟨.polynomial 57, [38, 83, 82], ⟨145, true, (142981/500000)⟩⟩, ⟨.polynomial 58, [84, 33, 78], ⟨149, true, (69797/250000)⟩⟩, ⟨.polynomial 59, [21, 79, 78], ⟨189, true, (309681/1000000)⟩⟩, ⟨.polynomial 60, [8, 77], ⟨47, true, (14633/100000)⟩⟩, ⟨.polynomial 61, [20, 60], ⟨29, true, (24301/200000)⟩⟩, ⟨.polynomial 62, [8, 77], ⟨78, true, (174511/1000000)⟩⟩]
def state7 : List Endpoint := [⟨78, true, (174511/1000000)⟩, ⟨29, true, (24301/200000)⟩, ⟨47, true, (14633/100000)⟩, ⟨189, true, (309681/1000000)⟩, ⟨149, true, (69797/250000)⟩, ⟨145, true, (142981/500000)⟩, ⟨389, true, (46889/125000)⟩, ⟨359, true, (42027/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [18, 19], ⟨17, true, (35533/250000)⟩⟩, ⟨.polynomial 64, [86, 21], ⟨59, true, (135053/1000000)⟩⟩, ⟨.polynomial 65, [16, 68], ⟨234, true, (71591/500000)⟩⟩, ⟨.polynomial 66, [10, 57], ⟨589, true, (2611/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [83, 108, 118, 35, 123, 79], ⟨37, false, (558227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [84, 109, 119, 36, 86, 73], ⟨237, false, (264871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [85, 110, 120, 37, 86, 72], ⟨247, false, (107353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 111, 121, 38, 123, 21], ⟨357, true, (163843/1000000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (163843/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨237, false, (264871/500000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨589, true, (2611/20000)⟩, ⟨234, true, (71591/500000)⟩, ⟨59, true, (135053/1000000)⟩, ⟨17, true, (35533/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [87, 112, 122, 39, 24, 20], ⟨457, true, (113213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 113, 123, 40, 50, 49, 100], ⟨478, true, (6809/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 111, 121, 127, 12, 21, 0], ⟨467, true, (161981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [89, 112, 122, 128, 10, 114, 36], ⟨167, true, (78957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [87, 58, 27, 127, 87], ⟨356, false, (206149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [88, 59, 28, 128, 85, 20], ⟨369, false, (175581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 6, 128, 31, 56, 109], ⟨157, true, (94551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [89, 109, 51, 130, 36, 113], ⟨346, true, (13221/100000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (13221/100000)⟩, ⟨157, true, (94551/1000000)⟩, ⟨369, false, (175581/500000)⟩, ⟨356, false, (206149/500000)⟩, ⟨167, true, (78957/500000)⟩, ⟨467, true, (161981/1000000)⟩, ⟨478, true, (6809/62500)⟩, ⟨457, true, (113213/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 110, 52, 131, 57, 112, 61], ⟨468, true, (3721/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [88, 8, 131, 19, 129, 21, 104], ⟨179, true, (119381/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [38, 104, 48, 132, 89, 55], ⟨47, false, (401707/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [39, 105, 49, 133, 37, 77, 113], ⟨137, false, (11449/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [89, 102, 44, 20, 98, 97], ⟨27, false, (103893/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [88, 115, 70, 131, 33, 120, 26], ⟨456, true, (9249/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [89, 116, 71, 132, 128, 30, 26], ⟨469, true, (182613/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 117, 72, 133, 62, 115, 5], ⟨679, true, (105057/1000000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (105057/1000000)⟩, ⟨469, true, (182613/500000)⟩, ⟨456, true, (9249/40000)⟩, ⟨27, false, (103893/250000)⟩, ⟨137, false, (11449/25000)⟩, ⟨47, false, (401707/1000000)⟩, ⟨179, true, (119381/1000000)⟩, ⟨468, true, (3721/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨679, true, (105057/1000000)⟩, ⟨469, true, (182613/500000)⟩, ⟨456, true, (9249/40000)⟩, ⟨27, false, (103893/250000)⟩, ⟨137, false, (11449/25000)⟩, ⟨47, false, (401707/1000000)⟩, ⟨179, true, (119381/1000000)⟩, ⟨468, true, (3721/31250)⟩, ⟨346, true, (13221/100000)⟩, ⟨157, true, (94551/1000000)⟩, ⟨369, false, (175581/500000)⟩, ⟨356, false, (206149/500000)⟩, ⟨167, true, (78957/500000)⟩, ⟨467, true, (161981/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨237, false, (264871/500000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨589, true, (2611/20000)⟩, ⟨234, true, (71591/500000)⟩, ⟨59, true, (135053/1000000)⟩, ⟨17, true, (35533/250000)⟩, ⟨29, true, (24301/200000)⟩, ⟨189, true, (309681/1000000)⟩, ⟨389, true, (46889/125000)⟩, ⟨278, true, (160617/500000)⟩, ⟨259, true, (165301/500000)⟩, ⟨247, true, (338029/1000000)⟩, ⟨245, true, (411667/1000000)⟩, ⟨239, true, (89413/250000)⟩, ⟨235, true, (96653/250000)⟩, ⟨56, true, (316117/1000000)⟩, ⟨13, true, (81723/250000)⟩, ⟨34, true, (89271/250000)⟩, ⟨25, true, (378349/1000000)⟩, ⟨24, true, (7963/25000)⟩, ⟨178, true, (123681/1000000)⟩, ⟨168, true, (171601/1000000)⟩, ⟨18, true, (36991/200000)⟩, ⟨46, true, (3313/25000)⟩, ⟨479, true, (23297/250000)⟩, ⟨279, true, (72301/500000)⟩, ⟨248, true, (120421/1000000)⟩, ⟨48, true, (85369/500000)⟩, ⟨356, true, (50153/250000)⟩, ⟨126, true, (1433/10000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨189, false, (59174892309/100000000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨139, false, (15654349841/25000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨49, false, (205511147969/250000000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (86073967103/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 46, 47, 49, 50, 57, 61, 62, 63, 64, 65, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 143] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 83, 44, 97, 88, 23, 22], ⟨689, true, (38469/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [16, 83, 90, 98, 105, 32, 21], ⟨16, true, (71343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [62, 4, 94, 96, 36, 35], ⟨26, true, (50307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 5, 95, 97, 96, 28], ⟨269, true, (147933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [64, 6, 96, 98, 61, 52], ⟨156, false, (155387/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 6, 1, 99, 46, 93], ⟨268, true, (94331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 7, 2, 100, 102, 91, 29], ⟨368, true, (123051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 46, 47, 33, 103, 92, 30], ⟨378, true, (50557/250000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (50557/250000)⟩, ⟨368, true, (123051/1000000)⟩, ⟨268, true, (94331/1000000)⟩, ⟨156, false, (155387/250000)⟩, ⟨269, true, (147933/1000000)⟩, ⟨26, true, (50307/500000)⟩, ⟨16, true, (71343/500000)⟩, ⟨689, true, (38469/100000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 7, 4, 2, 35, 88, 87], ⟨456, true, (233413/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [64, 83, 49, 33, 36, 89, 88], ⟨457, true, (25389/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 84, 91, 2, 38, 98], ⟨279, true, (156291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 20, 89, 1, 43, 114, 42], ⟨37, true, (100161/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 21, 90, 2, 50, 42, 10], ⟨67, true, (169131/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 22, 91, 3, 55, 113, 50], ⟨78, true, (222471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 23, 92, 4, 22, 57, 97], ⟨367, true, (120341/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 21, 54, 93, 22, 51, 14], ⟨678, true, (181677/1000000)⟩⟩]
def state12 : List Endpoint := [⟨678, true, (181677/1000000)⟩, ⟨367, true, (120341/1000000)⟩, ⟨78, true, (222471/1000000)⟩, ⟨67, true, (169131/1000000)⟩, ⟨37, true, (100161/250000)⟩, ⟨279, true, (156291/1000000)⟩, ⟨457, true, (25389/200000)⟩, ⟨456, true, (233413/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 28, 92, 25, 103, 102, 24], ⟨347, true, (9939/50000)⟩⟩, ⟨.polynomial 67, [105, 88], ⟨89, true, (221361/500000)⟩⟩, ⟨.polynomial 68, [121, 84], ⟨58, true, (219201/500000)⟩⟩, ⟨.polynomial 69, [4, 95], ⟨35, true, (720191/1000000)⟩⟩, ⟨.polynomial 70, [109, 20], ⟨249, true, (704907/1000000)⟩⟩, ⟨.polynomial 71, [110, 21], ⟨289, true, (704907/1000000)⟩⟩, ⟨.polynomial 72, [19, 60, 116], ⟨24, true, (163067/500000)⟩⟩, ⟨.polynomial 73, [125, 61, 31], ⟨34, true, (35773/100000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (35773/100000)⟩, ⟨24, true, (163067/500000)⟩, ⟨289, true, (704907/1000000)⟩, ⟨249, true, (704907/1000000)⟩, ⟨35, true, (720191/1000000)⟩, ⟨58, true, (219201/500000)⟩, ⟨89, true, (221361/500000)⟩, ⟨347, true, (9939/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (35773/100000)⟩, ⟨24, true, (163067/500000)⟩, ⟨289, true, (704907/1000000)⟩, ⟨249, true, (704907/1000000)⟩, ⟨35, true, (720191/1000000)⟩, ⟨58, true, (219201/500000)⟩, ⟨89, true, (221361/500000)⟩, ⟨347, true, (9939/50000)⟩, ⟨678, true, (181677/1000000)⟩, ⟨367, true, (120341/1000000)⟩, ⟨78, true, (222471/1000000)⟩, ⟨67, true, (169131/1000000)⟩, ⟨37, true, (100161/250000)⟩, ⟨279, true, (156291/1000000)⟩, ⟨457, true, (25389/200000)⟩, ⟨456, true, (233413/1000000)⟩, ⟨378, true, (50557/250000)⟩, ⟨368, true, (123051/1000000)⟩, ⟨268, true, (94331/1000000)⟩, ⟨16, true, (71343/500000)⟩, ⟨689, true, (38469/100000)⟩, ⟨679, true, (105057/1000000)⟩, ⟨27, false, (103893/250000)⟩, ⟨137, false, (11449/25000)⟩, ⟨47, false, (401707/1000000)⟩, ⟨179, true, (119381/1000000)⟩, ⟨157, true, (94551/1000000)⟩, ⟨369, false, (175581/500000)⟩, ⟨356, false, (206149/500000)⟩, ⟨167, true, (78957/500000)⟩, ⟨467, true, (161981/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨589, true, (2611/20000)⟩, ⟨234, true, (71591/500000)⟩, ⟨59, true, (135053/1000000)⟩, ⟨29, true, (24301/200000)⟩, ⟨235, true, (96653/250000)⟩, ⟨25, true, (378349/1000000)⟩, ⟨178, true, (123681/1000000)⟩, ⟨479, true, (23297/250000)⟩, ⟨248, true, (120421/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨189, false, (59174892309/100000000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨139, false, (15654349841/25000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨49, false, (205511147969/250000000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 53, 57, 59, 63, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 125, 126, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [95, 19, 79], ⟨13, true, (164343/500000)⟩⟩, ⟨.polynomial 75, [96, 93, 18], ⟨38, true, (309051/1000000)⟩⟩, ⟨.polynomial 76, [96, 13, 75], ⟨56, true, (355131/1000000)⟩⟩, ⟨.polynomial 77, [94, 87, 12], ⟨237, true, (306341/1000000)⟩⟩, ⟨.polynomial 2, [92, 91, 19], ⟨245, true, (419413/1000000)⟩⟩, ⟨.polynomial 78, [93, 89, 35], ⟨247, true, (347981/1000000)⟩⟩, ⟨.polynomial 3, [92, 91, 32], ⟨125, true, (232389/500000)⟩⟩, ⟨.polynomial 79, [93, 20, 79], ⟨259, true, (342291/1000000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (342291/1000000)⟩, ⟨125, true, (232389/500000)⟩, ⟨247, true, (347981/1000000)⟩, ⟨245, true, (419413/1000000)⟩, ⟨237, true, (306341/1000000)⟩, ⟨56, true, (355131/1000000)⟩, ⟨38, true, (309051/1000000)⟩, ⟨13, true, (164343/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [92, 26, 16], ⟨278, true, (23063/62500)⟩⟩, ⟨.polynomial 81, [25, 87, 80], ⟨389, true, (97057/250000)⟩⟩, ⟨.polynomial 82, [24, 85, 36], ⟨145, true, (4914/15625)⟩⟩, ⟨.polynomial 83, [86, 51, 36], ⟨149, true, (305569/1000000)⟩⟩, ⟨.polynomial 84, [38, 85, 41], ⟨156, true, (69093/200000)⟩⟩, ⟨.polynomial 85, [86, 85, 34], ⟨569, true, (291057/1000000)⟩⟩, ⟨.polynomial 86, [53, 39, 85], ⟨189, true, (168031/500000)⟩⟩, ⟨.polynomial 87, [19, 108, 14, 50, 77], ⟨15, true, (2244/15625)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (2244/15625)⟩, ⟨189, true, (168031/500000)⟩, ⟨569, true, (291057/1000000)⟩, ⟨156, true, (69093/200000)⟩, ⟨149, true, (305569/1000000)⟩, ⟨145, true, (4914/15625)⟩, ⟨389, true, (97057/250000)⟩, ⟨278, true, (23063/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 88, [17, 103, 54, 104, 73], ⟨26, true, (50857/500000)⟩⟩, ⟨.polynomial 5, [106, 104, 105, 10, 74], ⟨126, true, (35881/250000)⟩⟩, ⟨.polynomial 6, [106, 10, 21, 105, 75], ⟨269, true, (30239/200000)⟩⟩, ⟨.polynomial 89, [107, 21, 60, 0, 74], ⟨268, true, (95943/1000000)⟩⟩, ⟨.polynomial 7, [24, 101, 18, 103, 86], ⟨358, true, (5471/31250)⟩⟩, ⟨.polynomial 8, [21, 100, 116, 103, 85], ⟨346, true, (132309/1000000)⟩⟩, ⟨.polynomial 9, [26, 101, 117, 102, 86], ⟨356, true, (10233/50000)⟩⟩, ⟨.polynomial 11, [57, 100, 18, 104, 74], ⟨248, true, (26627/200000)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (26627/200000)⟩, ⟨356, true, (10233/50000)⟩, ⟨346, true, (132309/1000000)⟩, ⟨358, true, (5471/31250)⟩, ⟨268, true, (95943/1000000)⟩, ⟨269, true, (30239/200000)⟩, ⟨126, true, (35881/250000)⟩, ⟨26, true, (50857/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [106, 101, 105, 13, 75], ⟨148, true, (192363/1000000)⟩⟩, ⟨.polynomial 90, [29, 111, 119, 62, 94], ⟨357, true, (83907/500000)⟩⟩, ⟨.polynomial 91, [10, 0, 120, 106, 91], ⟨157, true, (97731/1000000)⟩⟩, ⟨.polynomial 16, [26, 15, 120, 109, 75], ⟨14, true, (14651/62500)⟩⟩, ⟨.polynomial 92, [123, 15, 25, 107, 56], ⟨16, true, (158029/1000000)⟩⟩, ⟨.polynomial 93, [123, 20, 39, 115, 51], ⟨578, true, (26473/200000)⟩⟩, ⟨.polynomial 94, [26, 101, 21, 108, 77], ⟨279, true, (165763/1000000)⟩⟩, ⟨.polynomial 18, [29, 108, 36, 112, 80], ⟨48, true, (2811/15625)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (2811/15625)⟩, ⟨279, true, (165763/1000000)⟩, ⟨578, true, (26473/200000)⟩, ⟨16, true, (158029/1000000)⟩, ⟨14, true, (14651/62500)⟩, ⟨157, true, (97731/1000000)⟩, ⟨357, true, (83907/500000)⟩, ⟨148, true, (192363/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [113, 65, 22, 109, 81], ⟨489, true, (1951/15625)⟩⟩, ⟨.polynomial 20, [69, 21, 126, 36, 93], ⟨129, true, (124913/1000000)⟩⟩, ⟨.polynomial 22, [37, 105, 3, 1, 86], ⟨479, true, (24699/250000)⟩⟩, ⟨.polynomial 24, [117, 129, 110, 39, 42, 19, 96], ⟨137, true, (216153/1000000)⟩⟩, ⟨.polynomial 96, [21, 19, 38, 7, 2, 128, 89], ⟨69, true, (9581/50000)⟩⟩, ⟨.polynomial 25, [120, 129, 114, 132, 118, 34, 86], ⟨46, true, (37711/250000)⟩⟩, ⟨.polynomial 97, [58, 33, 71, 126, 24, 14, 93], ⟨568, true, (48619/200000)⟩⟩, ⟨.polynomial 27, [34, 118, 126, 121, 127, 119, 97], ⟨456, true, (2353/10000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (2353/10000)⟩, ⟨568, true, (48619/200000)⟩, ⟨46, true, (37711/250000)⟩, ⟨69, true, (9581/50000)⟩, ⟨137, true, (216153/1000000)⟩, ⟨479, true, (24699/250000)⟩, ⟨129, true, (124913/1000000)⟩, ⟨489, true, (1951/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [128, 4, 124, 122, 34, 119, 98], ⟨467, true, (4107/25000)⟩⟩, ⟨.polynomial 98, [26, 136, 47, 120, 134, 58, 68], ⟨18, true, (238837/1000000)⟩⟩, ⟨.polynomial 30, [30, 133, 8, 20, 45, 121, 98], ⟨369, true, (129697/1000000)⟩⟩, ⟨.polynomial 99, [19, 0, 10, 134, 46, 60, 95], ⟨346, true, (13243/100000)⟩⟩, ⟨.polynomial 100, [29, 135, 46, 123, 10, 61, 97], ⟨369, true, (34187/250000)⟩⟩, ⟨.polynomial 101, [29, 123, 119, 57, 138, 19, 68], ⟨59, true, (36151/250000)⟩⟩, ⟨.polynomial 31, [84, 121, 132, 18, 140, 135, 91], ⟨27, true, (42347/200000)⟩⟩, ⟨.polynomial 33, [118, 129, 37, 122, 125, 22, 91], ⟨378, true, (212251/1000000)⟩⟩]
def state19 : List Endpoint := [⟨378, true, (212251/1000000)⟩, ⟨27, true, (42347/200000)⟩, ⟨59, true, (36151/250000)⟩, ⟨369, true, (34187/250000)⟩, ⟨346, true, (13243/100000)⟩, ⟨369, true, (129697/1000000)⟩, ⟨18, true, (238837/1000000)⟩, ⟨467, true, (4107/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨378, true, (212251/1000000)⟩, ⟨27, true, (42347/200000)⟩, ⟨59, true, (36151/250000)⟩, ⟨369, true, (34187/250000)⟩, ⟨346, true, (13243/100000)⟩, ⟨18, true, (238837/1000000)⟩, ⟨467, true, (4107/25000)⟩, ⟨456, true, (2353/10000)⟩, ⟨568, true, (48619/200000)⟩, ⟨46, true, (37711/250000)⟩, ⟨69, true, (9581/50000)⟩, ⟨479, true, (24699/250000)⟩, ⟨489, true, (1951/15625)⟩, ⟨48, true, (2811/15625)⟩, ⟨279, true, (165763/1000000)⟩, ⟨578, true, (26473/200000)⟩, ⟨16, true, (158029/1000000)⟩, ⟨157, true, (97731/1000000)⟩, ⟨357, true, (83907/500000)⟩, ⟨148, true, (192363/1000000)⟩, ⟨248, true, (26627/200000)⟩, ⟨356, true, (10233/50000)⟩, ⟨358, true, (5471/31250)⟩, ⟨268, true, (95943/1000000)⟩, ⟨126, true, (35881/250000)⟩, ⟨26, true, (50857/500000)⟩, ⟨15, true, (2244/15625)⟩, ⟨156, true, (69093/200000)⟩, ⟨389, true, (97057/250000)⟩, ⟨247, true, (347981/1000000)⟩, ⟨237, true, (306341/1000000)⟩, ⟨56, true, (355131/1000000)⟩, ⟨38, true, (309051/1000000)⟩, ⟨13, true, (164343/500000)⟩, ⟨289, true, (704907/1000000)⟩, ⟨249, true, (704907/1000000)⟩, ⟨35, true, (720191/1000000)⟩, ⟨58, true, (219201/500000)⟩, ⟨347, true, (9939/50000)⟩, ⟨678, true, (181677/1000000)⟩, ⟨78, true, (222471/1000000)⟩, ⟨67, true, (169131/1000000)⟩, ⟨37, true, (100161/250000)⟩, ⟨457, true, (25389/200000)⟩, ⟨47, false, (401707/1000000)⟩, ⟨179, true, (119381/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨234, true, (71591/500000)⟩, ⟨29, true, (24301/200000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨189, false, (59174892309/100000000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 35, 38, 42, 44, 45, 46, 47, 50, 51, 52, 53, 55, 56, 58, 59, 60, 62, 72, 73, 79, 80, 82, 84, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 102, [102, 11, 99, 29, 49, 81, 44], ⟨129, true, (32891/250000)⟩⟩, ⟨.polynomial 35, [37, 82, 27, 39, 34, 44, 58], ⟨47, true, (16709/100000)⟩⟩, ⟨.polynomial 36, [24, 18, 39, 87, 34, 29, 73], ⟨168, true, (42659/200000)⟩⟩, ⟨.polynomial 37, [23, 48, 15, 94, 37, 84, 65], ⟨178, true, (66471/500000)⟩⟩, ⟨.polynomial 38, [40, 49, 30, 88, 37, 82, 61], ⟨79, true, (158143/1000000)⟩⟩, ⟨.polynomial 103, [53, 82, 34, 33, 35, 17, 64], ⟨347, true, (53451/250000)⟩⟩, ⟨.polynomial 39, [31, 15, 100], ⟨24, true, (172779/500000)⟩⟩, ⟨.polynomial 40, [8, 107, 99], ⟨25, true, (79547/200000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (79547/200000)⟩, ⟨24, true, (172779/500000)⟩, ⟨347, true, (53451/250000)⟩, ⟨79, true, (158143/1000000)⟩, ⟨178, true, (66471/500000)⟩, ⟨168, true, (42659/200000)⟩, ⟨47, true, (16709/100000)⟩, ⟨129, true, (32891/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [109, 17, 12], ⟨34, true, (188137/500000)⟩⟩, ⟨.polynomial 42, [80, 110, 30], ⟨56, false, (104751/200000)⟩⟩, ⟨.polynomial 42, [81, 111, 41], ⟨356, false, (93321/250000)⟩⟩, ⟨.polynomial 44, [112, 27, 96], ⟨13, true, (344029/1000000)⟩⟩, ⟨.polynomial 104, [113, 22, 15], ⟨39, true, (52671/125000)⟩⟩, ⟨.polynomial 105, [11, 8, 24], ⟨49, true, (424029/1000000)⟩⟩, ⟨.polynomial 106, [114, 54, 29], ⟨58, true, (111959/250000)⟩⟩, ⟨.polynomial 107, [55, 10, 92], ⟨89, true, (236807/500000)⟩⟩]
def state21 : List Endpoint := [⟨89, true, (236807/500000)⟩, ⟨58, true, (111959/250000)⟩, ⟨49, true, (424029/1000000)⟩, ⟨39, true, (52671/125000)⟩, ⟨13, true, (344029/1000000)⟩, ⟨356, false, (93321/250000)⟩, ⟨56, false, (104751/200000)⟩, ⟨34, true, (188137/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 48, [113, 109, 37], ⟨235, true, (19533/50000)⟩⟩, ⟨.polynomial 50, [111, 110, 24], ⟨245, true, (4213/10000)⟩⟩, ⟨.polynomial 51, [112, 108, 24], ⟨247, true, (8757/25000)⟩⟩, ⟨.polynomial 108, [112, 42, 27], ⟨258, true, (216019/500000)⟩⟩, ⟨.polynomial 52, [112, 34, 98], ⟨259, true, (351763/1000000)⟩⟩, ⟨.polynomial 53, [111, 44, 60], ⟨278, true, (18531/50000)⟩⟩, ⟨.polynomial 54, [16, 106, 33], ⟨349, true, (507/1250)⟩⟩, ⟨.polynomial 55, [41, 107, 101], ⟨359, true, (176907/500000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (176907/500000)⟩, ⟨349, true, (507/1250)⟩, ⟨278, true, (18531/50000)⟩, ⟨259, true, (351763/1000000)⟩, ⟨258, true, (216019/500000)⟩, ⟨247, true, (8757/25000)⟩, ⟨245, true, (4213/10000)⟩, ⟨235, true, (19533/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [24, 108, 101], ⟨389, true, (398251/1000000)⟩⟩, ⟨.polynomial 57, [68, 106, 42], ⟨145, true, (79419/250000)⟩⟩, ⟨.polynomial 58, [107, 37, 71], ⟨149, true, (311177/1000000)⟩⟩, ⟨.polynomial 59, [23, 72, 104], ⟨189, true, (345323/1000000)⟩⟩, ⟨.polynomial 63, [16, 75], ⟨17, true, (1563/10000)⟩⟩, ⟨.polynomial 109, [59, 75], ⟨234, true, (36401/250000)⟩⟩, ⟨.polynomial 66, [6, 84], ⟨589, true, (137383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [107, 125, 40, 56, 63, 127, 118], ⟨368, true, (127633/1000000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (127633/1000000)⟩, ⟨589, true, (137383/1000000)⟩, ⟨234, true, (36401/250000)⟩, ⟨17, true, (1563/10000)⟩, ⟨189, true, (345323/1000000)⟩, ⟨149, true, (311177/1000000)⟩, ⟨145, true, (79419/250000)⟩, ⟨389, true, (398251/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [107, 124, 132, 33, 68, 15], ⟨357, true, (42107/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [108, 125, 133, 34, 46, 53, 116], ⟨478, true, (112261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [109, 126, 134, 35, 19, 14], ⟨578, true, (133407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [109, 58, 133, 60, 33, 16, 1], ⟨467, true, (170893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [110, 59, 134, 61, 7, 127, 32], ⟨167, true, (20807/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [108, 58, 68, 138, 25, 63], ⟨16, true, (164997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [109, 59, 69, 139, 25, 40], ⟨69, true, (99273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [110, 60, 70, 140, 107, 15], ⟨369, false, (312339/1000000)⟩⟩]
def state24 : List Endpoint := [⟨369, false, (312339/1000000)⟩, ⟨69, true, (99273/500000)⟩, ⟨16, true, (164997/1000000)⟩, ⟨167, true, (20807/125000)⟩, ⟨467, true, (170893/1000000)⟩, ⟨578, true, (133407/1000000)⟩, ⟨478, true, (112261/1000000)⟩, ⟨357, true, (42107/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨369, false, (312339/1000000)⟩, ⟨69, true, (99273/500000)⟩, ⟨16, true, (164997/1000000)⟩, ⟨167, true, (20807/125000)⟩, ⟨467, true, (170893/1000000)⟩, ⟨578, true, (133407/1000000)⟩, ⟨357, true, (42107/250000)⟩, ⟨368, true, (127633/1000000)⟩, ⟨589, true, (137383/1000000)⟩, ⟨234, true, (36401/250000)⟩, ⟨189, true, (345323/1000000)⟩, ⟨149, true, (311177/1000000)⟩, ⟨145, true, (79419/250000)⟩, ⟨389, true, (398251/1000000)⟩, ⟨349, true, (507/1250)⟩, ⟨278, true, (18531/50000)⟩, ⟨259, true, (351763/1000000)⟩, ⟨247, true, (8757/25000)⟩, ⟨245, true, (4213/10000)⟩, ⟨235, true, (19533/50000)⟩, ⟨89, true, (236807/500000)⟩, ⟨49, true, (424029/1000000)⟩, ⟨13, true, (344029/1000000)⟩, ⟨356, false, (93321/250000)⟩, ⟨56, false, (104751/200000)⟩, ⟨34, true, (188137/500000)⟩, ⟨25, true, (79547/200000)⟩, ⟨24, true, (172779/500000)⟩, ⟨347, true, (53451/250000)⟩, ⟨79, true, (158143/1000000)⟩, ⟨178, true, (66471/500000)⟩, ⟨168, true, (42659/200000)⟩, ⟨47, true, (16709/100000)⟩, ⟨129, true, (32891/250000)⟩, ⟨59, true, (36151/250000)⟩, ⟨369, true, (34187/250000)⟩, ⟨18, true, (238837/1000000)⟩, ⟨46, true, (37711/250000)⟩, ⟨479, true, (24699/250000)⟩, ⟨48, true, (2811/15625)⟩, ⟨279, true, (165763/1000000)⟩, ⟨148, true, (192363/1000000)⟩, ⟨248, true, (26627/200000)⟩, ⟨356, true, (10233/50000)⟩, ⟨126, true, (35881/250000)⟩, ⟨15, true, (2244/15625)⟩, ⟨56, true, (355131/1000000)⟩, ⟨289, true, (704907/1000000)⟩, ⟨249, true, (704907/1000000)⟩, ⟨35, true, (720191/1000000)⟩, ⟨78, true, (222471/1000000)⟩, ⟨67, true, (169131/1000000)⟩, ⟨37, true, (100161/250000)⟩, ⟨457, true, (25389/200000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨189, false, (59174892309/100000000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 49, 51, 53, 54, 59, 60, 61, 64, 66, 71, 74, 75, 76, 80, 81, 82, 83, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [77, 6, 106, 52, 45, 92], ⟨157, true, (97839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [77, 92, 3, 108, 26, 95], ⟨346, true, (5407/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 93, 4, 109, 41, 95, 43], ⟨468, true, (121787/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 56, 109, 35, 108, 14, 89], ⟨179, true, (123913/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [28, 89, 55, 110, 77, 41], ⟨47, false, (79297/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [29, 90, 56, 111, 27, 68, 96], ⟨137, false, (113027/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [78, 89, 35, 56, 86, 85], ⟨27, false, (207679/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 98, 51, 110, 25, 102, 19], ⟨456, true, (237617/1000000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (237617/1000000)⟩, ⟨27, false, (207679/500000)⟩, ⟨137, false, (113027/250000)⟩, ⟨47, false, (79297/200000)⟩, ⟨179, true, (123913/1000000)⟩, ⟨468, true, (121787/1000000)⟩, ⟨346, true, (5407/40000)⟩, ⟨157, true, (97839/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 99, 52, 111, 56, 22, 19], ⟨469, true, (49323/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 100, 53, 112, 49, 99, 5], ⟨679, true, (109029/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 101, 54, 113, 57, 23, 20], ⟨689, true, (413549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [81, 3, 110, 111, 38, 37], ⟨26, true, (107317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [82, 4, 111, 112, 60, 28], ⟨269, true, (152563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [81, 4, 0, 113, 55, 60], ⟨268, true, (98353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [82, 52, 54, 31, 116, 107, 27], ⟨378, true, (21547/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [80, 4, 2, 1, 33, 104, 103], ⟨456, true, (248509/1000000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (248509/1000000)⟩, ⟨378, true, (21547/100000)⟩, ⟨268, true, (98353/1000000)⟩, ⟨269, true, (152563/1000000)⟩, ⟨26, true, (107317/1000000)⟩, ⟨689, true, (413549/1000000)⟩, ⟨679, true, (109029/1000000)⟩, ⟨469, true, (49323/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [81, 99, 56, 31, 34, 105, 104], ⟨457, true, (127971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [76, 16, 104, 0, 42, 66, 39], ⟨37, true, (210029/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [77, 17, 105, 1, 55, 64, 20], ⟨67, true, (192329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [78, 18, 106, 2, 17, 62, 110], ⟨367, true, (121927/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [78, 16, 58, 107, 59, 56, 40], ⟨78, true, (249997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [79, 17, 59, 108, 18, 52, 10], ⟨678, true, (6197/31250)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [79, 105, 18, 52, 34, 111, 110], ⟨457, true, (12831/100000)⟩⟩, ⟨.polynomial 69, [3, 108], ⟨35, true, (721777/1000000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (721777/1000000)⟩, ⟨457, true, (12831/100000)⟩, ⟨678, true, (6197/31250)⟩, ⟨78, true, (249997/1000000)⟩, ⟨367, true, (121927/1000000)⟩, ⟨67, true, (192329/1000000)⟩, ⟨37, true, (210029/500000)⟩, ⟨457, true, (127971/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨35, true, (721777/1000000)⟩, ⟨457, true, (12831/100000)⟩, ⟨678, true, (6197/31250)⟩, ⟨78, true, (249997/1000000)⟩, ⟨367, true, (121927/1000000)⟩, ⟨67, true, (192329/1000000)⟩, ⟨37, true, (210029/500000)⟩, ⟨456, true, (248509/1000000)⟩, ⟨378, true, (21547/100000)⟩, ⟨268, true, (98353/1000000)⟩, ⟨26, true, (107317/1000000)⟩, ⟨689, true, (413549/1000000)⟩, ⟨679, true, (109029/1000000)⟩, ⟨27, false, (207679/500000)⟩, ⟨137, false, (113027/250000)⟩, ⟨47, false, (79297/200000)⟩, ⟨179, true, (123913/1000000)⟩, ⟨346, true, (5407/40000)⟩, ⟨157, true, (97839/1000000)⟩, ⟨369, false, (312339/1000000)⟩, ⟨69, true, (99273/500000)⟩, ⟨16, true, (164997/1000000)⟩, ⟨167, true, (20807/125000)⟩, ⟨467, true, (170893/1000000)⟩, ⟨578, true, (133407/1000000)⟩, ⟨368, true, (127633/1000000)⟩, ⟨589, true, (137383/1000000)⟩, ⟨234, true, (36401/250000)⟩, ⟨259, true, (351763/1000000)⟩, ⟨235, true, (19533/50000)⟩, ⟨49, true, (424029/1000000)⟩, ⟨356, false, (93321/250000)⟩, ⟨25, true, (79547/200000)⟩, ⟨347, true, (53451/250000)⟩, ⟨79, true, (158143/1000000)⟩, ⟨178, true, (66471/500000)⟩, ⟨47, true, (16709/100000)⟩, ⟨129, true, (32891/250000)⟩, ⟨59, true, (36151/250000)⟩, ⟨369, true, (34187/250000)⟩, ⟨46, true, (37711/250000)⟩, ⟨479, true, (24699/250000)⟩, ⟨248, true, (26627/200000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨124, false, (212998957533/250000000000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 40, 43, 45, 47, 50, 52, 53, 54, 56, 57, 58, 59, 61, 62, 66, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [84, 12], ⟨249, true, (708879/1000000)⟩⟩, ⟨.polynomial 71, [85, 13], ⟨289, true, (708879/1000000)⟩⟩, ⟨.polynomial 72, [12, 42, 90], ⟨24, true, (351161/1000000)⟩⟩, ⟨.polynomial 73, [98, 43, 20], ⟨34, true, (379019/1000000)⟩⟩, ⟨.polynomial 74, [99, 25, 83], ⟨13, true, (350997/1000000)⟩⟩, ⟨.polynomial 75, [100, 97, 30], ⟨38, true, (313633/1000000)⟩⟩, ⟨.polynomial 110, [101, 26, 45], ⟨39, true, (214147/500000)⟩⟩, ⟨.polynomial 111, [43, 101, 8], ⟨45, true, (971/2500)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (971/2500)⟩, ⟨39, true, (214147/500000)⟩, ⟨38, true, (313633/1000000)⟩, ⟨13, true, (350997/1000000)⟩, ⟨34, true, (379019/1000000)⟩, ⟨24, true, (351161/1000000)⟩, ⟨289, true, (708879/1000000)⟩, ⟨249, true, (708879/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 76, [102, 13, 81], ⟨56, true, (378329/1000000)⟩⟩, ⟨.polynomial 112, [103, 12, 33], ⟨58, true, (119101/250000)⟩⟩, ⟨.polynomial 113, [13, 44, 81], ⟨89, true, (25057/50000)⟩⟩, ⟨.polynomial 77, [102, 95, 15], ⟨237, true, (307927/1000000)⟩⟩, ⟨.polynomial 2, [100, 99, 19], ⟨245, true, (434509/1000000)⟩⟩, ⟨.polynomial 78, [101, 97, 36], ⟨247, true, (356893/1000000)⟩⟩, ⟨.polynomial 3, [100, 99, 32], ⟨125, true, (234033/500000)⟩⟩, ⟨.polynomial 80, [99, 24, 17], ⟨278, true, (389657/1000000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (389657/1000000)⟩, ⟨125, true, (234033/500000)⟩, ⟨247, true, (356893/1000000)⟩, ⟨245, true, (434509/1000000)⟩, ⟨237, true, (307927/1000000)⟩, ⟨89, true, (25057/50000)⟩, ⟨58, true, (119101/250000)⟩, ⟨56, true, (378329/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 81, [24, 94, 87], ⟨389, true, (40147/100000)⟩⟩, ⟨.polynomial 82, [18, 92, 35], ⟨145, true, (319149/1000000)⟩⟩, ⟨.polynomial 83, [93, 59, 34], ⟨149, true, (315709/1000000)⟩⟩, ⟨.polynomial 84, [37, 92, 41], ⟨156, true, (71459/200000)⟩⟩, ⟨.polynomial 85, [93, 92, 32], ⟨569, true, (295029/1000000)⟩⟩, ⟨.polynomial 86, [56, 37, 92], ⟨189, true, (69971/200000)⟩⟩, ⟨.polynomial 87, [22, 115, 17, 60, 84], ⟨15, true, (30403/200000)⟩⟩, ⟨.polynomial 88, [20, 110, 55, 111, 81], ⟨26, true, (54063/500000)⟩⟩]
def state30 : List Endpoint := [⟨26, true, (54063/500000)⟩, ⟨15, true, (30403/200000)⟩, ⟨189, true, (69971/200000)⟩, ⟨569, true, (295029/1000000)⟩, ⟨156, true, (71459/200000)⟩, ⟨149, true, (315709/1000000)⟩, ⟨145, true, (319149/1000000)⟩, ⟨389, true, (40147/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 114, [21, 61, 120, 23, 81], ⟨29, true, (131603/1000000)⟩⟩, ⟨.polynomial 5, [114, 112, 113, 10, 83], ⟨126, true, (71999/500000)⟩⟩, ⟨.polynomial 6, [114, 54, 25, 113, 84], ⟨269, true, (9571/62500)⟩⟩, ⟨.polynomial 89, [115, 25, 69, 0, 83], ⟨268, true, (6179/62500)⟩⟩, ⟨.polynomial 8, [24, 107, 123, 110, 92], ⟨346, true, (339/2500)⟩⟩, ⟨.polynomial 9, [29, 108, 124, 109, 93], ⟨356, true, (40981/200000)⟩⟩, ⟨.polynomial 11, [57, 107, 17, 111, 82], ⟨248, true, (137281/1000000)⟩⟩, ⟨.polynomial 13, [113, 108, 112, 13, 83], ⟨148, true, (24183/125000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (24183/125000)⟩, ⟨248, true, (137281/1000000)⟩, ⟨356, true, (40981/200000)⟩, ⟨346, true, (339/2500)⟩, ⟨268, true, (6179/62500)⟩, ⟨269, true, (9571/62500)⟩, ⟨126, true, (71999/500000)⟩, ⟨29, true, (131603/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 90, [32, 118, 126, 61, 101], ⟨357, true, (168669/1000000)⟩⟩, ⟨.polynomial 91, [10, 0, 127, 113, 98], ⟨157, true, (19921/200000)⟩⟩, ⟨.polynomial 92, [129, 14, 25, 113, 65], ⟨16, true, (183273/1000000)⟩⟩, ⟨.polynomial 93, [129, 19, 38, 121, 48], ⟨578, true, (7161/50000)⟩⟩, ⟨.polynomial 94, [24, 107, 20, 114, 85], ⟨279, true, (171221/1000000)⟩⟩, ⟨.polynomial 18, [31, 114, 27, 118, 87], ⟨48, true, (95077/500000)⟩⟩, ⟨.polynomial 95, [119, 64, 21, 115, 88], ⟨489, true, (4053/31250)⟩⟩, ⟨.polynomial 22, [38, 110, 2, 0, 92], ⟨479, true, (100947/1000000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (100947/1000000)⟩, ⟨489, true, (4053/31250)⟩, ⟨48, true, (95077/500000)⟩, ⟨279, true, (171221/1000000)⟩, ⟨578, true, (7161/50000)⟩, ⟨16, true, (183273/1000000)⟩, ⟨157, true, (19921/200000)⟩, ⟨357, true, (168669/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨479, true, (100947/1000000)⟩, ⟨489, true, (4053/31250)⟩, ⟨48, true, (95077/500000)⟩, ⟨279, true, (171221/1000000)⟩, ⟨578, true, (7161/50000)⟩, ⟨16, true, (183273/1000000)⟩, ⟨157, true, (19921/200000)⟩, ⟨357, true, (168669/1000000)⟩, ⟨148, true, (24183/125000)⟩, ⟨248, true, (137281/1000000)⟩, ⟨356, true, (40981/200000)⟩, ⟨346, true, (339/2500)⟩, ⟨268, true, (6179/62500)⟩, ⟨126, true, (71999/500000)⟩, ⟨29, true, (131603/1000000)⟩, ⟨26, true, (54063/500000)⟩, ⟨15, true, (30403/200000)⟩, ⟨189, true, (69971/200000)⟩, ⟨569, true, (295029/1000000)⟩, ⟨149, true, (315709/1000000)⟩, ⟨389, true, (40147/100000)⟩, ⟨247, true, (356893/1000000)⟩, ⟨245, true, (434509/1000000)⟩, ⟨237, true, (307927/1000000)⟩, ⟨89, true, (25057/50000)⟩, ⟨56, true, (378329/1000000)⟩, ⟨45, true, (971/2500)⟩, ⟨39, true, (214147/500000)⟩, ⟨38, true, (313633/1000000)⟩, ⟨13, true, (350997/1000000)⟩, ⟨289, true, (708879/1000000)⟩, ⟨249, true, (708879/1000000)⟩, ⟨35, true, (721777/1000000)⟩, ⟨457, true, (12831/100000)⟩, ⟨678, true, (6197/31250)⟩, ⟨78, true, (249997/1000000)⟩, ⟨67, true, (192329/1000000)⟩, ⟨37, true, (210029/500000)⟩, ⟨456, true, (248509/1000000)⟩, ⟨689, true, (413549/1000000)⟩, ⟨137, false, (113027/250000)⟩, ⟨47, false, (79297/200000)⟩, ⟨179, true, (123913/1000000)⟩, ⟨369, false, (312339/1000000)⟩, ⟨368, true, (127633/1000000)⟩, ⟨589, true, (137383/1000000)⟩, ⟨234, true, (36401/250000)⟩, ⟨49, true, (424029/1000000)⟩, ⟨25, true, (79547/200000)⟩, ⟨347, true, (53451/250000)⟩, ⟨129, true, (32891/250000)⟩, ⟨369, true, (34187/250000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132321890711/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 23, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 56, 59, 65, 66, 67, 70, 72, 73, 77, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [90, 25, 87, 26, 11, 16, 73], ⟨146, true, (298613/1000000)⟩⟩, ⟨.polynomial 96, [18, 16, 31, 6, 51, 101, 64], ⟨69, true, (109699/500000)⟩⟩, ⟨.polynomial 25, [93, 102, 87, 105, 91, 27, 61], ⟨46, true, (39107/250000)⟩⟩, ⟨.polynomial 97, [42, 25, 48, 99, 21, 12, 68], ⟨568, true, (66711/250000)⟩⟩, ⟨.polynomial 115, [23, 107, 105, 15, 51, 91, 47], ⟨14, true, (130317/500000)⟩⟩, ⟨.polynomial 98, [22, 108, 29, 92, 106, 49, 48], ⟨18, true, (291389/1000000)⟩⟩, ⟨.polynomial 99, [15, 57, 7, 105, 37, 50, 68], ⟨346, true, (2779/20000)⟩⟩, ⟨.polynomial 100, [24, 106, 37, 94, 57, 51, 70], ⟨369, true, (70247/500000)⟩⟩]
def state33 : List Endpoint := [⟨369, true, (70247/500000)⟩, ⟨346, true, (2779/20000)⟩, ⟨18, true, (291389/1000000)⟩, ⟨14, true, (130317/500000)⟩, ⟨568, true, (66711/250000)⟩, ⟨46, true, (39107/250000)⟩, ⟨69, true, (109699/500000)⟩, ⟨146, true, (298613/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 101, [24, 94, 90, 45, 109, 15, 48], ⟨59, true, (38093/250000)⟩⟩, ⟨.polynomial 31, [57, 92, 103, 4, 111, 106, 65], ⟨27, true, (22019/100000)⟩⟩, ⟨.polynomial 102, [114, 10, 111, 31, 24, 93, 51], ⟨129, true, (6913/50000)⟩⟩, ⟨.polynomial 35, [43, 94, 27, 60, 40, 44, 71], ⟨47, true, (88057/500000)⟩⟩, ⟨.polynomial 116, [41, 12, 113, 61, 39, 95, 53], ⟨139, true, (29997/125000)⟩⟩, ⟨.polynomial 37, [22, 55, 14, 106, 43, 96, 78], ⟨178, true, (136179/1000000)⟩⟩, ⟨.polynomial 117, [43, 53, 1, 114, 115, 58, 84], ⟨168, true, (115637/500000)⟩⟩, ⟨.polynomial 38, [47, 57, 31, 101, 44, 95, 75], ⟨79, true, (20729/125000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (20729/125000)⟩, ⟨168, true, (115637/500000)⟩, ⟨178, true, (136179/1000000)⟩, ⟨139, true, (29997/125000)⟩, ⟨47, true, (88057/500000)⟩, ⟨129, true, (6913/50000)⟩, ⟨27, true, (22019/100000)⟩, ⟨59, true, (38093/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 103, [62, 95, 37, 36, 39, 17, 78], ⟨347, true, (22537/100000)⟩⟩, ⟨.polynomial 41, [120, 14, 10], ⟨34, true, (194189/500000)⟩⟩, ⟨.polynomial 42, [91, 121, 28], ⟨56, false, (52351/100000)⟩⟩, ⟨.polynomial 42, [92, 122, 44], ⟨356, false, (175043/500000)⟩⟩, ⟨.polynomial 44, [123, 25, 107], ⟨13, true, (369273/1000000)⟩⟩, ⟨.polynomial 104, [124, 19, 13], ⟨39, true, (113223/250000)⟩⟩, ⟨.polynomial 106, [124, 57, 26], ⟨58, true, (486217/1000000)⟩⟩, ⟨.polynomial 107, [58, 7, 102], ⟨89, true, (508829/1000000)⟩⟩]
def state35 : List Endpoint := [⟨89, true, (508829/1000000)⟩, ⟨58, true, (486217/1000000)⟩, ⟨39, true, (113223/250000)⟩, ⟨13, true, (369273/1000000)⟩, ⟨356, false, (175043/500000)⟩, ⟨56, false, (52351/100000)⟩, ⟨34, true, (194189/500000)⟩, ⟨347, true, (22537/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [123, 119, 34], ⟨235, true, (78181/200000)⟩⟩, ⟨.polynomial 118, [121, 38, 24], ⟨124, true, (535611/1000000)⟩⟩, ⟨.polynomial 119, [120, 119, 32], ⟨125, true, (58729/125000)⟩⟩, ⟨.polynomial 108, [122, 39, 23], ⟨258, true, (114677/250000)⟩⟩, ⟨.polynomial 52, [122, 31, 108], ⟨259, true, (357221/1000000)⟩⟩, ⟨.polynomial 53, [121, 41, 63], ⟨278, true, (48771/125000)⟩⟩, ⟨.polynomial 120, [0, 92, 109], ⟨279, false, (97471/250000)⟩⟩, ⟨.polynomial 54, [14, 117, 31], ⟨349, true, (419317/1000000)⟩⟩]
def state36 : List Endpoint := [⟨349, true, (419317/1000000)⟩, ⟨279, false, (97471/250000)⟩, ⟨278, true, (48771/125000)⟩, ⟨259, true, (357221/1000000)⟩, ⟨258, true, (114677/250000)⟩, ⟨125, true, (58729/125000)⟩, ⟨124, true, (535611/1000000)⟩, ⟨235, true, (78181/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [39, 118, 112], ⟨359, true, (354669/1000000)⟩⟩, ⟨.polynomial 58, [116, 33, 75], ⟨149, true, (15893/50000)⟩⟩, ⟨.polynomial 59, [20, 76, 113], ⟨189, true, (88273/250000)⟩⟩, ⟨.polynomial 121, [25, 4], ⟨29, true, (136271/1000000)⟩⟩, ⟨.polynomial 63, [15, 89], ⟨17, true, (167769/1000000)⟩⟩, ⟨.polynomial 109, [60, 89], ⟨234, true, (73179/500000)⟩⟩, ⟨.polynomial 66, [5, 95], ⟨589, true, (27543/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [117, 135, 36, 54, 67, 137, 128], ⟨368, true, (8023/62500)⟩⟩]
def state37 : List Endpoint := [⟨368, true, (8023/62500)⟩, ⟨589, true, (27543/200000)⟩, ⟨234, true, (73179/500000)⟩, ⟨17, true, (167769/1000000)⟩, ⟨29, true, (136271/1000000)⟩, ⟨189, true, (88273/250000)⟩, ⟨149, true, (15893/50000)⟩, ⟨359, true, (354669/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨368, true, (8023/62500)⟩, ⟨589, true, (27543/200000)⟩, ⟨234, true, (73179/500000)⟩, ⟨17, true, (167769/1000000)⟩, ⟨29, true, (136271/1000000)⟩, ⟨189, true, (88273/250000)⟩, ⟨149, true, (15893/50000)⟩, ⟨359, true, (354669/1000000)⟩, ⟨349, true, (419317/1000000)⟩, ⟨278, true, (48771/125000)⟩, ⟨259, true, (357221/1000000)⟩, ⟨258, true, (114677/250000)⟩, ⟨125, true, (58729/125000)⟩, ⟨124, true, (535611/1000000)⟩, ⟨235, true, (78181/200000)⟩, ⟨89, true, (508829/1000000)⟩, ⟨58, true, (486217/1000000)⟩, ⟨39, true, (113223/250000)⟩, ⟨13, true, (369273/1000000)⟩, ⟨356, false, (175043/500000)⟩, ⟨56, false, (52351/100000)⟩, ⟨34, true, (194189/500000)⟩, ⟨347, true, (22537/100000)⟩, ⟨79, true, (20729/125000)⟩, ⟨168, true, (115637/500000)⟩, ⟨178, true, (136179/1000000)⟩, ⟨47, true, (88057/500000)⟩, ⟨129, true, (6913/50000)⟩, ⟨27, true, (22019/100000)⟩, ⟨59, true, (38093/250000)⟩, ⟨369, true, (70247/500000)⟩, ⟨346, true, (2779/20000)⟩, ⟨18, true, (291389/1000000)⟩, ⟨46, true, (39107/250000)⟩, ⟨146, true, (298613/1000000)⟩, ⟨479, true, (100947/1000000)⟩, ⟨48, true, (95077/500000)⟩, ⟨279, true, (171221/1000000)⟩, ⟨148, true, (24183/125000)⟩, ⟨248, true, (137281/1000000)⟩, ⟨356, true, (40981/200000)⟩, ⟨268, true, (6179/62500)⟩, ⟨126, true, (71999/500000)⟩, ⟨26, true, (54063/500000)⟩, ⟨15, true, (30403/200000)⟩, ⟨389, true, (40147/100000)⟩, ⟨247, true, (356893/1000000)⟩, ⟨245, true, (434509/1000000)⟩, ⟨56, true, (378329/1000000)⟩, ⟨289, true, (708879/1000000)⟩, ⟨249, true, (708879/1000000)⟩, ⟨35, true, (721777/1000000)⟩, ⟨457, true, (12831/100000)⟩, ⟨78, true, (249997/1000000)⟩, ⟨67, true, (192329/1000000)⟩, ⟨37, true, (210029/500000)⟩, ⟨456, true, (248509/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 42, 43, 48, 49, 50, 52, 53, 55, 56, 60, 61, 62, 65, 70, 71, 72, 73, 75, 76, 77, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140, 141, 142, 143, 144, 145] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 99, 106, 28, 51, 14], ⟨357, true, (84353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 100, 107, 29, 37, 40, 91], ⟨478, true, (28611/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [84, 101, 108, 30, 18, 13], ⟨578, true, (14327/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 44, 107, 46, 29, 49, 1], ⟨467, true, (43937/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 45, 108, 47, 7, 102, 29], ⟨167, true, (21367/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [83, 45, 53, 112, 23, 49], ⟨16, true, (187291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [84, 46, 54, 113, 23, 35], ⟨69, true, (45169/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [85, 47, 55, 114, 82, 14], ⟨369, false, (145171/500000)⟩⟩]
def state38 : List Endpoint := [⟨369, false, (145171/500000)⟩, ⟨69, true, (45169/200000)⟩, ⟨16, true, (187291/1000000)⟩, ⟨167, true, (21367/125000)⟩, ⟨467, true, (43937/250000)⟩, ⟨578, true, (14327/100000)⟩, ⟨478, true, (28611/250000)⟩, ⟨357, true, (84353/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 7, 114, 63, 52, 101], ⟨157, true, (24903/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 101, 3, 116, 45, 103, 47], ⟨468, true, (123541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 62, 116, 36, 115, 16, 97], ⟨179, true, (6243/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [31, 97, 65, 117, 85, 44], ⟨47, false, (98843/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [32, 98, 66, 118, 30, 77, 104], ⟨137, false, (8949/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [33, 99, 67, 119, 49, 103, 3], ⟨478, true, (28921/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [87, 98, 37, 67, 95, 94], ⟨27, false, (83047/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 107, 57, 118, 65, 23, 21], ⟨469, true, (201303/500000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (201303/500000)⟩, ⟨27, false, (83047/200000)⟩, ⟨478, true, (28921/250000)⟩, ⟨137, false, (8949/20000)⟩, ⟨47, false, (98843/250000)⟩, ⟨179, true, (6243/50000)⟩, ⟨468, true, (123541/1000000)⟩, ⟨157, true, (24903/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 108, 58, 119, 53, 107, 5], ⟨679, true, (5501/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 109, 59, 120, 66, 62, 22], ⟨689, true, (419683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [89, 74, 118, 119, 31, 30], ⟨126, true, (72583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [90, 75, 119, 120, 69, 29], ⟨269, true, (38481/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [90, 4, 0, 121, 59, 69], ⟨268, true, (19943/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 56, 58, 67, 123, 115, 66], ⟨378, true, (109549/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [89, 4, 2, 1, 69, 112, 111], ⟨456, true, (128583/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [90, 107, 60, 32, 70, 113, 112], ⟨457, true, (64689/500000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (64689/500000)⟩, ⟨456, true, (128583/500000)⟩, ⟨378, true, (109549/500000)⟩, ⟨268, true, (19943/200000)⟩, ⟨269, true, (38481/250000)⟩, ⟨126, true, (72583/500000)⟩, ⟨689, true, (419683/1000000)⟩, ⟨679, true, (5501/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [85, 15, 112, 0, 45, 75, 42], ⟨37, true, (21921/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [86, 16, 113, 1, 58, 73, 19], ⟨67, true, (25691/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [87, 17, 114, 2, 57, 66, 118], ⟨367, true, (122871/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [87, 16, 62, 115, 63, 59, 42], ⟨78, true, (274459/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [88, 17, 63, 116, 18, 52, 10], ⟨678, true, (128/625)⟩⟩, ⟨.polynomial 69, [2, 115], ⟨35, true, (722721/1000000)⟩⟩, ⟨.polynomial 70, [127, 13], ⟨249, true, (70987/100000)⟩⟩, ⟨.polynomial 71, [128, 14], ⟨289, true, (70987/100000)⟩⟩]
def state41 : List Endpoint := [⟨289, true, (70987/100000)⟩, ⟨249, true, (70987/100000)⟩, ⟨35, true, (722721/1000000)⟩, ⟨678, true, (128/625)⟩, ⟨78, true, (274459/1000000)⟩, ⟨367, true, (122871/1000000)⟩, ⟨67, true, (25691/125000)⟩, ⟨37, true, (21921/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨289, true, (70987/100000)⟩, ⟨249, true, (70987/100000)⟩, ⟨35, true, (722721/1000000)⟩, ⟨678, true, (128/625)⟩, ⟨78, true, (274459/1000000)⟩, ⟨367, true, (122871/1000000)⟩, ⟨67, true, (25691/125000)⟩, ⟨37, true, (21921/50000)⟩, ⟨457, true, (64689/500000)⟩, ⟨456, true, (128583/500000)⟩, ⟨378, true, (109549/500000)⟩, ⟨268, true, (19943/200000)⟩, ⟨269, true, (38481/250000)⟩, ⟨126, true, (72583/500000)⟩, ⟨689, true, (419683/1000000)⟩, ⟨469, true, (201303/500000)⟩, ⟨27, false, (83047/200000)⟩, ⟨478, true, (28921/250000)⟩, ⟨137, false, (8949/20000)⟩, ⟨47, false, (98843/250000)⟩, ⟨179, true, (6243/50000)⟩, ⟨468, true, (123541/1000000)⟩, ⟨157, true, (24903/250000)⟩, ⟨369, false, (145171/500000)⟩, ⟨69, true, (45169/200000)⟩, ⟨16, true, (187291/1000000)⟩, ⟨167, true, (21367/125000)⟩, ⟨467, true, (43937/250000)⟩, ⟨578, true, (14327/100000)⟩, ⟨368, true, (8023/62500)⟩, ⟨589, true, (27543/200000)⟩, ⟨234, true, (73179/500000)⟩, ⟨29, true, (136271/1000000)⟩, ⟨259, true, (357221/1000000)⟩, ⟨235, true, (78181/200000)⟩, ⟨356, false, (175043/500000)⟩, ⟨347, true, (22537/100000)⟩, ⟨79, true, (20729/125000)⟩, ⟨178, true, (136179/1000000)⟩, ⟨47, true, (88057/500000)⟩, ⟨129, true, (6913/50000)⟩, ⟨59, true, (38093/250000)⟩, ⟨369, true, (70247/500000)⟩, ⟨346, true, (2779/20000)⟩, ⟨46, true, (39107/250000)⟩, ⟨146, true, (298613/1000000)⟩, ⟨248, true, (137281/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨456, false, (458129/1000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 42, 46, 51, 54, 55, 57, 58, 59, 61, 62, 63, 65, 66, 71, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 122, [68, 7, 96], ⟨357, false, (57999/200000)⟩⟩, ⟨.polynomial 74, [98, 26, 83], ⟨13, true, (373291/1000000)⟩⟩, ⟨.polynomial 75, [99, 96, 31], ⟨38, true, (4912/15625)⟩⟩, ⟨.polynomial 110, [100, 27, 45], ⟨39, true, (459339/1000000)⟩⟩, ⟨.polynomial 111, [43, 100, 12], ⟨45, true, (99623/250000)⟩⟩, ⟨.polynomial 76, [101, 11, 81], ⟨56, true, (48941/125000)⟩⟩, ⟨.polynomial 112, [102, 10, 34], ⟨58, true, (510729/1000000)⟩⟩, ⟨.polynomial 113, [11, 44, 81], ⟨89, true, (533291/1000000)⟩⟩]
def state42 : List Endpoint := [⟨89, true, (533291/1000000)⟩, ⟨58, true, (510729/1000000)⟩, ⟨56, true, (48941/125000)⟩, ⟨45, true, (99623/250000)⟩, ⟨39, true, (459339/1000000)⟩, ⟨38, true, (4912/15625)⟩, ⟨13, true, (373291/1000000)⟩, ⟨357, false, (57999/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 77, [101, 95, 13], ⟨237, true, (308871/1000000)⟩⟩, ⟨.polynomial 123, [102, 21, 51], ⟨239, true, (193709/500000)⟩⟩, ⟨.polynomial 2, [101, 100, 19], ⟨245, true, (221583/500000)⟩⟩, ⟨.polynomial 124, [102, 24, 56], ⟨124, true, (536779/1000000)⟩⟩, ⟨.polynomial 78, [103, 99, 39], ⟨247, true, (90437/250000)⟩⟩, ⟨.polynomial 3, [102, 101, 35], ⟨125, true, (469839/1000000)⟩⟩, ⟨.polynomial 80, [101, 25, 17], ⟨278, true, (79503/200000)⟩⟩, ⟨.polynomial 81, [25, 96, 89], ⟨389, true, (202549/500000)⟩⟩]
def state43 : List Endpoint := [⟨389, true, (202549/500000)⟩, ⟨278, true, (79503/200000)⟩, ⟨125, true, (469839/1000000)⟩, ⟨247, true, (90437/250000)⟩, ⟨124, true, (536779/1000000)⟩, ⟨245, true, (221583/500000)⟩, ⟨239, true, (193709/500000)⟩, ⟨237, true, (308871/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 82, [24, 94, 38], ⟨145, true, (32199/100000)⟩⟩, ⟨.polynomial 84, [39, 93, 43], ⟨156, true, (90887/250000)⟩⟩, ⟨.polynomial 86, [56, 38, 92], ⟨189, true, (354039/1000000)⟩⟩, ⟨.polynomial 87, [21, 114, 17, 60, 84], ⟨15, true, (6401/40000)⟩⟩, ⟨.polynomial 5, [8, 110, 111, 6, 81], ⟨126, true, (18167/125000)⟩⟩, ⟨.polynomial 6, [112, 54, 22, 111, 82], ⟨269, true, (154067/1000000)⟩⟩, ⟨.polynomial 89, [113, 22, 68, 0, 82], ⟨268, true, (99843/1000000)⟩⟩, ⟨.polynomial 9, [25, 105, 120, 106, 90], ⟨356, true, (205051/1000000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (205051/1000000)⟩, ⟨268, true, (99843/1000000)⟩, ⟨269, true, (154067/1000000)⟩, ⟨126, true, (18167/125000)⟩, ⟨15, true, (6401/40000)⟩, ⟨189, true, (354039/1000000)⟩, ⟨156, true, (90887/250000)⟩, ⟨145, true, (32199/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 11, [55, 104, 13, 108, 80], ⟨248, true, (34877/250000)⟩⟩, ⟨.polynomial 13, [110, 105, 109, 8, 81], ⟨148, true, (24267/125000)⟩⟩, ⟨.polynomial 90, [28, 115, 122, 60, 98], ⟨357, true, (168849/1000000)⟩⟩, ⟨.polynomial 91, [7, 0, 123, 110, 95], ⟨157, true, (20257/200000)⟩⟩, ⟨.polynomial 125, [72, 118, 22, 119, 77], ⟨26, true, (55617/500000)⟩⟩, ⟨.polynomial 92, [126, 11, 23, 111, 64], ⟨16, true, (40117/200000)⟩⟩, ⟨.polynomial 126, [37, 119, 126, 21, 29], ⟨27, true, (59913/250000)⟩⟩, ⟨.polynomial 93, [127, 16, 35, 120, 47], ⟨578, true, (150501/1000000)⟩⟩]
def state45 : List Endpoint := [⟨578, true, (150501/1000000)⟩, ⟨27, true, (59913/250000)⟩, ⟨16, true, (40117/200000)⟩, ⟨26, true, (55617/500000)⟩, ⟨157, true, (20257/200000)⟩, ⟨357, true, (168849/1000000)⟩, ⟨148, true, (24267/125000)⟩, ⟨248, true, (34877/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 127, [39, 106, 36, 113, 85], ⟨79, true, (6999/40000)⟩⟩, ⟨.polynomial 94, [24, 107, 18, 114, 86], ⟨279, true, (173381/1000000)⟩⟩, ⟨.polynomial 18, [31, 114, 27, 118, 88], ⟨48, true, (198593/1000000)⟩⟩, ⟨.polynomial 95, [119, 65, 19, 115, 89], ⟨489, true, (130649/1000000)⟩⟩, ⟨.polynomial 22, [37, 110, 2, 0, 93], ⟨479, true, (101563/1000000)⟩⟩, ⟨.polynomial 23, [122, 31, 119, 32, 80, 17, 105], ⟨146, true, (309739/1000000)⟩⟩, ⟨.polynomial 96, [19, 9, 38, 8, 78, 132, 96], ⟨69, true, (59313/250000)⟩⟩, ⟨.polynomial 25, [125, 133, 119, 136, 123, 33, 93], ⟨46, true, (31921/200000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (31921/200000)⟩, ⟨69, true, (59313/250000)⟩, ⟨146, true, (309739/1000000)⟩, ⟨479, true, (101563/1000000)⟩, ⟨489, true, (130649/1000000)⟩, ⟨48, true, (198593/1000000)⟩, ⟨279, true, (173381/1000000)⟩, ⟨79, true, (6999/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨46, true, (31921/200000)⟩, ⟨69, true, (59313/250000)⟩, ⟨146, true, (309739/1000000)⟩, ⟨479, true, (101563/1000000)⟩, ⟨489, true, (130649/1000000)⟩, ⟨48, true, (198593/1000000)⟩, ⟨279, true, (173381/1000000)⟩, ⟨79, true, (6999/40000)⟩, ⟨578, true, (150501/1000000)⟩, ⟨27, true, (59913/250000)⟩, ⟨16, true, (40117/200000)⟩, ⟨26, true, (55617/500000)⟩, ⟨157, true, (20257/200000)⟩, ⟨357, true, (168849/1000000)⟩, ⟨148, true, (24267/125000)⟩, ⟨248, true, (34877/250000)⟩, ⟨356, true, (205051/1000000)⟩, ⟨268, true, (99843/1000000)⟩, ⟨126, true, (18167/125000)⟩, ⟨15, true, (6401/40000)⟩, ⟨189, true, (354039/1000000)⟩, ⟨389, true, (202549/500000)⟩, ⟨247, true, (90437/250000)⟩, ⟨245, true, (221583/500000)⟩, ⟨239, true, (193709/500000)⟩, ⟨237, true, (308871/1000000)⟩, ⟨89, true, (533291/1000000)⟩, ⟨56, true, (48941/125000)⟩, ⟨39, true, (459339/1000000)⟩, ⟨38, true, (4912/15625)⟩, ⟨13, true, (373291/1000000)⟩, ⟨289, true, (70987/100000)⟩, ⟨249, true, (70987/100000)⟩, ⟨35, true, (722721/1000000)⟩, ⟨678, true, (128/625)⟩, ⟨78, true, (274459/1000000)⟩, ⟨67, true, (25691/125000)⟩, ⟨37, true, (21921/50000)⟩, ⟨457, true, (64689/500000)⟩, ⟨456, true, (128583/500000)⟩, ⟨689, true, (419683/1000000)⟩, ⟨469, true, (201303/500000)⟩, ⟨478, true, (28921/250000)⟩, ⟨137, false, (8949/20000)⟩, ⟨47, false, (98843/250000)⟩, ⟨179, true, (6243/50000)⟩, ⟨468, true, (123541/1000000)⟩, ⟨369, false, (145171/500000)⟩, ⟨368, true, (8023/62500)⟩, ⟨29, true, (136271/1000000)⟩, ⟨347, true, (22537/100000)⟩, ⟨129, true, (6913/50000)⟩, ⟨247, false, (107353/200000)⟩, ⟨37, false, (558227/1000000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 27, 29, 30, 31, 32, 34, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 54, 55, 57, 58, 59, 60, 61, 63, 69, 72, 76, 80, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 98, [20, 101, 26, 86, 99, 48, 47], ⟨18, true, (16267/50000)⟩⟩, ⟨.polynomial 100, [21, 98, 32, 87, 52, 49, 63], ⟨369, true, (142247/1000000)⟩⟩, ⟨.polynomial 101, [21, 87, 83, 39, 101, 15, 45], ⟨59, true, (159477/1000000)⟩⟩, ⟨.polynomial 128, [99, 44, 24, 98, 27, 49, 64], ⟨346, true, (7043/50000)⟩⟩, ⟨.polynomial 102, [106, 7, 103, 26, 53, 86, 48], ⟨129, true, (70517/500000)⟩⟩, ⟨.polynomial 35, [38, 87, 24, 55, 35, 43, 64], ⟨47, true, (184527/1000000)⟩⟩, ⟨.polynomial 116, [36, 9, 105, 56, 34, 88, 50], ⟨139, true, (256949/1000000)⟩⟩, ⟨.polynomial 129, [103, 10, 28, 29, 31, 49, 68], ⟨347, true, (46001/200000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (46001/200000)⟩, ⟨139, true, (256949/1000000)⟩, ⟨47, true, (184527/1000000)⟩, ⟨129, true, (70517/500000)⟩, ⟨346, true, (7043/50000)⟩, ⟨59, true, (159477/1000000)⟩, ⟨369, true, (142247/1000000)⟩, ⟨18, true, (16267/50000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 37, [23, 53, 12, 100, 39, 90, 72], ⟨178, true, (27411/200000)⟩⟩, ⟨.polynomial 117, [39, 49, 2, 107, 108, 57, 78], ⟨168, true, (3103/12500)⟩⟩, ⟨.polynomial 39, [21, 10, 105], ⟨24, true, (363839/1000000)⟩⟩, ⟨.polynomial 40, [20, 111, 104], ⟨25, true, (106413/250000)⟩⟩, ⟨.polynomial 41, [113, 12, 8], ⟨34, true, (78693/200000)⟩⟩, ⟨.polynomial 42, [85, 114, 29], ⟨56, false, (130841/250000)⟩⟩, ⟨.polynomial 42, [86, 115, 41], ⟨356, false, (336887/1000000)⟩⟩, ⟨.polynomial 44, [116, 25, 101], ⟨13, true, (77317/200000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (77317/200000)⟩, ⟨356, false, (336887/1000000)⟩, ⟨56, false, (130841/250000)⟩, ⟨34, true, (78693/200000)⟩, ⟨25, true, (106413/250000)⟩, ⟨24, true, (363839/1000000)⟩, ⟨168, true, (3103/12500)⟩, ⟨178, true, (27411/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 104, [117, 17, 14], ⟨39, true, (472499/1000000)⟩⟩, ⟨.polynomial 105, [11, 24, 20], ⟨49, true, (92213/200000)⟩⟩, ⟨.polynomial 107, [53, 25, 96], ⟨89, true, (271217/500000)⟩⟩, ⟨.polynomial 48, [116, 113, 35], ⟨235, true, (391051/1000000)⟩⟩, ⟨.polynomial 118, [115, 38, 22], ⟨124, true, (21923/40000)⟩⟩, ⟨.polynomial 119, [114, 113, 33], ⟨125, true, (58939/125000)⟩⟩, ⟨.polynomial 52, [115, 28, 101], ⟨259, true, (359381/1000000)⟩⟩, ⟨.polynomial 53, [114, 40, 57], ⟨278, true, (397643/1000000)⟩⟩]
def state49 : List Endpoint := [⟨278, true, (397643/1000000)⟩, ⟨259, true, (359381/1000000)⟩, ⟨125, true, (58939/125000)⟩, ⟨124, true, (21923/40000)⟩, ⟨235, true, (391051/1000000)⟩, ⟨89, true, (271217/500000)⟩, ⟨49, true, (92213/200000)⟩, ⟨39, true, (472499/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 120, [0, 85, 102], ⟨279, false, (382409/1000000)⟩⟩, ⟨.polynomial 54, [17, 110, 28], ⟨349, true, (53071/125000)⟩⟩, ⟨.polynomial 55, [39, 111, 105], ⟨359, true, (354849/1000000)⟩⟩, ⟨.polynomial 58, [109, 30, 72], ⟨149, true, (319423/1000000)⟩⟩, ⟨.polynomial 59, [19, 73, 106], ⟨189, true, (70983/200000)⟩⟩, ⟨.polynomial 121, [38, 4], ⟨29, true, (150067/1000000)⟩⟩, ⟨.polynomial 63, [14, 83], ⟨17, true, (87817/500000)⟩⟩, ⟨.polynomial 109, [56, 83], ⟨234, true, (146807/1000000)⟩⟩]
def state50 : List Endpoint := [⟨234, true, (146807/1000000)⟩, ⟨17, true, (87817/500000)⟩, ⟨29, true, (150067/1000000)⟩, ⟨189, true, (70983/200000)⟩, ⟨149, true, (319423/1000000)⟩, ⟨359, true, (354849/1000000)⟩, ⟨349, true, (53071/125000)⟩, ⟨279, false, (382409/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [5, 88], ⟨589, true, (27557/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [110, 128, 33, 44, 62, 129, 121], ⟨368, true, (64243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [110, 127, 134, 43, 67, 14], ⟨357, true, (168871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [111, 128, 135, 44, 40, 50, 119], ⟨478, true, (116061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [111, 53, 134, 47, 30, 58, 0], ⟨467, true, (179591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [112, 54, 135, 48, 6, 129, 28], ⟨167, true, (86599/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [110, 54, 65, 139, 22, 57], ⟨16, true, (202383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [111, 55, 66, 140, 22, 36], ⟨69, true, (30409/125000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (30409/125000)⟩, ⟨16, true, (202383/1000000)⟩, ⟨167, true, (86599/500000)⟩, ⟨467, true, (179591/1000000)⟩, ⟨478, true, (116061/1000000)⟩, ⟨357, true, (168871/1000000)⟩, ⟨368, true, (64243/500000)⟩, ⟨589, true, (27557/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨69, true, (30409/125000)⟩, ⟨16, true, (202383/1000000)⟩, ⟨167, true, (86599/500000)⟩, ⟨467, true, (179591/1000000)⟩, ⟨357, true, (168871/1000000)⟩, ⟨368, true, (64243/500000)⟩, ⟨589, true, (27557/200000)⟩, ⟨234, true, (146807/1000000)⟩, ⟨29, true, (150067/1000000)⟩, ⟨189, true, (70983/200000)⟩, ⟨149, true, (319423/1000000)⟩, ⟨359, true, (354849/1000000)⟩, ⟨349, true, (53071/125000)⟩, ⟨278, true, (397643/1000000)⟩, ⟨259, true, (359381/1000000)⟩, ⟨125, true, (58939/125000)⟩, ⟨124, true, (21923/40000)⟩, ⟨235, true, (391051/1000000)⟩, ⟨89, true, (271217/500000)⟩, ⟨49, true, (92213/200000)⟩, ⟨13, true, (77317/200000)⟩, ⟨356, false, (336887/1000000)⟩, ⟨56, false, (130841/250000)⟩, ⟨34, true, (78693/200000)⟩, ⟨25, true, (106413/250000)⟩, ⟨24, true, (363839/1000000)⟩, ⟨168, true, (3103/12500)⟩, ⟨178, true, (27411/200000)⟩, ⟨347, true, (46001/200000)⟩, ⟨47, true, (184527/1000000)⟩, ⟨129, true, (70517/500000)⟩, ⟨346, true, (7043/50000)⟩, ⟨59, true, (159477/1000000)⟩, ⟨369, true, (142247/1000000)⟩, ⟨18, true, (16267/50000)⟩, ⟨46, true, (31921/200000)⟩, ⟨146, true, (309739/1000000)⟩, ⟨479, true, (101563/1000000)⟩, ⟨48, true, (198593/1000000)⟩, ⟨279, true, (173381/1000000)⟩, ⟨79, true, (6999/40000)⟩, ⟨578, true, (150501/1000000)⟩, ⟨148, true, (24267/125000)⟩, ⟨248, true, (34877/250000)⟩, ⟨356, true, (205051/1000000)⟩, ⟨126, true, (18167/125000)⟩, ⟨15, true, (6401/40000)⟩, ⟨389, true, (202549/500000)⟩, ⟨247, true, (90437/250000)⟩, ⟨245, true, (221583/500000)⟩, ⟨56, true, (48941/125000)⟩, ⟨289, true, (70987/100000)⟩, ⟨249, true, (70987/100000)⟩, ⟨35, true, (722721/1000000)⟩, ⟨78, true, (274459/1000000)⟩, ⟨67, true, (25691/125000)⟩, ⟨37, true, (21921/50000)⟩, ⟨457, true, (64689/500000)⟩, ⟨456, true, (128583/500000)⟩, ⟨179, true, (6243/50000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 54, 55, 56, 58, 59, 61, 62, 63, 67, 71, 72, 73, 75, 76, 77, 78, 79, 85, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [79, 44, 50, 108, 76, 11], ⟨369, false, (277861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 5, 108, 57, 47, 95], ⟨157, true, (101289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 95, 3, 110, 40, 97, 44], ⟨468, true, (124949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 96, 4, 111, 43, 95, 62], ⟨679, true, (1728/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 61, 111, 33, 110, 14, 92], ⟨179, true, (125081/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [27, 92, 60, 112, 80, 40], ⟨47, false, (197367/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [28, 93, 61, 113, 26, 72, 99], ⟨137, false, (44427/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 94, 62, 114, 45, 98, 4], ⟨478, true, (367/3125)⟩⟩]
def state52 : List Endpoint := [⟨478, true, (367/3125)⟩, ⟨137, false, (44427/100000)⟩, ⟨47, false, (197367/500000)⟩, ⟨179, true, (125081/1000000)⟩, ⟨679, true, (1728/15625)⟩, ⟨468, true, (124949/1000000)⟩, ⟨157, true, (101289/1000000)⟩, ⟨369, false, (277861/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [82, 93, 48, 62, 90, 89], ⟨27, false, (207563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 102, 54, 113, 61, 21, 19], ⟨469, true, (405197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 103, 55, 114, 61, 57, 19], ⟨689, true, (421921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [83, 69, 112, 113, 36, 35], ⟨26, true, (113987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [84, 70, 113, 114, 28, 27], ⟨126, true, (147209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 71, 114, 115, 65, 27], ⟨269, true, (154379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [85, 4, 0, 116, 57, 65], ⟨268, true, (50143/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 52, 54, 63, 118, 110, 62], ⟨378, true, (222317/1000000)⟩⟩]
def state53 : List Endpoint := [⟨378, true, (222317/1000000)⟩, ⟨268, true, (50143/500000)⟩, ⟨269, true, (154379/1000000)⟩, ⟨126, true, (147209/1000000)⟩, ⟨26, true, (113987/1000000)⟩, ⟨689, true, (421921/1000000)⟩, ⟨469, true, (405197/1000000)⟩, ⟨27, false, (207563/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [84, 5, 2, 1, 65, 107, 106], ⟨456, true, (10489/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [85, 102, 56, 30, 66, 108, 107], ⟨457, true, (1303/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [80, 16, 107, 0, 41, 71, 38], ⟨37, true, (450293/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [81, 17, 108, 1, 54, 69, 20], ⟨67, true, (42743/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [82, 18, 109, 2, 51, 64, 113], ⟨367, true, (61719/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [82, 16, 58, 110, 59, 55, 39], ⟨78, true, (293461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [83, 17, 59, 111, 19, 48, 11], ⟨678, true, (104927/500000)⟩⟩, ⟨.polynomial 69, [2, 110], ⟨35, true, (90411/125000)⟩⟩]
def state54 : List Endpoint := [⟨35, true, (90411/125000)⟩, ⟨678, true, (104927/500000)⟩, ⟨78, true, (293461/1000000)⟩, ⟨367, true, (61719/500000)⟩, ⟨67, true, (42743/200000)⟩, ⟨37, true, (450293/1000000)⟩, ⟨457, true, (1303/10000)⟩, ⟨456, true, (10489/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨35, true, (90411/125000)⟩, ⟨678, true, (104927/500000)⟩, ⟨78, true, (293461/1000000)⟩, ⟨367, true, (61719/500000)⟩, ⟨67, true, (42743/200000)⟩, ⟨37, true, (450293/1000000)⟩, ⟨457, true, (1303/10000)⟩, ⟨456, true, (10489/40000)⟩, ⟨378, true, (222317/1000000)⟩, ⟨268, true, (50143/500000)⟩, ⟨269, true, (154379/1000000)⟩, ⟨126, true, (147209/1000000)⟩, ⟨26, true, (113987/1000000)⟩, ⟨689, true, (421921/1000000)⟩, ⟨469, true, (405197/1000000)⟩, ⟨27, false, (207563/500000)⟩, ⟨478, true, (367/3125)⟩, ⟨137, false, (44427/100000)⟩, ⟨47, false, (197367/500000)⟩, ⟨179, true, (125081/1000000)⟩, ⟨679, true, (1728/15625)⟩, ⟨468, true, (124949/1000000)⟩, ⟨157, true, (101289/1000000)⟩, ⟨369, false, (277861/1000000)⟩, ⟨69, true, (30409/125000)⟩, ⟨16, true, (202383/1000000)⟩, ⟨167, true, (86599/500000)⟩, ⟨467, true, (179591/1000000)⟩, ⟨368, true, (64243/500000)⟩, ⟨589, true, (27557/200000)⟩, ⟨234, true, (146807/1000000)⟩, ⟨29, true, (150067/1000000)⟩, ⟨259, true, (359381/1000000)⟩, ⟨235, true, (391051/1000000)⟩, ⟨49, true, (92213/200000)⟩, ⟨356, false, (336887/1000000)⟩, ⟨25, true, (106413/250000)⟩, ⟨178, true, (27411/200000)⟩, ⟨347, true, (46001/200000)⟩, ⟨47, true, (184527/1000000)⟩, ⟨129, true, (70517/500000)⟩, ⟨346, true, (7043/50000)⟩, ⟨59, true, (159477/1000000)⟩, ⟨369, true, (142247/1000000)⟩, ⟨46, true, (31921/200000)⟩, ⟨146, true, (309739/1000000)⟩, ⟨479, true, (101563/1000000)⟩, ⟨79, true, (6999/40000)⟩, ⟨578, true, (150501/1000000)⟩, ⟨248, true, (34877/250000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨378, false, (378897269579/1000000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 38, 41, 43, 45, 48, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 64, 65, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 70, [88, 20], ⟨249, true, (355221/500000)⟩⟩, ⟨.polynomial 71, [89, 21], ⟨289, true, (355221/500000)⟩⟩, ⟨.polynomial 72, [14, 46, 94], ⟨24, true, (5728/15625)⟩⟩, ⟨.polynomial 122, [72, 8, 100], ⟨357, false, (139061/500000)⟩⟩, ⟨.polynomial 74, [102, 29, 87], ⟨13, true, (388383/1000000)⟩⟩, ⟨.polynomial 75, [103, 100, 33], ⟨38, true, (157243/500000)⟩⟩, ⟨.polynomial 110, [104, 30, 49], ⟨39, true, (478519/1000000)⟩⟩, ⟨.polynomial 111, [46, 104, 13], ⟨45, true, (407827/1000000)⟩⟩]
def state55 : List Endpoint := [⟨45, true, (407827/1000000)⟩, ⟨39, true, (478519/1000000)⟩, ⟨38, true, (157243/500000)⟩, ⟨13, true, (388383/1000000)⟩, ⟨357, false, (139061/500000)⟩, ⟨24, true, (5728/15625)⟩, ⟨289, true, (355221/500000)⟩, ⟨249, true, (355221/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 76, [105, 12, 85], ⟨56, true, (79943/200000)⟩⟩, ⟨.polynomial 112, [106, 11, 57], ⟨58, true, (268481/500000)⟩⟩, ⟨.polynomial 113, [12, 57, 85], ⟨89, true, (140359/250000)⟩⟩, ⟨.polynomial 77, [105, 99, 14], ⟨237, true, (154719/500000)⟩⟩, ⟨.polynomial 123, [106, 22, 55], ⟨239, true, (194813/500000)⟩⟩, ⟨.polynomial 2, [105, 104, 20], ⟨245, true, (17929/40000)⟩⟩, ⟨.polynomial 124, [106, 25, 59], ⟨124, true, (137487/250000)⟩⟩, ⟨.polynomial 78, [107, 103, 42], ⟨247, true, (365591/1000000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (365591/1000000)⟩, ⟨124, true, (137487/250000)⟩, ⟨245, true, (17929/40000)⟩, ⟨239, true, (194813/500000)⟩, ⟨237, true, (154719/500000)⟩, ⟨89, true, (140359/250000)⟩, ⟨58, true, (268481/500000)⟩, ⟨56, true, (79943/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 3, [106, 105, 38], ⟨125, true, (117879/250000)⟩⟩, ⟨.polynomial 80, [105, 26, 18], ⟨278, true, (20157/50000)⟩⟩, ⟨.polynomial 81, [26, 100, 93], ⟨389, true, (408317/1000000)⟩⟩, ⟨.polynomial 82, [25, 98, 41], ⟨145, true, (324589/1000000)⟩⟩, ⟨.polynomial 83, [99, 66, 39], ⟨149, true, (79911/250000)⟩⟩, ⟨.polynomial 84, [43, 98, 47], ⟨156, true, (367487/1000000)⟩⟩, ⟨.polynomial 86, [59, 41, 97], ⟨189, true, (5549/15625)⟩⟩, ⟨.polynomial 87, [23, 119, 18, 65, 89], ⟨15, true, (166617/1000000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (166617/1000000)⟩, ⟨189, true, (5549/15625)⟩, ⟨156, true, (367487/1000000)⟩, ⟨149, true, (79911/250000)⟩, ⟨145, true, (324589/1000000)⟩, ⟨389, true, (408317/1000000)⟩, ⟨278, true, (20157/50000)⟩, ⟨125, true, (117879/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 130, [122, 66, 17, 15, 93], ⟨69, true, (250911/1000000)⟩⟩, ⟨.polynomial 88, [22, 116, 61, 117, 87], ⟨26, true, (22877/200000)⟩⟩, ⟨.polynomial 5, [11, 117, 118, 9, 88], ⟨126, true, (3687/25000)⟩⟩, ⟨.polynomial 6, [119, 59, 26, 118, 89], ⟨269, true, (77231/500000)⟩⟩, ⟨.polynomial 89, [120, 26, 77, 0, 89], ⟨268, true, (2509/25000)⟩⟩, ⟨.polynomial 9, [29, 112, 127, 113, 97], ⟨356, true, (102569/500000)⟩⟩, ⟨.polynomial 11, [60, 111, 16, 115, 87], ⟨248, true, (140811/1000000)⟩⟩, ⟨.polynomial 13, [117, 112, 116, 11, 88], ⟨148, true, (194751/1000000)⟩⟩]
def state58 : List Endpoint := [⟨148, true, (194751/1000000)⟩, ⟨248, true, (140811/1000000)⟩, ⟨356, true, (102569/500000)⟩, ⟨268, true, (2509/25000)⟩, ⟨269, true, (77231/500000)⟩, ⟨126, true, (3687/25000)⟩, ⟨26, true, (22877/200000)⟩, ⟨69, true, (250911/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 90, [32, 122, 129, 65, 105], ⟨357, true, (168957/1000000)⟩⟩, ⟨.polynomial 91, [9, 0, 130, 117, 102], ⟨157, true, (51331/500000)⟩⟩, ⟨.polynomial 92, [132, 12, 25, 117, 69], ⟨16, true, (211791/1000000)⟩⟩, ⟨.polynomial 126, [40, 125, 132, 23, 31], ⟨27, true, (254043/1000000)⟩⟩, ⟨.polynomial 126, [41, 126, 133, 24, 51], ⟨357, true, (170201/1000000)⟩⟩, ⟨.polynomial 93, [134, 19, 39, 127, 52], ⟨578, true, (78029/500000)⟩⟩, ⟨.polynomial 127, [43, 113, 40, 120, 92], ⟨79, true, (182553/1000000)⟩⟩, ⟨.polynomial 94, [27, 114, 21, 121, 93], ⟨279, true, (174901/1000000)⟩⟩]
def state59 : List Endpoint := [⟨279, true, (174901/1000000)⟩, ⟨79, true, (182553/1000000)⟩, ⟨578, true, (78029/500000)⟩, ⟨357, true, (170201/1000000)⟩, ⟨27, true, (254043/1000000)⟩, ⟨16, true, (211791/1000000)⟩, ⟨157, true, (51331/500000)⟩, ⟨357, true, (168957/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨279, true, (174901/1000000)⟩, ⟨79, true, (182553/1000000)⟩, ⟨578, true, (78029/500000)⟩, ⟨357, true, (170201/1000000)⟩, ⟨27, true, (254043/1000000)⟩, ⟨16, true, (211791/1000000)⟩, ⟨157, true, (51331/500000)⟩, ⟨148, true, (194751/1000000)⟩, ⟨248, true, (140811/1000000)⟩, ⟨356, true, (102569/500000)⟩, ⟨268, true, (2509/25000)⟩, ⟨126, true, (3687/25000)⟩, ⟨26, true, (22877/200000)⟩, ⟨69, true, (250911/1000000)⟩, ⟨15, true, (166617/1000000)⟩, ⟨189, true, (5549/15625)⟩, ⟨149, true, (79911/250000)⟩, ⟨389, true, (408317/1000000)⟩, ⟨247, true, (365591/1000000)⟩, ⟨245, true, (17929/40000)⟩, ⟨239, true, (194813/500000)⟩, ⟨237, true, (154719/500000)⟩, ⟨89, true, (140359/250000)⟩, ⟨58, true, (268481/500000)⟩, ⟨56, true, (79943/200000)⟩, ⟨45, true, (407827/1000000)⟩, ⟨39, true, (478519/1000000)⟩, ⟨38, true, (157243/500000)⟩, ⟨13, true, (388383/1000000)⟩, ⟨289, true, (355221/500000)⟩, ⟨249, true, (355221/500000)⟩, ⟨35, true, (90411/125000)⟩, ⟨678, true, (104927/500000)⟩, ⟨78, true, (293461/1000000)⟩, ⟨67, true, (42743/200000)⟩, ⟨37, true, (450293/1000000)⟩, ⟨457, true, (1303/10000)⟩, ⟨456, true, (10489/40000)⟩, ⟨689, true, (421921/1000000)⟩, ⟨469, true, (405197/1000000)⟩, ⟨478, true, (367/3125)⟩, ⟨137, false, (44427/100000)⟩, ⟨47, false, (197367/500000)⟩, ⟨179, true, (125081/1000000)⟩, ⟨468, true, (124949/1000000)⟩, ⟨369, false, (277861/1000000)⟩, ⟨368, true, (64243/500000)⟩, ⟨589, true, (27557/200000)⟩, ⟨29, true, (150067/1000000)⟩, ⟨49, true, (92213/200000)⟩, ⟨347, true, (46001/200000)⟩, ⟨129, true, (70517/500000)⟩, ⟨346, true, (7043/50000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 44, 45, 46, 47, 53, 54, 56, 57, 58, 59, 61, 63, 68, 69, 71, 74, 78, 80, 81, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 18, [27, 83, 23, 87, 57], ⟨48, true, (40987/200000)⟩⟩, ⟨.polynomial 95, [88, 48, 18, 84, 58], ⟨489, true, (131441/1000000)⟩⟩, ⟨.polynomial 22, [32, 79, 2, 0, 62], ⟨479, true, (10201/100000)⟩⟩, ⟨.polynomial 23, [91, 27, 88, 28, 55, 17, 74], ⟨146, true, (63453/200000)⟩⟩, ⟨.polynomial 25, [93, 101, 87, 104, 91, 28, 61], ⟨46, true, (6463/40000)⟩⟩, ⟨.polynomial 115, [21, 105, 103, 57, 54, 90, 50], ⟨14, true, (9639/31250)⟩⟩, ⟨.polynomial 98, [21, 106, 28, 91, 104, 52, 51], ⟨18, true, (17489/50000)⟩⟩, ⟨.polynomial 100, [22, 103, 36, 92, 58, 53, 68], ⟨369, true, (14289/100000)⟩⟩]
def state60 : List Endpoint := [⟨369, true, (14289/100000)⟩, ⟨18, true, (17489/50000)⟩, ⟨14, true, (9639/31250)⟩, ⟨46, true, (6463/40000)⟩, ⟨146, true, (63453/200000)⟩, ⟨479, true, (10201/100000)⟩, ⟨489, true, (131441/1000000)⟩, ⟨48, true, (40987/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 101, [22, 92, 88, 43, 106, 11, 49], ⟨59, true, (164767/1000000)⟩⟩, ⟨.polynomial 128, [104, 48, 26, 103, 29, 53, 69], ⟨346, true, (7121/50000)⟩⟩, ⟨.polynomial 102, [111, 7, 108, 28, 58, 91, 52], ⟨129, true, (145523/1000000)⟩⟩, ⟨.polynomial 35, [42, 92, 25, 61, 39, 47, 69], ⟨47, true, (190153/1000000)⟩⟩, ⟨.polynomial 116, [40, 9, 110, 62, 38, 93, 54], ⟨139, true, (133649/500000)⟩⟩, ⟨.polynomial 129, [108, 10, 30, 31, 33, 53, 73], ⟨347, true, (11713/50000)⟩⟩, ⟨.polynomial 37, [22, 57, 12, 105, 43, 95, 77], ⟨178, true, (137589/1000000)⟩⟩, ⟨.polynomial 117, [43, 53, 2, 112, 113, 61, 83], ⟨168, true, (8087/31250)⟩⟩]
def state61 : List Endpoint := [⟨168, true, (8087/31250)⟩, ⟨178, true, (137589/1000000)⟩, ⟨347, true, (11713/50000)⟩, ⟨139, true, (133649/500000)⟩, ⟨47, true, (190153/1000000)⟩, ⟨129, true, (145523/1000000)⟩, ⟨346, true, (7121/50000)⟩, ⟨59, true, (164767/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 39, [28, 11, 110], ⟨24, true, (1153/3125)⟩⟩, ⟨.polynomial 40, [21, 116, 109], ⟨25, true, (440043/1000000)⟩⟩, ⟨.polynomial 41, [118, 13, 8], ⟨34, true, (79399/200000)⟩⟩, ⟨.polynomial 131, [90, 47, 105], ⟨15, true, (171027/1000000)⟩⟩, ⟨.polynomial 42, [91, 120, 29], ⟨56, false, (523277/1000000)⟩⟩, ⟨.polynomial 42, [92, 121, 45], ⟨356, false, (3287/10000)⟩⟩, ⟨.polynomial 43, [93, 121, 25], ⟨37, false, (279107/500000)⟩⟩, ⟨.polynomial 44, [123, 28, 108], ⟨13, true, (397791/1000000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (397791/1000000)⟩, ⟨37, false, (279107/500000)⟩, ⟨356, false, (3287/10000)⟩, ⟨56, false, (523277/1000000)⟩, ⟨15, true, (171027/1000000)⟩, ⟨34, true, (79399/200000)⟩, ⟨25, true, (440043/1000000)⟩, ⟨24, true, (1153/3125)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 104, [124, 37, 16], ⟨39, true, (486801/1000000)⟩⟩, ⟨.polynomial 46, [13, 124, 61], ⟨45, true, (413453/1000000)⟩⟩, ⟨.polynomial 105, [14, 27, 23], ⟨49, true, (118679/250000)⟩⟩, ⟨.polynomial 107, [60, 28, 104], ⟨89, true, (284507/500000)⟩⟩, ⟨.polynomial 118, [122, 39, 24], ⟨124, true, (111549/200000)⟩⟩, ⟨.polynomial 119, [121, 120, 35], ⟨125, true, (472889/1000000)⟩⟩, ⟨.polynomial 52, [122, 30, 108], ⟨259, true, (360901/1000000)⟩⟩, ⟨.polynomial 53, [121, 41, 63], ⟨278, true, (201607/500000)⟩⟩]
def state63 : List Endpoint := [⟨278, true, (201607/500000)⟩, ⟨259, true, (360901/1000000)⟩, ⟨125, true, (472889/1000000)⟩, ⟨124, true, (111549/200000)⟩, ⟨89, true, (284507/500000)⟩, ⟨49, true, (118679/250000)⟩, ⟨45, true, (413453/1000000)⟩, ⟨39, true, (486801/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 120, [0, 92, 109], ⟨279, false, (188419/500000)⟩⟩, ⟨.polynomial 54, [19, 117, 30], ⟨349, true, (42927/100000)⟩⟩, ⟨.polynomial 55, [37, 118, 112], ⟨359, true, (356201/1000000)⟩⟩, ⟨.polynomial 58, [116, 32, 78], ⟨149, true, (320091/1000000)⟩⟩, ⟨.polynomial 59, [21, 79, 113], ⟨189, true, (35567/100000)⟩⟩, ⟨.polynomial 121, [41, 4], ⟨29, true, (80231/500000)⟩⟩, ⟨.polynomial 63, [14, 15], ⟨17, true, (18073/100000)⟩⟩, ⟨.polynomial 109, [60, 92], ⟨234, true, (36769/250000)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (36769/250000)⟩, ⟨17, true, (18073/100000)⟩, ⟨29, true, (80231/500000)⟩, ⟨189, true, (35567/100000)⟩, ⟨149, true, (320091/1000000)⟩, ⟨359, true, (356201/1000000)⟩, ⟨349, true, (42927/100000)⟩, ⟨279, false, (188419/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨234, true, (36769/250000)⟩, ⟨17, true, (18073/100000)⟩, ⟨29, true, (80231/500000)⟩, ⟨189, true, (35567/100000)⟩, ⟨149, true, (320091/1000000)⟩, ⟨359, true, (356201/1000000)⟩, ⟨349, true, (42927/100000)⟩, ⟨278, true, (201607/500000)⟩, ⟨259, true, (360901/1000000)⟩, ⟨125, true, (472889/1000000)⟩, ⟨124, true, (111549/200000)⟩, ⟨89, true, (284507/500000)⟩, ⟨49, true, (118679/250000)⟩, ⟨45, true, (413453/1000000)⟩, ⟨39, true, (486801/1000000)⟩, ⟨13, true, (397791/1000000)⟩, ⟨356, false, (3287/10000)⟩, ⟨56, false, (523277/1000000)⟩, ⟨15, true, (171027/1000000)⟩, ⟨34, true, (79399/200000)⟩, ⟨25, true, (440043/1000000)⟩, ⟨24, true, (1153/3125)⟩, ⟨168, true, (8087/31250)⟩, ⟨178, true, (137589/1000000)⟩, ⟨347, true, (11713/50000)⟩, ⟨47, true, (190153/1000000)⟩, ⟨129, true, (145523/1000000)⟩, ⟨346, true, (7121/50000)⟩, ⟨59, true, (164767/1000000)⟩, ⟨369, true, (14289/100000)⟩, ⟨18, true, (17489/50000)⟩, ⟨14, true, (9639/31250)⟩, ⟨46, true, (6463/40000)⟩, ⟨479, true, (10201/100000)⟩, ⟨48, true, (40987/200000)⟩, ⟨279, true, (174901/1000000)⟩, ⟨79, true, (182553/1000000)⟩, ⟨578, true, (78029/500000)⟩, ⟨357, true, (170201/1000000)⟩, ⟨27, true, (254043/1000000)⟩, ⟨148, true, (194751/1000000)⟩, ⟨248, true, (140811/1000000)⟩, ⟨356, true, (102569/500000)⟩, ⟨268, true, (2509/25000)⟩, ⟨126, true, (3687/25000)⟩, ⟨26, true, (22877/200000)⟩, ⟨389, true, (408317/1000000)⟩, ⟨247, true, (365591/1000000)⟩, ⟨245, true, (17929/40000)⟩, ⟨56, true, (79943/200000)⟩, ⟨38, true, (157243/500000)⟩, ⟨289, true, (355221/500000)⟩, ⟨249, true, (355221/500000)⟩, ⟨35, true, (90411/125000)⟩, ⟨78, true, (293461/1000000)⟩, ⟨67, true, (42743/200000)⟩, ⟨37, true, (450293/1000000)⟩, ⟨456, true, (10489/40000)⟩, ⟨179, true, (125081/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨135, false, (164283/200000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 57, 58, 59, 64, 67, 69, 70, 71, 73, 74, 75, 77, 83, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 66, [5, 62], ⟨589, true, (13831/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 101, 33, 46, 51, 102, 94], ⟨368, true, (25701/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [83, 100, 107, 41, 15, 50], ⟨457, true, (16331/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 46, 106, 48, 4, 100, 26], ⟨167, true, (21831/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [81, 46, 53, 110, 19, 22], ⟨16, true, (42587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [82, 47, 54, 111, 19, 33], ⟨69, true, (12777/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [83, 48, 55, 112, 80, 11], ⟨369, false, (269979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [84, 45, 112, 63, 82, 70], ⟨378, false, (189373/500000)⟩⟩]
def state65 : List Endpoint := [⟨378, false, (189373/500000)⟩, ⟨369, false, (269979/1000000)⟩, ⟨69, true, (12777/50000)⟩, ⟨16, true, (42587/200000)⟩, ⟨167, true, (21831/125000)⟩, ⟨457, true, (16331/125000)⟩, ⟨368, true, (25701/200000)⟩, ⟨589, true, (13831/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [85, 46, 113, 64, 26, 100], ⟨157, true, (25957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 100, 4, 115, 43, 102, 49], ⟨468, true, (15753/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 101, 5, 116, 46, 100, 68], ⟨679, true, (55899/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 8, 116, 36, 115, 15, 97], ⟨179, true, (15647/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [29, 97, 67, 117, 85, 44], ⟨47, false, (394341/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [30, 98, 68, 118, 28, 77, 104], ⟨137, false, (88443/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 99, 69, 119, 48, 103, 4], ⟨478, true, (118763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [87, 98, 51, 69, 95, 94], ⟨27, false, (415041/1000000)⟩⟩]
def state66 : List Endpoint := [⟨27, false, (415041/1000000)⟩, ⟨478, true, (118763/1000000)⟩, ⟨137, false, (88443/200000)⟩, ⟨47, false, (394341/1000000)⟩, ⟨179, true, (15647/125000)⟩, ⟨679, true, (55899/500000)⟩, ⟨468, true, (15753/125000)⟩, ⟨157, true, (25957/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 107, 60, 118, 68, 22, 20], ⟨469, true, (203607/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 108, 61, 119, 68, 63, 20], ⟨689, true, (423431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [88, 75, 117, 118, 39, 38], ⟨26, true, (29201/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [89, 76, 118, 119, 29, 28], ⟨126, true, (37201/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [90, 77, 119, 120, 72, 28], ⟨269, true, (154681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [90, 4, 0, 121, 62, 72], ⟨268, true, (50313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 55, 57, 69, 123, 115, 68], ⟨378, true, (225039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [90, 45, 1, 3, 70, 110, 8], ⟨467, true, (11479/62500)⟩⟩]
def state67 : List Endpoint := [⟨467, true, (11479/62500)⟩, ⟨378, true, (225039/1000000)⟩, ⟨268, true, (50313/500000)⟩, ⟨269, true, (154681/1000000)⟩, ⟨126, true, (37201/250000)⟩, ⟨26, true, (29201/250000)⟩, ⟨689, true, (423431/1000000)⟩, ⟨469, true, (203607/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [90, 6, 3, 2, 72, 113, 112], ⟨456, true, (66321/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [91, 108, 60, 32, 73, 114, 113], ⟨457, true, (130839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [87, 17, 113, 0, 45, 79, 41], ⟨37, true, (14303/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [88, 18, 114, 1, 59, 76, 22], ⟨67, true, (109561/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [89, 19, 115, 2, 55, 70, 119], ⟨367, true, (124019/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [89, 17, 62, 116, 63, 59, 40], ⟨78, true, (307809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [90, 18, 63, 117, 20, 52, 12], ⟨678, true, (8527/40000)⟩⟩, ⟨.polynomial 69, [2, 116], ⟨35, true, (723869/1000000)⟩⟩]
def state68 : List Endpoint := [⟨35, true, (723869/1000000)⟩, ⟨678, true, (8527/40000)⟩, ⟨78, true, (307809/1000000)⟩, ⟨367, true, (124019/1000000)⟩, ⟨67, true, (109561/500000)⟩, ⟨37, true, (14303/31250)⟩, ⟨457, true, (130839/1000000)⟩, ⟨456, true, (66321/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨35, true, (723869/1000000)⟩, ⟨678, true, (8527/40000)⟩, ⟨78, true, (307809/1000000)⟩, ⟨367, true, (124019/1000000)⟩, ⟨67, true, (109561/500000)⟩, ⟨37, true, (14303/31250)⟩, ⟨457, true, (130839/1000000)⟩, ⟨456, true, (66321/250000)⟩, ⟨467, true, (11479/62500)⟩, ⟨378, true, (225039/1000000)⟩, ⟨268, true, (50313/500000)⟩, ⟨269, true, (154681/1000000)⟩, ⟨26, true, (29201/250000)⟩, ⟨689, true, (423431/1000000)⟩, ⟨469, true, (203607/500000)⟩, ⟨27, false, (415041/1000000)⟩, ⟨478, true, (118763/1000000)⟩, ⟨137, false, (88443/200000)⟩, ⟨47, false, (394341/1000000)⟩, ⟨179, true, (15647/125000)⟩, ⟨679, true, (55899/500000)⟩, ⟨468, true, (15753/125000)⟩, ⟨157, true, (25957/250000)⟩, ⟨378, false, (189373/500000)⟩, ⟨369, false, (269979/1000000)⟩, ⟨69, true, (12777/50000)⟩, ⟨16, true, (42587/200000)⟩, ⟨167, true, (21831/125000)⟩, ⟨368, true, (25701/200000)⟩, ⟨589, true, (13831/100000)⟩, ⟨234, true, (36769/250000)⟩, ⟨17, true, (18073/100000)⟩, ⟨29, true, (80231/500000)⟩, ⟨259, true, (360901/1000000)⟩, ⟨49, true, (118679/250000)⟩, ⟨356, false, (3287/10000)⟩, ⟨25, true, (440043/1000000)⟩, ⟨178, true, (137589/1000000)⟩, ⟨347, true, (11713/50000)⟩, ⟨47, true, (190153/1000000)⟩, ⟨129, true, (145523/1000000)⟩, ⟨346, true, (7121/50000)⟩, ⟨59, true, (164767/1000000)⟩, ⟨369, true, (14289/100000)⟩, ⟨14, true, (9639/31250)⟩, ⟨46, true, (6463/40000)⟩, ⟨479, true, (10201/100000)⟩, ⟨79, true, (182553/1000000)⟩, ⟨578, true, (78029/500000)⟩, ⟨248, true, (140811/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨345, true, (35717/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 40, 44, 48, 52, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 68, 69, 73, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 70, [86, 20], ⟨249, true, (22239/31250)⟩⟩, ⟨.polynomial 71, [87, 21], ⟨289, true, (22239/31250)⟩⟩, ⟨.polynomial 72, [14, 47, 92], ⟨24, true, (371379/1000000)⟩⟩, ⟨.polynomial 122, [70, 8, 98], ⟨357, false, (270719/1000000)⟩⟩, ⟨.polynomial 74, [100, 30, 85], ⟨13, true, (79787/200000)⟩⟩, ⟨.polynomial 75, [101, 98, 33], ⟨38, true, (62901/200000)⟩⟩, ⟨.polynomial 110, [102, 31, 49], ⟨39, true, (49143/100000)⟩⟩, ⟨.polynomial 111, [46, 102, 13], ⟨45, true, (51749/125000)⟩⟩]
def state69 : List Endpoint := [⟨45, true, (51749/125000)⟩, ⟨39, true, (49143/100000)⟩, ⟨38, true, (62901/200000)⟩, ⟨13, true, (79787/200000)⟩, ⟨357, false, (270719/1000000)⟩, ⟨24, true, (371379/1000000)⟩, ⟨289, true, (22239/31250)⟩, ⟨249, true, (22239/31250)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 76, [103, 12, 83], ⟨56, true, (202561/500000)⟩⟩, ⟨.polynomial 112, [104, 11, 57], ⟨58, true, (556867/1000000)⟩⟩, ⟨.polynomial 113, [12, 57, 83], ⟨89, true, (291681/500000)⟩⟩, ⟨.polynomial 77, [103, 97, 14], ⟨237, true, (310019/1000000)⟩⟩, ⟨.polynomial 123, [104, 23, 55], ⟨239, true, (390571/1000000)⟩⟩, ⟨.polynomial 2, [103, 102, 20], ⟨245, true, (112821/250000)⟩⟩, ⟨.polynomial 78, [104, 100, 22], ⟨247, true, (5776/15625)⟩⟩, ⟨.polynomial 80, [101, 25, 16], ⟨278, true, (406801/1000000)⟩⟩]
def state70 : List Endpoint := [⟨278, true, (406801/1000000)⟩, ⟨247, true, (5776/15625)⟩, ⟨245, true, (112821/250000)⟩, ⟨239, true, (390571/1000000)⟩, ⟨237, true, (310019/1000000)⟩, ⟨89, true, (291681/500000)⟩, ⟨58, true, (556867/1000000)⟩, ⟨56, true, (202561/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 81, [25, 96, 89], ⟨389, true, (411039/1000000)⟩⟩, ⟨.polynomial 82, [23, 94, 39], ⟨145, true, (327667/1000000)⟩⟩, ⟨.polynomial 83, [95, 64, 37], ⟨149, true, (160093/500000)⟩⟩, ⟨.polynomial 84, [41, 94, 46], ⟨156, true, (92869/250000)⟩⟩, ⟨.polynomial 86, [57, 39, 93], ⟨189, true, (71153/200000)⟩⟩, ⟨.polynomial 87, [21, 115, 16, 63, 85], ⟨15, true, (85789/500000)⟩⟩, ⟨.polynomial 130, [118, 64, 15, 13, 89], ⟨69, true, (65257/250000)⟩⟩, ⟨.polynomial 88, [20, 112, 59, 113, 83], ⟨26, true, (117153/1000000)⟩⟩]
def state71 : List Endpoint := [⟨26, true, (117153/1000000)⟩, ⟨69, true, (65257/250000)⟩, ⟨15, true, (85789/500000)⟩, ⟨189, true, (71153/200000)⟩, ⟨156, true, (92869/250000)⟩, ⟨149, true, (160093/500000)⟩, ⟨145, true, (327667/1000000)⟩, ⟨389, true, (411039/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 6, [114, 57, 23, 113, 84], ⟨269, true, (30971/200000)⟩⟩, ⟨.polynomial 89, [115, 23, 74, 0, 84], ⟨268, true, (50391/500000)⟩⟩, ⟨.polynomial 9, [26, 107, 122, 108, 92], ⟨356, true, (51307/250000)⟩⟩, ⟨.polynomial 11, [57, 106, 13, 110, 82], ⟨248, true, (141599/1000000)⟩⟩, ⟨.polynomial 13, [112, 107, 111, 10, 83], ⟨148, true, (4887/25000)⟩⟩, ⟨.polynomial 14, [21, 117, 124, 15, 100], ⟨457, true, (65597/500000)⟩⟩, ⟨.polynomial 92, [126, 10, 21, 111, 65], ⟨16, true, (8789/40000)⟩⟩, ⟨.polynomial 126, [36, 119, 126, 19, 27], ⟨27, true, (65933/250000)⟩⟩]
def state72 : List Endpoint := [⟨27, true, (65933/250000)⟩, ⟨16, true, (8789/40000)⟩, ⟨457, true, (65597/500000)⟩, ⟨148, true, (4887/25000)⟩, ⟨248, true, (141599/1000000)⟩, ⟨356, true, (51307/250000)⟩, ⟨268, true, (50391/500000)⟩, ⟨269, true, (30971/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 126, [37, 120, 127, 20, 47], ⟨357, true, (6881/40000)⟩⟩, ⟨.polynomial 93, [128, 17, 35, 121, 48], ⟨578, true, (1281/8000)⟩⟩, ⟨.polynomial 127, [39, 107, 36, 114, 57], ⟨79, true, (187967/1000000)⟩⟩, ⟨.polynomial 94, [23, 108, 19, 115, 58], ⟨279, true, (176013/1000000)⟩⟩, ⟨.polynomial 18, [30, 115, 26, 119, 90], ⟨48, true, (209731/1000000)⟩⟩, ⟨.polynomial 95, [120, 66, 20, 116, 91], ⟨489, true, (132223/1000000)⟩⟩, ⟨.polynomial 22, [37, 111, 2, 0, 94], ⟨479, true, (102463/1000000)⟩⟩, ⟨.polynomial 25, [124, 132, 118, 135, 122, 30, 93], ⟨46, true, (40719/250000)⟩⟩]
def state73 : List Endpoint := [⟨46, true, (40719/250000)⟩, ⟨479, true, (102463/1000000)⟩, ⟨489, true, (132223/1000000)⟩, ⟨48, true, (209731/1000000)⟩, ⟨279, true, (176013/1000000)⟩, ⟨79, true, (187967/1000000)⟩, ⟨578, true, (1281/8000)⟩, ⟨357, true, (6881/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨46, true, (40719/250000)⟩, ⟨479, true, (102463/1000000)⟩, ⟨489, true, (132223/1000000)⟩, ⟨48, true, (209731/1000000)⟩, ⟨279, true, (176013/1000000)⟩, ⟨79, true, (187967/1000000)⟩, ⟨578, true, (1281/8000)⟩, ⟨357, true, (6881/40000)⟩, ⟨27, true, (65933/250000)⟩, ⟨16, true, (8789/40000)⟩, ⟨457, true, (65597/500000)⟩, ⟨148, true, (4887/25000)⟩, ⟨248, true, (141599/1000000)⟩, ⟨356, true, (51307/250000)⟩, ⟨268, true, (50391/500000)⟩, ⟨26, true, (117153/1000000)⟩, ⟨69, true, (65257/250000)⟩, ⟨15, true, (85789/500000)⟩, ⟨189, true, (71153/200000)⟩, ⟨149, true, (160093/500000)⟩, ⟨389, true, (411039/1000000)⟩, ⟨247, true, (5776/15625)⟩, ⟨245, true, (112821/250000)⟩, ⟨239, true, (390571/1000000)⟩, ⟨237, true, (310019/1000000)⟩, ⟨89, true, (291681/500000)⟩, ⟨56, true, (202561/500000)⟩, ⟨39, true, (49143/100000)⟩, ⟨38, true, (62901/200000)⟩, ⟨13, true, (79787/200000)⟩, ⟨289, true, (22239/31250)⟩, ⟨249, true, (22239/31250)⟩, ⟨35, true, (723869/1000000)⟩, ⟨678, true, (8527/40000)⟩, ⟨78, true, (307809/1000000)⟩, ⟨67, true, (109561/500000)⟩, ⟨37, true, (14303/31250)⟩, ⟨456, true, (66321/250000)⟩, ⟨689, true, (423431/1000000)⟩, ⟨469, true, (203607/500000)⟩, ⟨478, true, (118763/1000000)⟩, ⟨137, false, (88443/200000)⟩, ⟨47, false, (394341/1000000)⟩, ⟨179, true, (15647/125000)⟩, ⟨468, true, (15753/125000)⟩, ⟨369, false, (269979/1000000)⟩, ⟨368, true, (25701/200000)⟩, ⟨17, true, (18073/100000)⟩, ⟨29, true, (80231/500000)⟩, ⟨49, true, (118679/250000)⟩, ⟨25, true, (440043/1000000)⟩, ⟨347, true, (11713/50000)⟩, ⟨129, true, (145523/1000000)⟩, ⟨346, true, (7121/50000)⟩, ⟨14, true, (9639/31250)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 25, 26, 27, 28, 29, 31, 33, 34, 35, 38, 39, 40, 41, 42, 44, 45, 47, 53, 54, 56, 57, 58, 59, 61, 64, 68, 71, 72, 74, 76, 78, 80, 81, 84, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 132, [54, 92, 82, 50, 47, 22, 63], ⟨47, true, (195799/1000000)⟩⟩, ⟨.polynomial 133, [88, 16, 18, 97, 30, 94, 73], ⟨126, true, (75373/500000)⟩⟩, ⟨.polynomial 115, [21, 102, 100, 55, 51, 88, 47], ⟨14, true, (1009/3125)⟩⟩, ⟨.polynomial 98, [21, 103, 28, 89, 101, 49, 48], ⟨18, true, (45971/125000)⟩⟩, ⟨.polynomial 100, [22, 100, 34, 90, 56, 50, 66], ⟨369, true, (28761/200000)⟩⟩, ⟨.polynomial 101, [22, 90, 86, 41, 103, 12, 46], ⟨59, true, (168517/1000000)⟩⟩, ⟨.polynomial 128, [101, 45, 26, 100, 29, 50, 67], ⟨346, true, (143541/1000000)⟩⟩, ⟨.polynomial 102, [108, 8, 105, 28, 55, 89, 49], ⟨129, true, (149187/1000000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (149187/1000000)⟩, ⟨346, true, (143541/1000000)⟩, ⟨59, true, (168517/1000000)⟩, ⟨369, true, (28761/200000)⟩, ⟨18, true, (45971/125000)⟩, ⟨14, true, (1009/3125)⟩, ⟨126, true, (75373/500000)⟩, ⟨47, true, (195799/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 116, [37, 9, 106, 59, 35, 90, 50], ⟨139, true, (687/2500)⟩⟩, ⟨.polynomial 129, [104, 10, 29, 30, 32, 49, 70], ⟨347, true, (47617/200000)⟩⟩, ⟨.polynomial 37, [22, 53, 12, 101, 40, 92, 74], ⟨178, true, (69047/500000)⟩⟩, ⟨.polynomial 117, [40, 49, 2, 108, 109, 57, 80], ⟨168, true, (66551/250000)⟩⟩, ⟨.polynomial 39, [27, 12, 106], ⟨24, true, (373029/1000000)⟩⟩, ⟨.polynomial 40, [21, 112, 105], ⟨25, true, (112433/250000)⟩⟩, ⟨.polynomial 41, [114, 14, 7], ⟨34, true, (399417/1000000)⟩⟩, ⟨.polynomial 131, [87, 44, 102], ⟨15, true, (181579/1000000)⟩⟩]
def state75 : List Endpoint := [⟨15, true, (181579/1000000)⟩, ⟨34, true, (399417/1000000)⟩, ⟨25, true, (112433/250000)⟩, ⟨24, true, (373029/1000000)⟩, ⟨168, true, (66551/250000)⟩, ⟨178, true, (69047/500000)⟩, ⟨347, true, (47617/200000)⟩, ⟨139, true, (687/2500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 42, [88, 116, 29], ⟨56, false, (523187/1000000)⟩⟩, ⟨.polynomial 42, [89, 117, 43], ⟨356, false, (323293/1000000)⟩⟩, ⟨.polynomial 43, [90, 117, 25], ⟨37, false, (55639/100000)⟩⟩, ⟨.polynomial 44, [119, 28, 105], ⟨13, true, (16229/40000)⟩⟩, ⟨.polynomial 104, [120, 36, 15], ⟨39, true, (497833/1000000)⟩⟩, ⟨.polynomial 46, [20, 120, 31], ⟨45, true, (419993/1000000)⟩⟩, ⟨.polynomial 107, [56, 27, 100], ⟨89, true, (73597/125000)⟩⟩, ⟨.polynomial 52, [115, 27, 102], ⟨259, true, (362013/1000000)⟩⟩]
def state76 : List Endpoint := [⟨259, true, (362013/1000000)⟩, ⟨89, true, (73597/125000)⟩, ⟨45, true, (419993/1000000)⟩, ⟨39, true, (497833/1000000)⟩, ⟨13, true, (16229/40000)⟩, ⟨37, false, (55639/100000)⟩, ⟨356, false, (323293/1000000)⟩, ⟨56, false, (523187/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 53, [114, 38, 57], ⟨278, true, (406957/1000000)⟩⟩, ⟨.polynomial 120, [0, 86, 103], ⟨279, false, (74619/200000)⟩⟩, ⟨.polynomial 54, [16, 111, 27], ⟨349, true, (108387/250000)⟩⟩, ⟨.polynomial 55, [34, 112, 106], ⟨359, true, (14321/40000)⟩⟩, ⟨.polynomial 58, [110, 29, 71], ⟨149, true, (320639/1000000)⟩⟩, ⟨.polynomial 59, [18, 72, 107], ⟨189, true, (35627/100000)⟩⟩, ⟨.polynomial 121, [38, 4], ⟨29, true, (167547/1000000)⟩⟩, ⟨.polynomial 63, [11, 12], ⟨17, true, (92529/500000)⟩⟩]
def state77 : List Endpoint := [⟨17, true, (92529/500000)⟩, ⟨29, true, (167547/1000000)⟩, ⟨189, true, (35627/100000)⟩, ⟨149, true, (320639/1000000)⟩, ⟨359, true, (14321/40000)⟩, ⟨349, true, (108387/250000)⟩, ⟨279, false, (74619/200000)⟩, ⟨278, true, (406957/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨17, true, (92529/500000)⟩, ⟨29, true, (167547/1000000)⟩, ⟨189, true, (35627/100000)⟩, ⟨149, true, (320639/1000000)⟩, ⟨359, true, (14321/40000)⟩, ⟨349, true, (108387/250000)⟩, ⟨259, true, (362013/1000000)⟩, ⟨89, true, (73597/125000)⟩, ⟨45, true, (419993/1000000)⟩, ⟨39, true, (497833/1000000)⟩, ⟨13, true, (16229/40000)⟩, ⟨356, false, (323293/1000000)⟩, ⟨56, false, (523187/1000000)⟩, ⟨15, true, (181579/1000000)⟩, ⟨34, true, (399417/1000000)⟩, ⟨25, true, (112433/250000)⟩, ⟨24, true, (373029/1000000)⟩, ⟨168, true, (66551/250000)⟩, ⟨178, true, (69047/500000)⟩, ⟨347, true, (47617/200000)⟩, ⟨129, true, (149187/1000000)⟩, ⟨346, true, (143541/1000000)⟩, ⟨59, true, (168517/1000000)⟩, ⟨369, true, (28761/200000)⟩, ⟨18, true, (45971/125000)⟩, ⟨14, true, (1009/3125)⟩, ⟨126, true, (75373/500000)⟩, ⟨47, true, (195799/1000000)⟩, ⟨46, true, (40719/250000)⟩, ⟨479, true, (102463/1000000)⟩, ⟨48, true, (209731/1000000)⟩, ⟨279, true, (176013/1000000)⟩, ⟨79, true, (187967/1000000)⟩, ⟨578, true, (1281/8000)⟩, ⟨357, true, (6881/40000)⟩, ⟨27, true, (65933/250000)⟩, ⟨148, true, (4887/25000)⟩, ⟨248, true, (141599/1000000)⟩, ⟨356, true, (51307/250000)⟩, ⟨268, true, (50391/500000)⟩, ⟨26, true, (117153/1000000)⟩, ⟨389, true, (411039/1000000)⟩, ⟨247, true, (5776/15625)⟩, ⟨245, true, (112821/250000)⟩, ⟨237, true, (310019/1000000)⟩, ⟨56, true, (202561/500000)⟩, ⟨38, true, (62901/200000)⟩, ⟨289, true, (22239/31250)⟩, ⟨249, true, (22239/31250)⟩, ⟨35, true, (723869/1000000)⟩, ⟨78, true, (307809/1000000)⟩, ⟨67, true, (109561/500000)⟩, ⟨37, true, (14303/31250)⟩, ⟨456, true, (66321/250000)⟩, ⟨179, true, (15647/125000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨24, false, (290074556451/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 52, 53, 54, 56, 58, 60, 62, 63, 64, 66, 67, 68, 69, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 109, [44, 55], ⟨234, true, (18419/125000)⟩⟩, ⟨.polynomial 134, [54, 12], ⟨345, true, (181447/1000000)⟩⟩, ⟨.polynomial 66, [6, 60], ⟨589, true, (69509/500000)⟩⟩, ⟨.polynomial 135, [1], ⟨135, false, (818553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 98, 32, 44, 50, 99, 92], ⟨368, true, (32127/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [81, 97, 104, 40, 13, 48], ⟨457, true, (16513/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 45, 103, 46, 6, 97, 24], ⟨167, true, (43979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [79, 45, 52, 107, 17, 20], ⟨16, true, (220661/1000000)⟩⟩]
def state78 : List Endpoint := [⟨16, true, (220661/1000000)⟩, ⟨167, true, (43979/250000)⟩, ⟨457, true, (16513/125000)⟩, ⟨368, true, (32127/250000)⟩, ⟨135, false, (818553/1000000)⟩, ⟨589, true, (69509/500000)⟩, ⟨345, true, (181447/1000000)⟩, ⟨234, true, (18419/125000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [80, 46, 53, 108, 17, 30], ⟨69, true, (26461/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [81, 47, 54, 109, 78, 13], ⟨369, false, (66167/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [82, 44, 109, 62, 80, 69], ⟨378, false, (75557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 45, 110, 63, 24, 98], ⟨157, true, (53209/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 98, 4, 112, 42, 100, 48], ⟨468, true, (63439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 99, 5, 113, 45, 98, 67], ⟨679, true, (112649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [82, 8, 113, 41, 112, 17, 95], ⟨179, true, (62627/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [27, 95, 66, 114, 83, 43], ⟨47, false, (78813/200000)⟩⟩]
def state79 : List Endpoint := [⟨47, false, (78813/200000)⟩, ⟨179, true, (62627/500000)⟩, ⟨679, true, (112649/1000000)⟩, ⟨468, true, (63439/500000)⟩, ⟨157, true, (53209/500000)⟩, ⟨378, false, (75557/200000)⟩, ⟨369, false, (66167/250000)⟩, ⟨69, true, (26461/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [28, 96, 67, 115, 26, 12, 102], ⟨137, false, (87779/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 97, 68, 116, 47, 101, 4], ⟨478, true, (119771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [85, 96, 50, 68, 93, 92], ⟨27, false, (414977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 105, 45, 115, 67, 24, 22], ⟨469, true, (409391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [86, 106, 46, 116, 67, 61, 22], ⟨689, true, (212471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [86, 74, 114, 115, 37, 36], ⟨26, true, (118791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [87, 75, 115, 116, 70, 28], ⟨269, true, (19377/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [87, 3, 0, 117, 60, 70], ⟨268, true, (25237/250000)⟩⟩]
def state80 : List Endpoint := [⟨268, true, (25237/250000)⟩, ⟨269, true, (19377/125000)⟩, ⟨26, true, (118791/1000000)⟩, ⟨689, true, (212471/500000)⟩, ⟨469, true, (409391/1000000)⟩, ⟨27, false, (414977/1000000)⟩, ⟨478, true, (119771/1000000)⟩, ⟨137, false, (87779/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 53, 55, 66, 119, 112, 65], ⟨378, true, (113831/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [87, 42, 1, 51, 67, 107, 7], ⟨467, true, (187697/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [87, 5, 3, 2, 69, 110, 109], ⟨456, true, (66847/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [84, 15, 109, 21, 41, 76, 37], ⟨37, true, (461231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [85, 16, 110, 22, 56, 73, 20], ⟨67, true, (111503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [86, 17, 111, 23, 50, 67, 115], ⟨367, true, (124529/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [86, 15, 59, 112, 60, 54, 37], ⟨78, true, (318547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [87, 16, 60, 113, 18, 48, 10], ⟨678, true, (53927/250000)⟩⟩]
def state81 : List Endpoint := [⟨678, true, (53927/250000)⟩, ⟨78, true, (318547/1000000)⟩, ⟨367, true, (124529/1000000)⟩, ⟨67, true, (111503/500000)⟩, ⟨37, true, (461231/1000000)⟩, ⟨456, true, (66847/250000)⟩, ⟨467, true, (187697/1000000)⟩, ⟨378, true, (113831/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨678, true, (53927/250000)⟩, ⟨78, true, (318547/1000000)⟩, ⟨367, true, (124529/1000000)⟩, ⟨67, true, (111503/500000)⟩, ⟨37, true, (461231/1000000)⟩, ⟨456, true, (66847/250000)⟩, ⟨467, true, (187697/1000000)⟩, ⟨378, true, (113831/500000)⟩, ⟨268, true, (25237/250000)⟩, ⟨269, true, (19377/125000)⟩, ⟨26, true, (118791/1000000)⟩, ⟨689, true, (212471/500000)⟩, ⟨469, true, (409391/1000000)⟩, ⟨27, false, (414977/1000000)⟩, ⟨478, true, (119771/1000000)⟩, ⟨137, false, (87779/200000)⟩, ⟨47, false, (78813/200000)⟩, ⟨179, true, (62627/500000)⟩, ⟨679, true, (112649/1000000)⟩, ⟨468, true, (63439/500000)⟩, ⟨157, true, (53209/500000)⟩, ⟨378, false, (75557/200000)⟩, ⟨369, false, (66167/250000)⟩, ⟨69, true, (26461/100000)⟩, ⟨16, true, (220661/1000000)⟩, ⟨167, true, (43979/250000)⟩, ⟨457, true, (16513/125000)⟩, ⟨368, true, (32127/250000)⟩, ⟨589, true, (69509/500000)⟩, ⟨345, true, (181447/1000000)⟩, ⟨234, true, (18419/125000)⟩, ⟨17, true, (92529/500000)⟩, ⟨29, true, (167547/1000000)⟩, ⟨259, true, (362013/1000000)⟩, ⟨356, false, (323293/1000000)⟩, ⟨15, true, (181579/1000000)⟩, ⟨25, true, (112433/250000)⟩, ⟨178, true, (69047/500000)⟩, ⟨347, true, (47617/200000)⟩, ⟨129, true, (149187/1000000)⟩, ⟨59, true, (168517/1000000)⟩, ⟨369, true, (28761/200000)⟩, ⟨14, true, (1009/3125)⟩, ⟨47, true, (195799/1000000)⟩, ⟨46, true, (40719/250000)⟩, ⟨79, true, (187967/1000000)⟩, ⟨578, true, (1281/8000)⟩, ⟨357, true, (6881/40000)⟩, ⟨248, true, (141599/1000000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 38, 43, 45, 47, 50, 51, 52, 54, 55, 57, 59, 60, 64, 65, 66, 69, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 70, [83, 18], ⟨249, true, (712499/1000000)⟩⟩, ⟨.polynomial 71, [84, 19], ⟨289, true, (712499/1000000)⟩⟩, ⟨.polynomial 72, [12, 46, 89], ⟨24, true, (374667/1000000)⟩⟩, ⟨.polynomial 122, [7, 95, 50], ⟨35, true, (45391/62500)⟩⟩, ⟨.polynomial 122, [70, 8, 96], ⟨357, false, (16699/62500)⟩⟩, ⟨.polynomial 74, [98, 29, 84], ⟨13, true, (406661/1000000)⟩⟩, ⟨.polynomial 75, [99, 96, 33], ⟨38, true, (78627/250000)⟩⟩, ⟨.polynomial 110, [100, 30, 48], ⟨39, true, (100283/200000)⟩⟩]
def state82 : List Endpoint := [⟨39, true, (100283/200000)⟩, ⟨38, true, (78627/250000)⟩, ⟨13, true, (406661/1000000)⟩, ⟨357, false, (16699/62500)⟩, ⟨35, true, (45391/62500)⟩, ⟨24, true, (374667/1000000)⟩, ⟨289, true, (712499/1000000)⟩, ⟨249, true, (712499/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 111, [51, 100, 34], ⟨45, true, (420903/1000000)⟩⟩, ⟨.polynomial 76, [101, 12, 82], ⟨56, true, (204503/500000)⟩⟩, ⟨.polynomial 112, [102, 11, 56], ⟨58, true, (71459/125000)⟩⟩, ⟨.polynomial 113, [12, 56, 82], ⟨89, true, (299757/500000)⟩⟩, ⟨.polynomial 77, [101, 95, 14], ⟨237, true, (310529/1000000)⟩⟩, ⟨.polynomial 123, [102, 22, 54], ⟨239, true, (391821/1000000)⟩⟩, ⟨.polynomial 2, [101, 100, 19], ⟨245, true, (113347/250000)⟩⟩, ⟨.polynomial 78, [102, 98, 21], ⟨247, true, (373697/1000000)⟩⟩]
def state83 : List Endpoint := [⟨247, true, (373697/1000000)⟩, ⟨245, true, (113347/250000)⟩, ⟨239, true, (391821/1000000)⟩, ⟨237, true, (310529/1000000)⟩, ⟨89, true, (299757/500000)⟩, ⟨58, true, (71459/125000)⟩, ⟨56, true, (204503/500000)⟩, ⟨45, true, (420903/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 80, [99, 24, 16], ⟨278, true, (51207/125000)⟩⟩, ⟨.polynomial 81, [24, 95, 88], ⟨389, true, (206831/500000)⟩⟩, ⟨.polynomial 82, [44, 93, 38], ⟨145, true, (165761/500000)⟩⟩, ⟨.polynomial 84, [39, 92, 44], ⟨156, true, (187667/500000)⟩⟩, ⟨.polynomial 86, [57, 37, 91], ⟨189, true, (89087/250000)⟩⟩, ⟨.polynomial 130, [114, 61, 13, 11, 87], ⟨69, true, (67187/250000)⟩⟩, ⟨.polynomial 88, [19, 108, 58, 109, 81], ⟨26, true, (119027/1000000)⟩⟩, ⟨.polynomial 6, [110, 56, 22, 109, 82], ⟨269, true, (155139/1000000)⟩⟩]
def state84 : List Endpoint := [⟨269, true, (155139/1000000)⟩, ⟨26, true, (119027/1000000)⟩, ⟨69, true, (67187/250000)⟩, ⟨189, true, (89087/250000)⟩, ⟨156, true, (187667/500000)⟩, ⟨145, true, (165761/500000)⟩, ⟨389, true, (206831/500000)⟩, ⟨278, true, (51207/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 89, [111, 22, 72, 0, 82], ⟨268, true, (101059/1000000)⟩⟩, ⟨.polynomial 9, [21, 104, 118, 105, 90], ⟨356, true, (205597/1000000)⟩⟩, ⟨.polynomial 11, [56, 103, 11, 107, 80], ⟨248, true, (71081/500000)⟩⟩, ⟨.polynomial 13, [109, 104, 108, 8, 81], ⟨148, true, (24549/125000)⟩⟩, ⟨.polynomial 14, [19, 113, 120, 13, 98], ⟨457, true, (132561/1000000)⟩⟩, ⟨.polynomial 92, [122, 9, 19, 108, 63], ⟨16, true, (112813/500000)⟩⟩, ⟨.polynomial 126, [34, 115, 122, 17, 25], ⟨27, true, (26863/100000)⟩⟩, ⟨.polynomial 126, [35, 116, 123, 18, 44], ⟨357, true, (86479/500000)⟩⟩]
def state85 : List Endpoint := [⟨357, true, (86479/500000)⟩, ⟨27, true, (26863/100000)⟩, ⟨16, true, (112813/500000)⟩, ⟨457, true, (132561/1000000)⟩, ⟨148, true, (24549/125000)⟩, ⟨248, true, (71081/500000)⟩, ⟨356, true, (205597/1000000)⟩, ⟨268, true, (101059/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 93, [124, 15, 33, 117, 45], ⟨578, true, (40799/250000)⟩⟩, ⟨.polynomial 127, [37, 104, 34, 111, 54], ⟨79, true, (191959/1000000)⟩⟩, ⟨.polynomial 94, [21, 105, 17, 112, 55], ⟨279, true, (177289/1000000)⟩⟩, ⟨.polynomial 18, [28, 112, 24, 116, 88], ⟨48, true, (42659/200000)⟩⟩, ⟨.polynomial 95, [117, 64, 18, 113, 89], ⟨489, true, (4157/31250)⟩⟩, ⟨.polynomial 22, [36, 108, 2, 0, 92], ⟨479, true, (10291/100000)⟩⟩, ⟨.polynomial 136, [113, 27, 52, 73, 10, 130, 100], ⟨178, true, (141961/1000000)⟩⟩, ⟨.polynomial 25, [68, 129, 116, 132, 120, 29, 92], ⟨46, true, (329/2000)⟩⟩]
def state86 : List Endpoint := [⟨46, true, (329/2000)⟩, ⟨178, true, (141961/1000000)⟩, ⟨479, true, (10291/100000)⟩, ⟨489, true, (4157/31250)⟩, ⟨48, true, (42659/200000)⟩, ⟨279, true, (177289/1000000)⟩, ⟨79, true, (191959/1000000)⟩, ⟨578, true, (40799/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨46, true, (329/2000)⟩, ⟨178, true, (141961/1000000)⟩, ⟨479, true, (10291/100000)⟩, ⟨48, true, (42659/200000)⟩, ⟨279, true, (177289/1000000)⟩, ⟨79, true, (191959/1000000)⟩, ⟨578, true, (40799/250000)⟩, ⟨357, true, (86479/500000)⟩, ⟨27, true, (26863/100000)⟩, ⟨16, true, (112813/500000)⟩, ⟨457, true, (132561/1000000)⟩, ⟨148, true, (24549/125000)⟩, ⟨248, true, (71081/500000)⟩, ⟨356, true, (205597/1000000)⟩, ⟨268, true, (101059/1000000)⟩, ⟨26, true, (119027/1000000)⟩, ⟨69, true, (67187/250000)⟩, ⟨189, true, (89087/250000)⟩, ⟨389, true, (206831/500000)⟩, ⟨247, true, (373697/1000000)⟩, ⟨245, true, (113347/250000)⟩, ⟨239, true, (391821/1000000)⟩, ⟨237, true, (310529/1000000)⟩, ⟨89, true, (299757/500000)⟩, ⟨56, true, (204503/500000)⟩, ⟨39, true, (100283/200000)⟩, ⟨38, true, (78627/250000)⟩, ⟨13, true, (406661/1000000)⟩, ⟨289, true, (712499/1000000)⟩, ⟨249, true, (712499/1000000)⟩, ⟨78, true, (318547/1000000)⟩, ⟨67, true, (111503/500000)⟩, ⟨37, true, (461231/1000000)⟩, ⟨456, true, (66847/250000)⟩, ⟨378, true, (113831/500000)⟩, ⟨689, true, (212471/500000)⟩, ⟨469, true, (409391/1000000)⟩, ⟨478, true, (119771/1000000)⟩, ⟨137, false, (87779/200000)⟩, ⟨47, false, (78813/200000)⟩, ⟨179, true, (62627/500000)⟩, ⟨468, true, (63439/500000)⟩, ⟨369, false, (66167/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨17, true, (92529/500000)⟩, ⟨29, true, (167547/1000000)⟩, ⟨15, true, (181579/1000000)⟩, ⟨25, true, (112433/250000)⟩, ⟨347, true, (47617/200000)⟩, ⟨129, true, (149187/1000000)⟩, ⟨14, true, (1009/3125)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨125, false, (48254168743/62500000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 38, 39, 41, 43, 44, 45, 47, 51, 52, 54, 55, 56, 57, 59, 62, 67, 71, 72, 75, 76, 78, 79, 82, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 132, [50, 87, 77, 47, 44, 20, 59], ⟨47, true, (201739/1000000)⟩⟩, ⟨.polynomial 133, [83, 16, 47, 92, 28, 89, 69], ⟨126, true, (154131/1000000)⟩⟩, ⟨.polynomial 98, [19, 97, 25, 83, 95, 45, 44], ⟨18, true, (381029/1000000)⟩⟩, ⟨.polynomial 100, [20, 94, 31, 84, 52, 46, 61], ⟨369, true, (72271/500000)⟩⟩, ⟨.polynomial 101, [50, 84, 80, 36, 97, 11, 42], ⟨59, true, (172857/1000000)⟩⟩, ⟨.polynomial 137, [2, 85, 22, 37, 98, 39, 68], ⟨137, true, (51767/200000)⟩⟩, ⟨.polynomial 128, [96, 42, 24, 95, 27, 47, 63], ⟨346, true, (18077/125000)⟩⟩, ⟨.polynomial 102, [103, 9, 100, 26, 52, 84, 46], ⟨129, true, (152021/1000000)⟩⟩]
def state87 : List Endpoint := [⟨129, true, (152021/1000000)⟩, ⟨346, true, (18077/125000)⟩, ⟨137, true, (51767/200000)⟩, ⟨59, true, (172857/1000000)⟩, ⟨369, true, (72271/500000)⟩, ⟨18, true, (381029/1000000)⟩, ⟨126, true, (154131/1000000)⟩, ⟨47, true, (201739/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 116, [35, 10, 101, 56, 33, 85, 47], ⟨139, true, (140361/500000)⟩⟩, ⟨.polynomial 129, [99, 11, 27, 28, 30, 46, 66], ⟨347, true, (15111/62500)⟩⟩, ⟨.polynomial 117, [37, 45, 1, 102, 103, 53, 75], ⟨168, true, (135963/500000)⟩⟩, ⟨.polynomial 39, [26, 11, 100], ⟨24, true, (376527/1000000)⟩⟩, ⟨.polynomial 40, [20, 106, 99], ⟨25, true, (45463/100000)⟩⟩, ⟨.polynomial 41, [108, 13, 6], ⟨34, true, (100529/250000)⟩⟩, ⟨.polynomial 131, [82, 41, 96], ⟨15, true, (37861/200000)⟩⟩, ⟨.polynomial 42, [83, 110, 28], ⟨56, false, (261409/500000)⟩⟩]
def state88 : List Endpoint := [⟨56, false, (261409/500000)⟩, ⟨15, true, (37861/200000)⟩, ⟨34, true, (100529/250000)⟩, ⟨25, true, (45463/100000)⟩, ⟨24, true, (376527/1000000)⟩, ⟨168, true, (135963/500000)⟩, ⟨347, true, (15111/62500)⟩, ⟨139, true, (140361/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 42, [84, 111, 40], ⟨356, false, (319409/1000000)⟩⟩, ⟨.polynomial 43, [49, 111, 24], ⟨35, true, (727189/1000000)⟩⟩, ⟨.polynomial 43, [86, 112, 25], ⟨37, false, (555457/1000000)⟩⟩, ⟨.polynomial 44, [114, 28, 100], ⟨13, true, (205813/500000)⟩⟩, ⟨.polynomial 104, [115, 36, 16], ⟨39, true, (50629/100000)⟩⟩, ⟨.polynomial 46, [20, 115, 31], ⟨45, true, (4273/10000)⟩⟩, ⟨.polynomial 107, [52, 27, 95], ⟨89, true, (301753/500000)⟩⟩, ⟨.polynomial 52, [110, 27, 97], ⟨259, true, (363289/1000000)⟩⟩]
def state89 : List Endpoint := [⟨259, true, (363289/1000000)⟩, ⟨89, true, (301753/500000)⟩, ⟨45, true, (4273/10000)⟩, ⟨39, true, (50629/100000)⟩, ⟨13, true, (205813/500000)⟩, ⟨37, false, (555457/1000000)⟩, ⟨35, true, (727189/1000000)⟩, ⟨356, false, (319409/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 54, [14, 104, 26], ⟨349, true, (218843/500000)⟩⟩, ⟨.polynomial 55, [32, 105, 99], ⟨359, true, (179479/500000)⟩⟩, ⟨.polynomial 58, [103, 28, 66], ⟨149, true, (80291/250000)⟩⟩, ⟨.polynomial 59, [28, 67, 100], ⟨189, true, (72043/200000)⟩⟩, ⟨.polynomial 63, [8, 9], ⟨17, true, (301/1600)⟩⟩, ⟨.polynomial 109, [51, 80], ⟨234, true, (29519/200000)⟩⟩, ⟨.polynomial 134, [63, 13], ⟨345, true, (91951/500000)⟩⟩, ⟨.polynomial 66, [5, 85], ⟨589, true, (6969/50000)⟩⟩]
def state90 : List Endpoint := [⟨589, true, (6969/50000)⟩, ⟨345, true, (91951/500000)⟩, ⟨234, true, (29519/200000)⟩, ⟨17, true, (301/1600)⟩, ⟨189, true, (72043/200000)⟩, ⟨149, true, (80291/250000)⟩, ⟨359, true, (179479/500000)⟩, ⟨349, true, (218843/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 135, [1], ⟨135, false, (408049/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [105, 120, 127, 41, 11, 53], ⟨457, true, (133531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [105, 48, 126, 49, 5, 120, 35], ⟨167, true, (44717/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [103, 48, 59, 130, 15, 20], ⟨16, true, (226393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [104, 49, 60, 131, 15, 31], ⟨69, true, (135833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [105, 50, 61, 132, 102, 11], ⟨369, false, (8153/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [106, 45, 132, 70, 104, 93], ⟨378, false, (188663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [107, 46, 133, 71, 24, 121], ⟨157, true, (108251/1000000)⟩⟩]
def state91 : List Endpoint := [⟨157, true, (108251/1000000)⟩, ⟨378, false, (188663/500000)⟩, ⟨369, false, (8153/31250)⟩, ⟨69, true, (135833/500000)⟩, ⟨16, true, (226393/1000000)⟩, ⟨167, true, (44717/250000)⟩, ⟨457, true, (133531/1000000)⟩, ⟨135, false, (408049/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨157, true, (108251/1000000)⟩, ⟨378, false, (188663/500000)⟩, ⟨369, false, (8153/31250)⟩, ⟨69, true, (135833/500000)⟩, ⟨16, true, (226393/1000000)⟩, ⟨167, true, (44717/250000)⟩, ⟨457, true, (133531/1000000)⟩, ⟨135, false, (408049/500000)⟩, ⟨589, true, (6969/50000)⟩, ⟨345, true, (91951/500000)⟩, ⟨234, true, (29519/200000)⟩, ⟨17, true, (301/1600)⟩, ⟨189, true, (72043/200000)⟩, ⟨149, true, (80291/250000)⟩, ⟨349, true, (218843/500000)⟩, ⟨259, true, (363289/1000000)⟩, ⟨89, true, (301753/500000)⟩, ⟨13, true, (205813/500000)⟩, ⟨37, false, (555457/1000000)⟩, ⟨35, true, (727189/1000000)⟩, ⟨356, false, (319409/1000000)⟩, ⟨56, false, (261409/500000)⟩, ⟨15, true, (37861/200000)⟩, ⟨34, true, (100529/250000)⟩, ⟨25, true, (45463/100000)⟩, ⟨24, true, (376527/1000000)⟩, ⟨168, true, (135963/500000)⟩, ⟨347, true, (15111/62500)⟩, ⟨129, true, (152021/1000000)⟩, ⟨346, true, (18077/125000)⟩, ⟨137, true, (51767/200000)⟩, ⟨59, true, (172857/1000000)⟩, ⟨369, true, (72271/500000)⟩, ⟨18, true, (381029/1000000)⟩, ⟨126, true, (154131/1000000)⟩, ⟨47, true, (201739/1000000)⟩, ⟨46, true, (329/2000)⟩, ⟨178, true, (141961/1000000)⟩, ⟨479, true, (10291/100000)⟩, ⟨48, true, (42659/200000)⟩, ⟨279, true, (177289/1000000)⟩, ⟨79, true, (191959/1000000)⟩, ⟨578, true, (40799/250000)⟩, ⟨357, true, (86479/500000)⟩, ⟨148, true, (24549/125000)⟩, ⟨248, true, (71081/500000)⟩, ⟨389, true, (206831/500000)⟩, ⟨247, true, (373697/1000000)⟩, ⟨245, true, (113347/250000)⟩, ⟨56, true, (204503/500000)⟩, ⟨38, true, (78627/250000)⟩, ⟨289, true, (712499/1000000)⟩, ⟨249, true, (712499/1000000)⟩, ⟨78, true, (318547/1000000)⟩, ⟨67, true, (111503/500000)⟩, ⟨456, true, (66847/250000)⟩, ⟨179, true, (62627/500000)⟩, ⟨368, true, (32127/250000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 52, 58, 59, 60, 64, 66, 68, 69, 70, 71, 73, 80, 83, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [73, 87, 4, 101, 19, 88], ⟨356, true, (205741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 88, 5, 102, 40, 90, 45], ⟨468, true, (12757/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 89, 6, 103, 43, 88, 58], ⟨679, true, (56639/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 9, 103, 38, 102, 16, 85], ⟨179, true, (7833/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [25, 85, 58, 104, 74, 40], ⟨47, false, (393591/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [26, 86, 59, 105, 22, 12, 92], ⟨137, false, (108999/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [27, 87, 60, 106, 45, 91, 4], ⟨478, true, (120547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [76, 86, 48, 60, 84, 83], ⟨27, false, (414929/1000000)⟩⟩]
def state92 : List Endpoint := [⟨27, false, (414929/1000000)⟩, ⟨478, true, (120547/1000000)⟩, ⟨137, false, (108999/250000)⟩, ⟨47, false, (393591/1000000)⟩, ⟨179, true, (7833/62500)⟩, ⟨679, true, (56639/500000)⟩, ⟨468, true, (12757/100000)⟩, ⟨356, true, (205741/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 95, 42, 105, 60, 22, 21], ⟨469, true, (51441/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [77, 96, 43, 106, 60, 55, 21], ⟨689, true, (214189/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [77, 65, 104, 105, 35, 34], ⟨26, true, (120003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [78, 66, 105, 106, 63, 26], ⟨269, true, (155323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [78, 3, 0, 107, 57, 63], ⟨268, true, (101189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 51, 53, 60, 109, 102, 59], ⟨378, true, (115127/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [79, 40, 1, 48, 61, 97, 7], ⟨467, true, (9561/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [79, 5, 3, 2, 63, 100, 99], ⟨456, true, (26983/100000)⟩⟩]
def state93 : List Endpoint := [⟨456, true, (26983/100000)⟩, ⟨467, true, (9561/50000)⟩, ⟨378, true, (115127/500000)⟩, ⟨268, true, (101189/1000000)⟩, ⟨269, true, (155323/1000000)⟩, ⟨26, true, (120003/1000000)⟩, ⟨689, true, (214189/500000)⟩, ⟨469, true, (51441/125000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [76, 16, 99, 22, 39, 35, 33], ⟨37, true, (92983/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [77, 17, 100, 23, 53, 66, 21], ⟨67, true, (113153/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [78, 18, 101, 24, 47, 17, 105], ⟨367, true, (1563/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [78, 15, 57, 102, 58, 52, 35], ⟨78, true, (40821/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [79, 16, 58, 103, 18, 46, 10], ⟨678, true, (218167/1000000)⟩⟩, ⟨.polynomial 70, [112, 18], ⟨249, true, (89141/125000)⟩⟩, ⟨.polynomial 71, [113, 19], ⟨289, true, (89141/125000)⟩⟩, ⟨.polynomial 72, [12, 59, 118], ⟨24, true, (377503/1000000)⟩⟩]
def state94 : List Endpoint := [⟨24, true, (377503/1000000)⟩, ⟨289, true, (89141/125000)⟩, ⟨249, true, (89141/125000)⟩, ⟨678, true, (218167/1000000)⟩, ⟨78, true, (40821/125000)⟩, ⟨367, true, (1563/12500)⟩, ⟨67, true, (113153/500000)⟩, ⟨37, true, (92983/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 122, [7, 124, 67], ⟨35, true, (730873/1000000)⟩⟩, ⟨.polynomial 122, [99, 8, 125], ⟨357, false, (527/2000)⟩⟩, ⟨.polynomial 74, [127, 30, 113], ⟨13, true, (412393/1000000)⟩⟩, ⟨.polynomial 110, [128, 30, 59], ⟨39, true, (63651/125000)⟩⟩, ⟨.polynomial 111, [63, 128, 34], ⟨45, true, (42827/100000)⟩⟩, ⟨.polynomial 76, [129, 11, 110], ⟨56, true, (206153/500000)⟩⟩, ⟨.polynomial 112, [130, 10, 72], ⟨58, true, (145691/250000)⟩⟩, ⟨.polynomial 113, [11, 72, 110], ⟨89, true, (611527/1000000)⟩⟩]
def state95 : List Endpoint := [⟨89, true, (611527/1000000)⟩, ⟨58, true, (145691/250000)⟩, ⟨56, true, (206153/500000)⟩, ⟨45, true, (42827/100000)⟩, ⟨39, true, (63651/125000)⟩, ⟨13, true, (412393/1000000)⟩, ⟨357, false, (527/2000)⟩, ⟨35, true, (730873/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨89, true, (611527/1000000)⟩, ⟨58, true, (145691/250000)⟩, ⟨56, true, (206153/500000)⟩, ⟨45, true, (42827/100000)⟩, ⟨39, true, (63651/125000)⟩, ⟨13, true, (412393/1000000)⟩, ⟨357, false, (527/2000)⟩, ⟨35, true, (730873/1000000)⟩, ⟨24, true, (377503/1000000)⟩, ⟨289, true, (89141/125000)⟩, ⟨249, true, (89141/125000)⟩, ⟨678, true, (218167/1000000)⟩, ⟨78, true, (40821/125000)⟩, ⟨367, true, (1563/12500)⟩, ⟨67, true, (113153/500000)⟩, ⟨37, true, (92983/200000)⟩, ⟨456, true, (26983/100000)⟩, ⟨467, true, (9561/50000)⟩, ⟨378, true, (115127/500000)⟩, ⟨268, true, (101189/1000000)⟩, ⟨269, true, (155323/1000000)⟩, ⟨689, true, (214189/500000)⟩, ⟨469, true, (51441/125000)⟩, ⟨27, false, (414929/1000000)⟩, ⟨478, true, (120547/1000000)⟩, ⟨137, false, (108999/250000)⟩, ⟨47, false, (393591/1000000)⟩, ⟨179, true, (7833/62500)⟩, ⟨468, true, (12757/100000)⟩, ⟨157, true, (108251/1000000)⟩, ⟨378, false, (188663/500000)⟩, ⟨369, false, (8153/31250)⟩, ⟨167, true, (44717/250000)⟩, ⟨457, true, (133531/1000000)⟩, ⟨135, false, (408049/500000)⟩, ⟨589, true, (6969/50000)⟩, ⟨345, true, (91951/500000)⟩, ⟨234, true, (29519/200000)⟩, ⟨17, true, (301/1600)⟩, ⟨259, true, (363289/1000000)⟩, ⟨37, false, (555457/1000000)⟩, ⟨356, false, (319409/1000000)⟩, ⟨15, true, (37861/200000)⟩, ⟨25, true, (45463/100000)⟩, ⟨347, true, (15111/62500)⟩, ⟨129, true, (152021/1000000)⟩, ⟨137, true, (51767/200000)⟩, ⟨59, true, (172857/1000000)⟩, ⟨369, true, (72271/500000)⟩, ⟨178, true, (141961/1000000)⟩, ⟨248, true, (71081/500000)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 47, 50, 52, 54, 56, 59, 60, 62, 63, 64, 69, 77, 82, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 77, [92, 86, 13], ⟨237, true, (972/3125)⟩⟩, ⟨.polynomial 123, [93, 21, 49], ⟨239, true, (78573/200000)⟩⟩, ⟨.polynomial 2, [92, 91, 18], ⟨245, true, (45583/100000)⟩⟩, ⟨.polynomial 78, [93, 89, 20], ⟨247, true, (18861/50000)⟩⟩, ⟨.polynomial 80, [90, 23, 15], ⟨278, true, (103089/250000)⟩⟩, ⟨.polynomial 81, [23, 86, 79], ⟨389, true, (208127/500000)⟩⟩, ⟨.polynomial 82, [39, 84, 35], ⟨145, true, (167391/500000)⟩⟩, ⟨.polynomial 84, [36, 83, 39], ⟨156, true, (380119/1000000)⟩⟩]
def state96 : List Endpoint := [⟨156, true, (380119/1000000)⟩, ⟨145, true, (167391/500000)⟩, ⟨389, true, (208127/500000)⟩, ⟨278, true, (103089/250000)⟩, ⟨247, true, (18861/50000)⟩, ⟨245, true, (45583/100000)⟩, ⟨239, true, (78573/200000)⟩, ⟨237, true, (972/3125)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 86, [57, 35, 82], ⟨189, true, (360289/1000000)⟩⟩, ⟨.polynomial 130, [105, 56, 13, 11, 78], ⟨69, true, (55033/200000)⟩⟩, ⟨.polynomial 88, [18, 99, 53, 100, 72], ⟨26, true, (7509/62500)⟩⟩, ⟨.polynomial 6, [101, 50, 21, 100, 73], ⟨269, true, (77707/500000)⟩⟩, ⟨.polynomial 89, [102, 21, 62, 0, 73], ⟨268, true, (101271/1000000)⟩⟩, ⟨.polynomial 9, [20, 95, 109, 96, 81], ⟨356, true, (206311/1000000)⟩⟩, ⟨.polynomial 11, [51, 94, 11, 98, 72], ⟨248, true, (142797/1000000)⟩⟩, ⟨.polynomial 13, [100, 95, 99, 8, 73], ⟨148, true, (197163/1000000)⟩⟩]
def state97 : List Endpoint := [⟨148, true, (197163/1000000)⟩, ⟨248, true, (142797/1000000)⟩, ⟨356, true, (206311/1000000)⟩, ⟨268, true, (101271/1000000)⟩, ⟨269, true, (77707/500000)⟩, ⟨26, true, (7509/62500)⟩, ⟨69, true, (55033/200000)⟩, ⟨189, true, (360289/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 14, [19, 104, 111, 13, 89], ⟨457, true, (4189/31250)⟩⟩, ⟨.polynomial 92, [113, 9, 19, 99, 58], ⟨16, true, (57681/250000)⟩⟩, ⟨.polynomial 126, [33, 106, 113, 17, 24], ⟨27, true, (136933/500000)⟩⟩, ⟨.polynomial 126, [34, 107, 114, 18, 42], ⟨357, true, (86959/500000)⟩⟩, ⟨.polynomial 93, [115, 15, 32, 108, 43], ⟨578, true, (82809/500000)⟩⟩, ⟨.polynomial 127, [36, 95, 33, 102, 51], ⟨79, true, (195077/1000000)⟩⟩, ⟨.polynomial 94, [21, 96, 17, 103, 52], ⟨279, true, (22287/125000)⟩⟩, ⟨.polynomial 18, [74, 103, 24, 107, 80], ⟨48, true, (53991/250000)⟩⟩]
def state98 : List Endpoint := [⟨48, true, (53991/250000)⟩, ⟨279, true, (22287/125000)⟩, ⟨79, true, (195077/1000000)⟩, ⟨578, true, (82809/500000)⟩, ⟨357, true, (86959/500000)⟩, ⟨27, true, (136933/500000)⟩, ⟨16, true, (57681/250000)⟩, ⟨457, true, (4189/31250)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 95, [108, 59, 18, 104, 81], ⟨489, true, (26747/200000)⟩⟩, ⟨.polynomial 22, [35, 99, 2, 0, 84], ⟨479, true, (25819/250000)⟩⟩, ⟨.polynomial 136, [104, 27, 50, 68, 10, 121, 91], ⟨178, true, (5811/40000)⟩⟩, ⟨.polynomial 25, [63, 120, 107, 123, 111, 29, 84], ⟨46, true, (33177/200000)⟩⟩, ⟨.polynomial 138, [33, 114, 74, 17, 66, 120, 68], ⟨126, true, (156529/1000000)⟩⟩, ⟨.polynomial 98, [20, 125, 29, 111, 123, 81, 60], ⟨18, true, (15689/40000)⟩⟩, ⟨.polynomial 100, [21, 122, 39, 112, 75, 82, 90], ⟨369, true, (4547/31250)⟩⟩, ⟨.polynomial 101, [73, 112, 108, 46, 125, 11, 56], ⟨59, true, (35329/200000)⟩⟩]
def state99 : List Endpoint := [⟨59, true, (35329/200000)⟩, ⟨369, true, (4547/31250)⟩, ⟨18, true, (15689/40000)⟩, ⟨126, true, (156529/1000000)⟩, ⟨46, true, (33177/200000)⟩, ⟨178, true, (5811/40000)⟩, ⟨479, true, (25819/250000)⟩, ⟨489, true, (26747/200000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨59, true, (35329/200000)⟩, ⟨369, true, (4547/31250)⟩, ⟨18, true, (15689/40000)⟩, ⟨126, true, (156529/1000000)⟩, ⟨46, true, (33177/200000)⟩, ⟨178, true, (5811/40000)⟩, ⟨479, true, (25819/250000)⟩, ⟨48, true, (53991/250000)⟩, ⟨279, true, (22287/125000)⟩, ⟨79, true, (195077/1000000)⟩, ⟨578, true, (82809/500000)⟩, ⟨357, true, (86959/500000)⟩, ⟨27, true, (136933/500000)⟩, ⟨16, true, (57681/250000)⟩, ⟨457, true, (4189/31250)⟩, ⟨148, true, (197163/1000000)⟩, ⟨248, true, (142797/1000000)⟩, ⟨356, true, (206311/1000000)⟩, ⟨268, true, (101271/1000000)⟩, ⟨26, true, (7509/62500)⟩, ⟨69, true, (55033/200000)⟩, ⟨189, true, (360289/1000000)⟩, ⟨389, true, (208127/500000)⟩, ⟨247, true, (18861/50000)⟩, ⟨245, true, (45583/100000)⟩, ⟨239, true, (78573/200000)⟩, ⟨237, true, (972/3125)⟩, ⟨56, true, (206153/500000)⟩, ⟨39, true, (63651/125000)⟩, ⟨13, true, (412393/1000000)⟩, ⟨35, true, (730873/1000000)⟩, ⟨289, true, (89141/125000)⟩, ⟨249, true, (89141/125000)⟩, ⟨678, true, (218167/1000000)⟩, ⟨78, true, (40821/125000)⟩, ⟨67, true, (113153/500000)⟩, ⟨37, true, (92983/200000)⟩, ⟨456, true, (26983/100000)⟩, ⟨378, true, (115127/500000)⟩, ⟨689, true, (214189/500000)⟩, ⟨469, true, (51441/125000)⟩, ⟨478, true, (120547/1000000)⟩, ⟨47, false, (393591/1000000)⟩, ⟨179, true, (7833/62500)⟩, ⟨468, true, (12757/100000)⟩, ⟨135, false, (408049/500000)⟩, ⟨15, true, (37861/200000)⟩, ⟨347, true, (15111/62500)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨247, false, (107353/200000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 28, 29, 30, 31, 34, 36, 37, 39, 41, 42, 43, 44, 46, 47, 48, 50, 53, 54, 56, 58, 59, 60, 66, 74, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 137, [2, 78, 21, 36, 91, 38, 61], ⟨137, true, (264021/1000000)⟩⟩, ⟨.polynomial 128, [89, 41, 23, 88, 26, 45, 57], ⟨346, true, (72791/500000)⟩⟩, ⟨.polynomial 35, [32, 77, 48, 49, 31, 16, 47], ⟨47, true, (51777/250000)⟩⟩, ⟨.polynomial 116, [32, 9, 94, 50, 31, 78, 45], ⟨139, true, (35707/125000)⟩⟩, ⟨.polynomial 129, [92, 10, 26, 27, 29, 45, 60], ⟨347, true, (245097/1000000)⟩⟩, ⟨.polynomial 117, [34, 44, 1, 95, 96, 54, 68], ⟨168, true, (138743/500000)⟩⟩, ⟨.polynomial 39, [25, 10, 93], ⟨24, true, (379029/1000000)⟩⟩, ⟨.polynomial 40, [19, 99, 92], ⟨25, true, (229933/500000)⟩⟩]
def state100 : List Endpoint := [⟨25, true, (229933/500000)⟩, ⟨24, true, (379029/1000000)⟩, ⟨168, true, (138743/500000)⟩, ⟨347, true, (245097/1000000)⟩, ⟨139, true, (35707/125000)⟩, ⟨47, true, (51777/250000)⟩, ⟨346, true, (72791/500000)⟩, ⟨137, true, (264021/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 41, [101, 12, 6], ⟨34, true, (404467/1000000)⟩⟩, ⟨.polynomial 131, [75, 38, 89], ⟨15, true, (195037/1000000)⟩⟩, ⟨.polynomial 42, [76, 103, 27], ⟨56, false, (65263/125000)⟩⟩, ⟨.polynomial 42, [77, 104, 38], ⟨356, false, (316109/1000000)⟩⟩, ⟨.polynomial 43, [48, 104, 23], ⟨35, true, (731833/1000000)⟩⟩, ⟨.polynomial 43, [79, 105, 24], ⟨37, false, (554497/1000000)⟩⟩, ⟨.polynomial 44, [107, 27, 93], ⟨13, true, (104181/250000)⟩⟩, ⟨.polynomial 104, [108, 35, 16], ⟨39, true, (513669/1000000)⟩⟩]
def state101 : List Endpoint := [⟨39, true, (513669/1000000)⟩, ⟨13, true, (104181/250000)⟩, ⟨37, false, (554497/1000000)⟩, ⟨35, true, (731833/1000000)⟩, ⟨356, false, (316109/1000000)⟩, ⟨56, false, (65263/125000)⟩, ⟨15, true, (195037/1000000)⟩, ⟨34, true, (404467/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 46, [13, 108, 30], ⟨45, true, (108539/250000)⟩⟩, ⟨.polynomial 107, [51, 26, 88], ⟨89, true, (122929/200000)⟩⟩, ⟨.polynomial 52, [103, 26, 90], ⟨259, true, (45537/125000)⟩⟩, ⟨.polynomial 53, [102, 37, 52], ⟨278, true, (206219/500000)⟩⟩, ⟨.polynomial 120, [0, 76, 91], ⟨279, false, (183807/500000)⟩⟩, ⟨.polynomial 54, [16, 99, 27], ⟨349, true, (441373/1000000)⟩⟩, ⟨.polynomial 55, [33, 100, 94], ⟨359, true, (179959/500000)⟩⟩, ⟨.polynomial 58, [98, 29, 66], ⟨149, true, (80401/250000)⟩⟩]
def state102 : List Endpoint := [⟨149, true, (80401/250000)⟩, ⟨359, true, (179959/500000)⟩, ⟨349, true, (441373/1000000)⟩, ⟨279, false, (183807/500000)⟩, ⟨278, true, (206219/500000)⟩, ⟨259, true, (45537/125000)⟩, ⟨89, true, (122929/200000)⟩, ⟨45, true, (108539/250000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 59, [29, 67, 95], ⟨189, true, (363603/1000000)⟩⟩, ⟨.polynomial 121, [37, 4], ⟨29, true, (43863/250000)⟩⟩, ⟨.polynomial 63, [11, 12], ⟨17, true, (95423/500000)⟩⟩, ⟨.polynomial 109, [53, 77], ⟨234, true, (73919/500000)⟩⟩, ⟨.polynomial 134, [65, 16], ⟨345, true, (46613/250000)⟩⟩, ⟨.polynomial 66, [6, 82], ⟨589, true, (139753/1000000)⟩⟩, ⟨.polynomial 135, [1], ⟨135, false, (203387/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [101, 116, 123, 43, 14, 55], ⟨457, true, (6747/50000)⟩⟩]
def state103 : List Endpoint := [⟨457, true, (6747/50000)⟩, ⟨135, false, (203387/250000)⟩, ⟨589, true, (139753/1000000)⟩, ⟨345, true, (46613/250000)⟩, ⟨234, true, (73919/500000)⟩, ⟨17, true, (95423/500000)⟩, ⟨29, true, (43863/250000)⟩, ⟨189, true, (363603/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [101, 50, 122, 51, 5, 116, 37], ⟨167, true, (36283/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [99, 50, 60, 126, 18, 23], ⟨16, true, (115627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [100, 51, 61, 127, 18, 34], ⟨69, true, (277833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [101, 52, 62, 128, 98, 12], ⟨369, false, (32209/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [102, 47, 128, 72, 100, 90], ⟨378, false, (23553/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [103, 48, 129, 73, 27, 117], ⟨157, true, (54843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [103, 117, 4, 131, 25, 118], ⟨356, true, (206459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [104, 118, 5, 132, 46, 120, 54], ⟨468, true, (64051/500000)⟩⟩]
def state104 : List Endpoint := [⟨468, true, (64051/500000)⟩, ⟨356, true, (206459/1000000)⟩, ⟨157, true, (54843/500000)⟩, ⟨378, false, (23553/62500)⟩, ⟨369, false, (32209/125000)⟩, ⟨69, true, (277833/1000000)⟩, ⟨16, true, (115627/500000)⟩, ⟨167, true, (36283/200000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨468, true, (64051/500000)⟩, ⟨356, true, (206459/1000000)⟩, ⟨157, true, (54843/500000)⟩, ⟨378, false, (23553/62500)⟩, ⟨369, false, (32209/125000)⟩, ⟨69, true, (277833/1000000)⟩, ⟨16, true, (115627/500000)⟩, ⟨167, true, (36283/200000)⟩, ⟨457, true, (6747/50000)⟩, ⟨135, false, (203387/250000)⟩, ⟨589, true, (139753/1000000)⟩, ⟨345, true, (46613/250000)⟩, ⟨234, true, (73919/500000)⟩, ⟨17, true, (95423/500000)⟩, ⟨29, true, (43863/250000)⟩, ⟨189, true, (363603/1000000)⟩, ⟨149, true, (80401/250000)⟩, ⟨349, true, (441373/1000000)⟩, ⟨259, true, (45537/125000)⟩, ⟨89, true, (122929/200000)⟩, ⟨13, true, (104181/250000)⟩, ⟨37, false, (554497/1000000)⟩, ⟨35, true, (731833/1000000)⟩, ⟨356, false, (316109/1000000)⟩, ⟨56, false, (65263/125000)⟩, ⟨15, true, (195037/1000000)⟩, ⟨34, true, (404467/1000000)⟩, ⟨25, true, (229933/500000)⟩, ⟨24, true, (379029/1000000)⟩, ⟨168, true, (138743/500000)⟩, ⟨347, true, (245097/1000000)⟩, ⟨47, true, (51777/250000)⟩, ⟨346, true, (72791/500000)⟩, ⟨137, true, (264021/1000000)⟩, ⟨369, true, (4547/31250)⟩, ⟨18, true, (15689/40000)⟩, ⟨126, true, (156529/1000000)⟩, ⟨46, true, (33177/200000)⟩, ⟨178, true, (5811/40000)⟩, ⟨479, true, (25819/250000)⟩, ⟨48, true, (53991/250000)⟩, ⟨279, true, (22287/125000)⟩, ⟨79, true, (195077/1000000)⟩, ⟨578, true, (82809/500000)⟩, ⟨357, true, (86959/500000)⟩, ⟨248, true, (142797/1000000)⟩, ⟨389, true, (208127/500000)⟩, ⟨247, true, (18861/50000)⟩, ⟨245, true, (45583/100000)⟩, ⟨56, true, (206153/500000)⟩, ⟨289, true, (89141/125000)⟩, ⟨249, true, (89141/125000)⟩, ⟨78, true, (40821/125000)⟩, ⟨67, true, (113153/500000)⟩, ⟨456, true, (26983/100000)⟩, ⟨179, true, (7833/62500)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 56, 62, 63, 64, 67, 71, 72, 74, 75, 77, 83, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [72, 86, 6, 100, 42, 85, 55], ⟨679, true, (28443/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 9, 100, 32, 99, 17, 82], ⟨179, true, (12539/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [26, 82, 55, 101, 71, 39], ⟨47, false, (49123/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [27, 83, 56, 102, 43, 87, 3], ⟨478, true, (24231/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [72, 82, 46, 56, 80, 79], ⟨27, false, (207447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 91, 41, 101, 56, 22, 21], ⟨469, true, (413307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 92, 42, 102, 56, 52, 21], ⟨689, true, (215673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [73, 61, 100, 101, 35, 34], ⟨26, true, (757/6250)⟩⟩]
def state105 : List Endpoint := [⟨26, true, (757/6250)⟩, ⟨689, true, (215673/500000)⟩, ⟨469, true, (413307/1000000)⟩, ⟨27, false, (207447/500000)⟩, ⟨478, true, (24231/200000)⟩, ⟨47, false, (49123/125000)⟩, ⟨179, true, (12539/100000)⟩, ⟨679, true, (28443/250000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 62, 101, 102, 59, 26], ⟨269, true, (155559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [74, 3, 0, 103, 54, 59], ⟨268, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 49, 51, 57, 105, 98, 56], ⟨378, true, (58167/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [75, 40, 1, 47, 58, 93, 7], ⟨467, true, (194511/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 5, 3, 2, 60, 96, 95], ⟨456, true, (136131/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 15, 95, 21, 39, 35, 33], ⟨37, true, (468457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 16, 96, 22, 51, 63, 20], ⟨67, true, (45831/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [74, 17, 97, 23, 47, 16, 101], ⟨367, true, (31383/250000)⟩⟩]
def state106 : List Endpoint := [⟨367, true, (31383/250000)⟩, ⟨67, true, (45831/200000)⟩, ⟨37, true, (468457/1000000)⟩, ⟨456, true, (136131/500000)⟩, ⟨467, true, (194511/1000000)⟩, ⟨378, true, (58167/250000)⟩, ⟨268, true, (101407/1000000)⟩, ⟨269, true, (155559/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 14, 55, 98, 56, 51, 35], ⟨78, true, (10403/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 15, 56, 99, 17, 46, 10], ⟨678, true, (55097/250000)⟩⟩, ⟨.polynomial 70, [108, 17], ⟨249, true, (356811/500000)⟩⟩, ⟨.polynomial 71, [109, 18], ⟨289, true, (356811/500000)⟩⟩, ⟨.polynomial 72, [12, 57, 114], ⟨24, true, (76001/200000)⟩⟩, ⟨.polynomial 122, [7, 120, 65], ⟨35, true, (5883/8000)⟩⟩, ⟨.polynomial 122, [95, 8, 121], ⟨357, false, (129979/500000)⟩⟩, ⟨.polynomial 74, [123, 29, 109], ⟨13, true, (208627/500000)⟩⟩]
def state107 : List Endpoint := [⟨13, true, (208627/500000)⟩, ⟨357, false, (129979/500000)⟩, ⟨35, true, (5883/8000)⟩, ⟨24, true, (76001/200000)⟩, ⟨289, true, (356811/500000)⟩, ⟨249, true, (356811/500000)⟩, ⟨678, true, (55097/250000)⟩, ⟨78, true, (10403/31250)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨13, true, (208627/500000)⟩, ⟨357, false, (129979/500000)⟩, ⟨35, true, (5883/8000)⟩, ⟨24, true, (76001/200000)⟩, ⟨289, true, (356811/500000)⟩, ⟨249, true, (356811/500000)⟩, ⟨678, true, (55097/250000)⟩, ⟨78, true, (10403/31250)⟩, ⟨367, true, (31383/250000)⟩, ⟨67, true, (45831/200000)⟩, ⟨37, true, (468457/1000000)⟩, ⟨456, true, (136131/500000)⟩, ⟨467, true, (194511/1000000)⟩, ⟨378, true, (58167/250000)⟩, ⟨268, true, (101407/1000000)⟩, ⟨269, true, (155559/1000000)⟩, ⟨689, true, (215673/500000)⟩, ⟨469, true, (413307/1000000)⟩, ⟨27, false, (207447/500000)⟩, ⟨478, true, (24231/200000)⟩, ⟨47, false, (49123/125000)⟩, ⟨179, true, (12539/100000)⟩, ⟨468, true, (64051/500000)⟩, ⟨157, true, (54843/500000)⟩, ⟨378, false, (23553/62500)⟩, ⟨369, false, (32209/125000)⟩, ⟨69, true, (277833/1000000)⟩, ⟨167, true, (36283/200000)⟩, ⟨457, true, (6747/50000)⟩, ⟨135, false, (203387/250000)⟩, ⟨589, true, (139753/1000000)⟩, ⟨345, true, (46613/250000)⟩, ⟨234, true, (73919/500000)⟩, ⟨17, true, (95423/500000)⟩, ⟨29, true, (43863/250000)⟩, ⟨259, true, (45537/125000)⟩, ⟨37, false, (554497/1000000)⟩, ⟨356, false, (316109/1000000)⟩, ⟨15, true, (195037/1000000)⟩, ⟨25, true, (229933/500000)⟩, ⟨347, true, (245097/1000000)⟩, ⟨47, true, (51777/250000)⟩, ⟨137, true, (264021/1000000)⟩, ⟨369, true, (4547/31250)⟩, ⟨178, true, (5811/40000)⟩, ⟨79, true, (195077/1000000)⟩, ⟨578, true, (82809/500000)⟩, ⟨248, true, (142797/1000000)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 42, 45, 47, 49, 51, 54, 55, 57, 58, 62, 66, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 110, [92, 26, 43], ⟨39, true, (516337/1000000)⟩⟩, ⟨.polynomial 111, [42, 92, 29], ⟨45, true, (54381/125000)⟩⟩, ⟨.polynomial 76, [93, 11, 74], ⟨56, true, (83031/200000)⟩⟩, ⟨.polynomial 112, [94, 10, 49], ⟨58, true, (295757/500000)⟩⟩, ⟨.polynomial 113, [11, 49, 74], ⟨89, true, (620973/1000000)⟩⟩, ⟨.polynomial 77, [93, 87, 13], ⟨237, true, (77883/250000)⟩⟩, ⟨.polynomial 123, [94, 21, 49], ⟨239, true, (394063/1000000)⟩⟩, ⟨.polynomial 2, [93, 92, 18], ⟨245, true, (229131/500000)⟩⟩]
def state108 : List Endpoint := [⟨245, true, (229131/500000)⟩, ⟨239, true, (394063/1000000)⟩, ⟨237, true, (77883/250000)⟩, ⟨89, true, (620973/1000000)⟩, ⟨58, true, (295757/500000)⟩, ⟨56, true, (83031/200000)⟩, ⟨45, true, (54381/125000)⟩, ⟨39, true, (516337/1000000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 78, [94, 90, 20], ⟨247, true, (380511/1000000)⟩⟩, ⟨.polynomial 80, [91, 23, 15], ⟨278, true, (82959/200000)⟩⟩, ⟨.polynomial 81, [23, 87, 80], ⟨389, true, (104667/250000)⟩⟩, ⟨.polynomial 82, [39, 85, 34], ⟨145, true, (168813/500000)⟩⟩, ⟨.polynomial 84, [35, 84, 39], ⟨156, true, (384101/1000000)⟩⟩, ⟨.polynomial 86, [57, 34, 83], ⟨189, true, (72733/200000)⟩⟩, ⟨.polynomial 88, [17, 99, 53, 100, 72], ⟨26, true, (121261/1000000)⟩⟩, ⟨.polynomial 6, [101, 50, 20, 100, 73], ⟨269, true, (15563/100000)⟩⟩]
def state109 : List Endpoint := [⟨269, true, (15563/100000)⟩, ⟨26, true, (121261/1000000)⟩, ⟨189, true, (72733/200000)⟩, ⟨156, true, (384101/1000000)⟩, ⟨145, true, (168813/500000)⟩, ⟨389, true, (104667/250000)⟩, ⟨278, true, (82959/200000)⟩, ⟨247, true, (380511/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 89, [102, 20, 63, 0, 73], ⟨268, true, (3171/31250)⟩⟩, ⟨.polynomial 9, [19, 95, 109, 96, 81], ⟨356, true, (103503/500000)⟩⟩, ⟨.polynomial 11, [50, 94, 10, 98, 72], ⟨248, true, (14343/100000)⟩⟩, ⟨.polynomial 13, [100, 95, 99, 7, 73], ⟨148, true, (49459/250000)⟩⟩, ⟨.polynomial 14, [18, 104, 111, 12, 89], ⟨457, true, (33861/250000)⟩⟩, ⟨.polynomial 92, [113, 8, 18, 99, 58], ⟨16, true, (117571/500000)⟩⟩, ⟨.polynomial 126, [32, 106, 113, 16, 23], ⟨27, true, (279041/1000000)⟩⟩, ⟨.polynomial 126, [33, 107, 114, 17, 41], ⟨357, true, (174837/1000000)⟩⟩]
def state110 : List Endpoint := [⟨357, true, (174837/1000000)⟩, ⟨27, true, (279041/1000000)⟩, ⟨16, true, (117571/500000)⟩, ⟨457, true, (33861/250000)⟩, ⟨148, true, (49459/250000)⟩, ⟨248, true, (14343/100000)⟩, ⟨356, true, (103503/500000)⟩, ⟨268, true, (3171/31250)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 93, [115, 14, 31, 108, 42], ⟨578, true, (167597/1000000)⟩⟩, ⟨.polynomial 127, [35, 95, 32, 102, 49], ⟨79, true, (618/3125)⟩⟩, ⟨.polynomial 94, [20, 96, 16, 103, 50], ⟨279, true, (35849/200000)⟩⟩, ⟨.polynomial 18, [75, 103, 23, 107, 80], ⟨48, true, (21807/100000)⟩⟩, ⟨.polynomial 95, [108, 58, 17, 104, 81], ⟨489, true, (67203/500000)⟩⟩, ⟨.polynomial 22, [34, 99, 2, 0, 84], ⟨479, true, (103611/1000000)⟩⟩, ⟨.polynomial 136, [104, 26, 49, 68, 10, 121, 91], ⟨178, true, (36961/250000)⟩⟩, ⟨.polynomial 25, [62, 120, 107, 123, 111, 28, 84], ⟨46, true, (33437/200000)⟩⟩]
def state111 : List Endpoint := [⟨46, true, (33437/200000)⟩, ⟨178, true, (36961/250000)⟩, ⟨479, true, (103611/1000000)⟩, ⟨489, true, (67203/500000)⟩, ⟨48, true, (21807/100000)⟩, ⟨279, true, (35849/200000)⟩, ⟨79, true, (618/3125)⟩, ⟨578, true, (167597/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨46, true, (33437/200000)⟩, ⟨178, true, (36961/250000)⟩, ⟨479, true, (103611/1000000)⟩, ⟨48, true, (21807/100000)⟩, ⟨279, true, (35849/200000)⟩, ⟨79, true, (618/3125)⟩, ⟨578, true, (167597/1000000)⟩, ⟨357, true, (174837/1000000)⟩, ⟨27, true, (279041/1000000)⟩, ⟨16, true, (117571/500000)⟩, ⟨457, true, (33861/250000)⟩, ⟨148, true, (49459/250000)⟩, ⟨248, true, (14343/100000)⟩, ⟨356, true, (103503/500000)⟩, ⟨268, true, (3171/31250)⟩, ⟨26, true, (121261/1000000)⟩, ⟨189, true, (72733/200000)⟩, ⟨389, true, (104667/250000)⟩, ⟨247, true, (380511/1000000)⟩, ⟨245, true, (229131/500000)⟩, ⟨239, true, (394063/1000000)⟩, ⟨89, true, (620973/1000000)⟩, ⟨56, true, (83031/200000)⟩, ⟨39, true, (516337/1000000)⟩, ⟨13, true, (208627/500000)⟩, ⟨35, true, (5883/8000)⟩, ⟨289, true, (356811/500000)⟩, ⟨249, true, (356811/500000)⟩, ⟨78, true, (10403/31250)⟩, ⟨67, true, (45831/200000)⟩, ⟨37, true, (468457/1000000)⟩, ⟨456, true, (136131/500000)⟩, ⟨378, true, (58167/250000)⟩, ⟨689, true, (215673/500000)⟩, ⟨469, true, (413307/1000000)⟩, ⟨478, true, (24231/200000)⟩, ⟨47, false, (49123/125000)⟩, ⟨179, true, (12539/100000)⟩, ⟨468, true, (64051/500000)⟩, ⟨369, false, (32209/125000)⟩, ⟨135, false, (203387/250000)⟩, ⟨17, true, (95423/500000)⟩, ⟨29, true, (43863/250000)⟩, ⟨37, false, (554497/1000000)⟩, ⟨15, true, (195037/1000000)⟩, ⟨347, true, (245097/1000000)⟩, ⟨137, true, (264021/1000000)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨389, false, (156444074277/250000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨39, false, (155090438183/200000000000)⟩, ⟨38, false, (98603674549/200000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23, 24, 25, 27, 29, 31, 32, 34, 36, 37, 39, 41, 42, 43, 45, 48, 49, 51, 52, 53, 54, 57, 61, 65, 66, 68, 70, 72, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 138, [24, 81, 46, 15, 41, 87, 43], ⟨126, true, (9983/62500)⟩⟩, ⟨.polynomial 98, [17, 92, 22, 78, 90, 49, 40], ⟨18, true, (401761/1000000)⟩⟩, ⟨.polynomial 137, [0, 78, 18, 32, 91, 34, 61], ⟨137, true, (26867/100000)⟩⟩, ⟨.polynomial 128, [89, 37, 20, 88, 23, 41, 57], ⟨346, true, (36611/250000)⟩⟩, ⟨.polynomial 102, [96, 6, 93, 22, 46, 77, 40], ⟨129, true, (19511/125000)⟩⟩, ⟨.polynomial 35, [30, 78, 49, 50, 29, 15, 45], ⟨47, true, (212289/1000000)⟩⟩, ⟨.polynomial 116, [30, 8, 95, 51, 29, 79, 42], ⟨139, true, (290203/1000000)⟩⟩, ⟨.polynomial 129, [93, 9, 24, 25, 27, 42, 61], ⟨347, true, (124097/500000)⟩⟩]
def state112 : List Endpoint := [⟨347, true, (124097/500000)⟩, ⟨139, true, (290203/1000000)⟩, ⟨47, true, (212289/1000000)⟩, ⟨129, true, (19511/125000)⟩, ⟨346, true, (36611/250000)⟩, ⟨137, true, (26867/100000)⟩, ⟨18, true, (401761/1000000)⟩, ⟨126, true, (9983/62500)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 117, [32, 41, 1, 96, 97, 56, 69], ⟨168, true, (282313/1000000)⟩⟩, ⟨.polynomial 39, [24, 9, 94], ⟨24, true, (190723/500000)⟩⟩, ⟨.polynomial 40, [18, 100, 93], ⟨25, true, (465041/1000000)⟩⟩, ⟨.polynomial 41, [102, 11, 7], ⟨34, true, (406629/1000000)⟩⟩, ⟨.polynomial 131, [76, 36, 90], ⟨15, true, (99949/500000)⟩⟩, ⟨.polynomial 42, [77, 104, 26], ⟨56, false, (521409/1000000)⟩⟩, ⟨.polynomial 42, [78, 105, 36], ⟨356, false, (15663/50000)⟩⟩, ⟨.polynomial 43, [45, 105, 22], ⟨35, true, (368147/500000)⟩⟩]
def state113 : List Endpoint := [⟨35, true, (368147/500000)⟩, ⟨356, false, (15663/50000)⟩, ⟨56, false, (521409/1000000)⟩, ⟨15, true, (99949/500000)⟩, ⟨34, true, (406629/1000000)⟩, ⟨25, true, (465041/1000000)⟩, ⟨24, true, (190723/500000)⟩, ⟨168, true, (282313/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 43, [80, 106, 23], ⟨37, false, (276789/500000)⟩⟩, ⟨.polynomial 44, [108, 26, 94], ⟨13, true, (210571/500000)⟩⟩, ⟨.polynomial 46, [12, 108, 28], ⟨45, true, (440733/1000000)⟩⟩, ⟨.polynomial 107, [47, 24, 88], ⟨89, true, (77957/125000)⟩⟩, ⟨.polynomial 52, [103, 24, 90], ⟨259, true, (73049/200000)⟩⟩, ⟨.polynomial 54, [13, 97, 23], ⟨349, true, (88961/200000)⟩⟩, ⟨.polynomial 55, [29, 98, 92], ⟨359, true, (360837/1000000)⟩⟩, ⟨.polynomial 58, [96, 25, 60], ⟨149, true, (322001/1000000)⟩⟩]
def state114 : List Endpoint := [⟨149, true, (322001/1000000)⟩, ⟨359, true, (360837/1000000)⟩, ⟨349, true, (88961/200000)⟩, ⟨259, true, (73049/200000)⟩, ⟨89, true, (77957/125000)⟩, ⟨45, true, (440733/1000000)⟩, ⟨13, true, (210571/500000)⟩, ⟨37, false, (276789/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 59, [25, 61, 93], ⟨189, true, (183117/500000)⟩⟩, ⟨.polynomial 63, [7, 8], ⟨17, true, (6039/31250)⟩⟩, ⟨.polynomial 66, [3, 77], ⟨589, true, (14011/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [95, 110, 117, 35, 8, 46], ⟨457, true, (68153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 42, 116, 43, 2, 110, 29], ⟨167, true, (5733/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [93, 42, 51, 120, 11, 16], ⟨16, true, (235483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [94, 37, 120, 60, 92, 82], ⟨378, false, (94097/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [95, 38, 121, 61, 18, 109], ⟨157, true, (110939/1000000)⟩⟩]
def state115 : List Endpoint := [⟨157, true, (110939/1000000)⟩, ⟨378, false, (94097/250000)⟩, ⟨16, true, (235483/1000000)⟩, ⟨167, true, (5733/31250)⟩, ⟨457, true, (68153/500000)⟩, ⟨589, true, (14011/100000)⟩, ⟨17, true, (6039/31250)⟩, ⟨189, true, (183117/500000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨157, true, (110939/1000000)⟩, ⟨378, false, (94097/250000)⟩, ⟨16, true, (235483/1000000)⟩, ⟨167, true, (5733/31250)⟩, ⟨457, true, (68153/500000)⟩, ⟨589, true, (14011/100000)⟩, ⟨17, true, (6039/31250)⟩, ⟨189, true, (183117/500000)⟩, ⟨149, true, (322001/1000000)⟩, ⟨349, true, (88961/200000)⟩, ⟨259, true, (73049/200000)⟩, ⟨89, true, (77957/125000)⟩, ⟨13, true, (210571/500000)⟩, ⟨37, false, (276789/500000)⟩, ⟨35, true, (368147/500000)⟩, ⟨356, false, (15663/50000)⟩, ⟨56, false, (521409/1000000)⟩, ⟨15, true, (99949/500000)⟩, ⟨34, true, (406629/1000000)⟩, ⟨25, true, (465041/1000000)⟩, ⟨24, true, (190723/500000)⟩, ⟨168, true, (282313/1000000)⟩, ⟨47, true, (212289/1000000)⟩, ⟨129, true, (19511/125000)⟩, ⟨346, true, (36611/250000)⟩, ⟨137, true, (26867/100000)⟩, ⟨18, true, (401761/1000000)⟩, ⟨126, true, (9983/62500)⟩, ⟨46, true, (33437/200000)⟩, ⟨178, true, (36961/250000)⟩, ⟨479, true, (103611/1000000)⟩, ⟨48, true, (21807/100000)⟩, ⟨279, true, (35849/200000)⟩, ⟨79, true, (618/3125)⟩, ⟨578, true, (167597/1000000)⟩, ⟨357, true, (174837/1000000)⟩, ⟨148, true, (49459/250000)⟩, ⟨248, true, (14343/100000)⟩, ⟨389, true, (104667/250000)⟩, ⟨247, true, (380511/1000000)⟩, ⟨245, true, (229131/500000)⟩, ⟨56, true, (83031/200000)⟩, ⟨289, true, (356811/500000)⟩, ⟨249, true, (356811/500000)⟩, ⟨78, true, (10403/31250)⟩, ⟨67, true, (45831/200000)⟩, ⟨456, true, (136131/500000)⟩, ⟨179, true, (12539/100000)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨145, false, (25081064529/50000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨123, false, (150373633977/250000000000)⟩, ⟨89, false, (53356041479/62500000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨29, false, (463443376773/1000000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 49, 50, 51, 54, 58, 59, 60, 61, 63, 69, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [61, 74, 2, 88, 14, 75], ⟨356, true, (51787/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [62, 75, 3, 89, 32, 77, 37], ⟨468, true, (128531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 76, 4, 90, 35, 75, 49], ⟨679, true, (28549/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 7, 90, 25, 89, 11, 72], ⟨179, true, (125447/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [20, 72, 49, 91, 35, 76, 2], ⟨478, true, (24329/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [64, 72, 38, 49, 70, 69], ⟨27, false, (82973/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 80, 33, 90, 49, 15, 14], ⟨469, true, (207581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 81, 34, 91, 49, 45, 14], ⟨689, true, (433869/1000000)⟩⟩]
def state116 : List Endpoint := [⟨689, true, (433869/1000000)⟩, ⟨469, true, (207581/500000)⟩, ⟨27, false, (82973/200000)⟩, ⟨478, true, (24329/200000)⟩, ⟨179, true, (125447/1000000)⟩, ⟨679, true, (28549/250000)⟩, ⟨468, true, (128531/1000000)⟩, ⟨356, true, (51787/250000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [65, 54, 89, 90, 28, 27], ⟨26, true, (15277/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 55, 90, 91, 52, 19], ⟨269, true, (155767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [66, 3, 0, 92, 47, 52], ⟨268, true, (101607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 41, 43, 50, 94, 87, 49], ⟨378, true, (234939/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 4, 2, 1, 52, 84, 83], ⟨456, true, (274519/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 13, 83, 17, 31, 27, 25], ⟨37, true, (117923/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 14, 84, 18, 42, 55, 16], ⟨67, true, (231717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [66, 15, 85, 19, 39, 14, 89], ⟨367, true, (62991/500000)⟩⟩]
def state117 : List Endpoint := [⟨367, true, (62991/500000)⟩, ⟨67, true, (231717/1000000)⟩, ⟨37, true, (117923/250000)⟩, ⟨456, true, (274519/1000000)⟩, ⟨378, true, (234939/1000000)⟩, ⟨268, true, (101607/1000000)⟩, ⟨269, true, (155767/1000000)⟩, ⟨26, true, (15277/125000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨367, true, (62991/500000)⟩, ⟨67, true, (231717/1000000)⟩, ⟨37, true, (117923/250000)⟩, ⟨456, true, (274519/1000000)⟩, ⟨378, true, (234939/1000000)⟩, ⟨268, true, (101607/1000000)⟩, ⟨26, true, (15277/125000)⟩, ⟨689, true, (433869/1000000)⟩, ⟨27, false, (82973/200000)⟩, ⟨478, true, (24329/200000)⟩, ⟨179, true, (125447/1000000)⟩, ⟨679, true, (28549/250000)⟩, ⟨468, true, (128531/1000000)⟩, ⟨157, true, (110939/1000000)⟩, ⟨378, false, (94097/250000)⟩, ⟨16, true, (235483/1000000)⟩, ⟨167, true, (5733/31250)⟩, ⟨457, true, (68153/500000)⟩, ⟨589, true, (14011/100000)⟩, ⟨17, true, (6039/31250)⟩, ⟨259, true, (73049/200000)⟩, ⟨89, true, (77957/125000)⟩, ⟨37, false, (276789/500000)⟩, ⟨356, false, (15663/50000)⟩, ⟨15, true, (99949/500000)⟩, ⟨25, true, (465041/1000000)⟩, ⟨168, true, (282313/1000000)⟩, ⟨47, true, (212289/1000000)⟩, ⟨129, true, (19511/125000)⟩, ⟨137, true, (26867/100000)⟩, ⟨18, true, (401761/1000000)⟩, ⟨46, true, (33437/200000)⟩, ⟨178, true, (36961/250000)⟩, ⟨479, true, (103611/1000000)⟩, ⟨48, true, (21807/100000)⟩, ⟨578, true, (167597/1000000)⟩, ⟨357, true, (174837/1000000)⟩, ⟨248, true, (14343/100000)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨149, false, (11819017249/25000000000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨249, false, (218263/250000)⟩, ⟨245, false, (32206439237/50000000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨25, false, (153342504647/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24918935471/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 29, 31, 33, 35, 37, 38, 39, 41, 42, 44, 45, 46, 47, 50, 51, 53, 64, 65, 66, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [40, 10, 33, 55, 34, 30, 21], ⟨78, true, (338113/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 11, 34, 56, 13, 27, 8], ⟨678, true, (222299/1000000)⟩⟩, ⟨.polynomial 70, [64, 13], ⟨249, true, (357023/500000)⟩⟩, ⟨.polynomial 71, [65, 14], ⟨289, true, (357023/500000)⟩⟩, ⟨.polynomial 72, [10, 35, 70], ⟨24, true, (382401/1000000)⟩⟩, ⟨.polynomial 122, [7, 75, 41], ⟨35, true, (739529/1000000)⟩⟩, ⟨.polynomial 122, [55, 8, 76], ⟨357, false, (256723/1000000)⟩⟩, ⟨.polynomial 74, [78, 22, 65], ⟨13, true, (421483/1000000)⟩⟩]
def state118 : List Endpoint := [⟨13, true, (421483/1000000)⟩, ⟨357, false, (256723/1000000)⟩, ⟨35, true, (739529/1000000)⟩, ⟨24, true, (382401/1000000)⟩, ⟨289, true, (357023/500000)⟩, ⟨249, true, (357023/500000)⟩, ⟨678, true, (222299/1000000)⟩, ⟨78, true, (338113/1000000)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 111, [35, 78, 25], ⟨45, true, (88319/200000)⟩⟩, ⟨.polynomial 76, [79, 10, 63], ⟨56, true, (417717/1000000)⟩⟩, ⟨.polynomial 112, [80, 9, 45], ⟨58, true, (59871/100000)⟩⟩, ⟨.polynomial 77, [78, 73, 11], ⟨237, true, (155991/500000)⟩⟩, ⟨.polynomial 2, [78, 77, 15], ⟨245, true, (460519/1000000)⟩⟩, ⟨.polynomial 80, [75, 18, 11], ⟨278, true, (208453/500000)⟩⟩, ⟨.polynomial 81, [18, 71, 67], ⟨389, true, (420939/1000000)⟩⟩, ⟨.polynomial 82, [32, 70, 28], ⟨145, true, (68049/200000)⟩⟩]
def state119 : List Endpoint := [⟨145, true, (68049/200000)⟩, ⟨389, true, (420939/1000000)⟩, ⟨278, true, (208453/500000)⟩, ⟨245, true, (460519/1000000)⟩, ⟨237, true, (155991/500000)⟩, ⟨58, true, (59871/100000)⟩, ⟨56, true, (417717/1000000)⟩, ⟨45, true, (88319/200000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 84, [29, 70, 32], ⟨156, true, (77479/200000)⟩⟩, ⟨.polynomial 86, [49, 27, 70], ⟨189, true, (366291/1000000)⟩⟩, ⟨.polynomial 88, [13, 83, 43, 84, 64], ⟨26, true, (61177/500000)⟩⟩, ⟨.polynomial 6, [85, 39, 16, 84, 65], ⟨269, true, (155829/1000000)⟩⟩, ⟨.polynomial 89, [86, 16, 57, 0, 65], ⟨268, true, (50831/500000)⟩⟩, ⟨.polynomial 9, [15, 79, 92, 80, 69], ⟨356, true, (6489/31250)⟩⟩, ⟨.polynomial 13, [83, 78, 82, 6, 64], ⟨148, true, (24807/125000)⟩⟩, ⟨.polynomial 14, [14, 87, 93, 10, 75], ⟨457, true, (136779/1000000)⟩⟩]
def state120 : List Endpoint := [⟨457, true, (136779/1000000)⟩, ⟨148, true, (24807/125000)⟩, ⟨356, true, (6489/31250)⟩, ⟨268, true, (50831/500000)⟩, ⟨269, true, (155829/1000000)⟩, ⟨26, true, (61177/500000)⟩, ⟨189, true, (366291/1000000)⟩, ⟨156, true, (77479/200000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨457, true, (136779/1000000)⟩, ⟨148, true, (24807/125000)⟩, ⟨356, true, (6489/31250)⟩, ⟨268, true, (50831/500000)⟩, ⟨269, true, (155829/1000000)⟩, ⟨26, true, (61177/500000)⟩, ⟨189, true, (366291/1000000)⟩, ⟨156, true, (77479/200000)⟩, ⟨389, true, (420939/1000000)⟩, ⟨278, true, (208453/500000)⟩, ⟨237, true, (155991/500000)⟩, ⟨58, true, (59871/100000)⟩, ⟨56, true, (417717/1000000)⟩, ⟨13, true, (421483/1000000)⟩, ⟨357, false, (256723/1000000)⟩, ⟨289, true, (357023/500000)⟩, ⟨249, true, (357023/500000)⟩, ⟨67, true, (231717/1000000)⟩, ⟨37, true, (117923/250000)⟩, ⟨27, false, (82973/200000)⟩, ⟨478, true, (24329/200000)⟩, ⟨179, true, (125447/1000000)⟩, ⟨157, true, (110939/1000000)⟩, ⟨378, false, (94097/250000)⟩, ⟨589, true, (14011/100000)⟩, ⟨17, true, (6039/31250)⟩, ⟨37, false, (276789/500000)⟩, ⟨356, false, (15663/50000)⟩, ⟨15, true, (99949/500000)⟩, ⟨129, true, (19511/125000)⟩, ⟨137, true, (26867/100000)⟩, ⟨38, true, (78627/250000)⟩, ⟨368, true, (32127/250000)⟩, ⟨358, false, (193194121239/500000000000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨289, false, (218263/250000)⟩, ⟨128, false, (102542969793/125000000000)⟩, ⟨45, false, (656361720281/1000000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (151014810341/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 20, 21, 25, 26, 32, 33, 34, 37, 38, 42, 43, 46, 47, 48, 52, 53, 62, 63, 65, 66, 67, 68, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 92, [59, 7, 12, 47, 27], ⟨16, true, (11951/50000)⟩⟩, ⟨.polynomial 126, [19, 53, 59, 11, 15], ⟨27, true, (70973/250000)⟩⟩, ⟨.polynomial 126, [20, 54, 60, 12, 21], ⟨357, true, (7027/40000)⟩⟩, ⟨.polynomial 94, [13, 45, 12, 49, 26], ⟨279, true, (180097/1000000)⟩⟩, ⟨.polynomial 18, [35, 49, 15, 53, 37], ⟨48, true, (109901/500000)⟩⟩, ⟨.polynomial 95, [54, 29, 13, 50, 38], ⟨489, true, (135039/1000000)⟩⟩, ⟨.polynomial 22, [22, 48, 2, 0, 41], ⟨479, true, (51959/500000)⟩⟩, ⟨.polynomial 136, [51, 18, 27, 35, 8, 65, 44], ⟨178, true, (74999/500000)⟩⟩]
def state121 : List Endpoint := [⟨178, true, (74999/500000)⟩, ⟨479, true, (51959/500000)⟩, ⟨489, true, (135039/1000000)⟩, ⟨48, true, (109901/500000)⟩, ⟨279, true, (180097/1000000)⟩, ⟨357, true, (7027/40000)⟩, ⟨27, true, (70973/250000)⟩, ⟨16, true, (11951/50000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 138, [21, 58, 38, 13, 33, 63, 34], ⟨126, true, (5083/31250)⟩⟩, ⟨.polynomial 100, [15, 64, 24, 56, 38, 41, 45], ⟨369, true, (73463/500000)⟩⟩, ⟨.polynomial 40, [8, 68, 62], ⟨25, true, (117473/250000)⟩⟩, ⟨.polynomial 139, [16, 67, 14], ⟨28, true, (39627/125000)⟩⟩, ⟨.polynomial 131, [51, 25, 60], ⟨15, true, (204127/1000000)⟩⟩, ⟨.polynomial 42, [52, 72, 15], ⟨56, false, (520767/1000000)⟩⟩, ⟨.polynomial 43, [32, 72, 11], ⟨35, true, (740367/1000000)⟩⟩, ⟨.polynomial 43, [54, 73, 12], ⟨37, false, (27637/50000)⟩⟩]
def state122 : List Endpoint := [⟨37, false, (27637/50000)⟩, ⟨35, true, (740367/1000000)⟩, ⟨56, false, (520767/1000000)⟩, ⟨15, true, (204127/1000000)⟩, ⟨28, true, (39627/125000)⟩, ⟨25, true, (117473/250000)⟩, ⟨369, true, (73463/500000)⟩, ⟨126, true, (5083/31250)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 44, [75, 15, 63], ⟨13, true, (21251/50000)⟩⟩, ⟨.polynomial 48, [72, 70, 19], ⟨235, true, (24603/62500)⟩⟩, ⟨.polynomial 140, [73, 9, 65], ⟨123, true, (21791/62500)⟩⟩, ⟨.polynomial 49, [74, 23, 9], ⟨239, true, (79151/200000)⟩⟩, ⟨.polynomial 57, [20, 64, 42], ⟨145, true, (170359/500000)⟩⟩, ⟨.polynomial 58, [65, 14, 42], ⟨149, true, (64473/200000)⟩⟩, ⟨.polynomial 59, [14, 43, 64], ⟨189, true, (73689/200000)⟩⟩, ⟨.polynomial 63, [6, 7], ⟨17, true, (12211/62500)⟩⟩]
def state123 : List Endpoint := [⟨17, true, (12211/62500)⟩, ⟨189, true, (73689/200000)⟩, ⟨149, true, (64473/200000)⟩, ⟨145, true, (170359/500000)⟩, ⟨239, true, (79151/200000)⟩, ⟨123, true, (21791/62500)⟩, ⟨235, true, (24603/62500)⟩, ⟨13, true, (21251/50000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def kept124 : List Endpoint := [⟨17, true, (12211/62500)⟩, ⟨189, true, (73689/200000)⟩, ⟨149, true, (64473/200000)⟩, ⟨145, true, (170359/500000)⟩, ⟨239, true, (79151/200000)⟩, ⟨123, true, (21791/62500)⟩, ⟨235, true, (24603/62500)⟩, ⟨13, true, (21251/50000)⟩, ⟨35, true, (740367/1000000)⟩, ⟨56, false, (520767/1000000)⟩, ⟨15, true, (204127/1000000)⟩, ⟨28, true, (39627/125000)⟩, ⟨25, true, (117473/250000)⟩, ⟨178, true, (74999/500000)⟩, ⟨479, true, (51959/500000)⟩, ⟨48, true, (109901/500000)⟩, ⟨357, true, (7027/40000)⟩, ⟨148, true, (24807/125000)⟩, ⟨356, true, (6489/31250)⟩, ⟨268, true, (50831/500000)⟩, ⟨26, true, (61177/500000)⟩, ⟨56, true, (417717/1000000)⟩, ⟨289, true, (357023/500000)⟩, ⟨249, true, (357023/500000)⟩, ⟨67, true, (231717/1000000)⟩, ⟨38, true, (78627/250000)⟩, ⟨345, false, (392992771337/1000000000000)⟩, ⟨13, false, (120350932989/200000000000)⟩, ⟨35, false, (164283/200000)⟩, ⟨34, false, (69782259611/100000000000)⟩, ⟨28, false, (467251288109/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (13861372411/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked124 : references state123 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 19, 21, 25, 26, 27, 29, 36, 39, 40, 41, 55, 58, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84] = some kept124 := by decide +kernel

def steps124 : List Step := [⟨.polynomial 141, [3], ⟨134, false, (329641/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [31, 20, 43, 21, 1, 39, 14], ⟨167, true, (92597/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [30, 20, 23, 47, 9, 12], ⟨16, true, (239247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, true⟩, [31, 21, 24, 48, 32, 29], ⟨346, false, (77111/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [31, 39, 1, 49, 19, 40, 21], ⟨468, true, (25779/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [14, 37, 29, 49, 20, 39, 0], ⟨478, true, (61027/500000)⟩⟩]
def state124 : List Endpoint := [⟨478, true, (61027/500000)⟩, ⟨468, true, (25779/200000)⟩, ⟨346, false, (77111/250000)⟩, ⟨16, true, (239247/1000000)⟩, ⟨167, true, (92597/500000)⟩, ⟨134, false, (329641/500000)⟩] ++ kept124
theorem checked124 : replayWithCorners facts clauses kept124 steps124 = some state124 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-39627/125000),[])]
def factor2 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-117473/250000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-78627/250000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-740367/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-21251/50000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-24603/62500),[])]
def factor8 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-79151/200000),[])]
def factor9 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-21791/62500),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-357023/500000),[])]
def factor11 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-357023/500000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((329641/500000),[])]
def factor14 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-73689/200000),[])]
def factor15 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-64473/200000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-239247/1000000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-61027/500000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-7027/40000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-417717/1000000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-51959/500000),[])]
def factor28 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (2,6,5,9) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (1,[4, 13]), (-1,[1, 13]), (-1,[12]), ((-449/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := earSupportTerms (4,7,1,6,3) true (108180801/100000000)
end CoordinateRelation38
def factor38 : Polynomial := [((77111/250000),[9]), ((77336401/100000000),[2, 9]), ((-77111/250000),[3, 8]), ((-77336401/100000000),[2, 3]), ((-108180801/100000000),[6, 9]), ((108180801/100000000),[3, 6]), ((108180801/100000000),[7, 8]), ((-108180801/100000000),[7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state124, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (39627/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((39627/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (117473/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((117473/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (78627/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((78627/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (740367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((740367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (21251/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((21251/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨235, true, (24603/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((24603/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (79151/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((79151/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (21791/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((21791/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (357023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((357023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (357023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((357023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (329641/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((329641/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (73689/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((73689/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (64473/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((64473/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (239247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((239247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (61027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((61027/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (7027/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((7027/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (417717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((417717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (51959/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((51959/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation35.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,6,5,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 4 7 1 6 3 true (3049/10000) (4303/10000) (3049/10000) (108180801/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,7,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨147, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,1,6) true (4303/10000) (92597/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨167, true, (92597/500000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    have hU := hb (⟨346, false, (77111/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((77111/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,4,7)) :=
      Bracket.read_sound (b := (3,4,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,4,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((17793/62500),(348271/1000000)), ((330493/1000000),(395751/1000000)), ((744193/1000000),(774577/1000000)), ((4249/8000),(632499/1000000)), ((65441/100000),(11418/15625)), ((169617/250000),(191793/250000)), ((403647/1000000),(248497/500000)), ((48861/200000),(52563/200000)), ((961057/2000000),(575377/1000000)), ((676401/1000000),(694911/1000000)), ((452257/500000),1), ((298459/1000000),(2931/8000)), ((19179/125000),(377649/1000000)), ((944943/1000000),1)]

def box0 : Box := [((40261/250000),(3487/10000)), ((19859/100000),(452803/1000000)), ((338907/500000),(164283/200000)), ((120851/250000),(754833/1000000)), ((600513/1000000),(164283/200000)), ((169617/250000),(216531/250000)), ((305553/1000000),(571129/1000000)), ((153749/1000000),(77091/200000)), ((961057/2000000),(165481/250000)), ((150961/250000),(817309/1000000)), ((43213/50000),1), ((30309/125000),(252751/500000)), ((131899/1000000),(47723/100000)), ((83577/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(26783/200000)⟩, ⟨1,0,true,(40261/250000)⟩, ⟨2,1,true,(19859/100000)⟩, ⟨3,11,true,(30309/125000)⟩, ⟨4,2,true,(338907/500000)⟩, ⟨5,0,false,(3487/10000)⟩, ⟨5,5,true,(169617/250000)⟩, ⟨6,12,true,(131899/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((40261/250000),(3487/10000)), ((19859/100000),(104717/250000)), ((338907/500000),(102311/125000)), ((4249/8000),(754833/1000000)), ((600513/1000000),(164283/200000)), ((169617/250000),(216531/250000)), ((305553/1000000),(571129/1000000)), ((153749/1000000),(77091/200000)), ((961057/2000000),(165481/250000)), ((150961/250000),(817309/1000000)), ((878923/1000000),1), ((30309/125000),(252751/500000)), ((131899/1000000),(379317/1000000)), ((21223/25000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(427767/1000000)⟩, ⟨8,1,false,(21283/50000)⟩, ⟨9,1,false,(104717/250000)⟩, ⟨10,10,true,(878923/1000000)⟩, ⟨10,13,true,(21223/25000)⟩, ⟨11,12,false,(379317/1000000)⟩, ⟨12,2,false,(102311/125000)⟩, ⟨12,3,true,(4249/8000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((40261/250000),(348271/1000000)), ((19859/100000),(104717/250000)), ((338907/500000),(102311/125000)), ((4249/8000),(163757/250000)), ((600513/1000000),(164283/200000)), ((169617/250000),(191793/250000)), ((394713/1000000),(571129/1000000)), ((153749/1000000),(77091/200000)), ((961057/2000000),(165481/250000)), ((150961/250000),(817309/1000000)), ((452257/500000),1), ((30309/125000),(23309/50000)), ((131899/1000000),(379317/1000000)), ((944943/1000000),1)]
def cutGroup2 : List Cut := [⟨12,10,true,(452257/500000)⟩, ⟨12,11,false,(23309/50000)⟩, ⟨13,3,false,(163757/250000)⟩, ⟨14,13,true,(220383/250000)⟩, ⟨15,5,false,(191793/250000)⟩, ⟨15,13,true,(944943/1000000)⟩, ⟨16,0,false,(348271/1000000)⟩, ⟨16,6,true,(394713/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((40261/250000),(348271/1000000)), ((19859/100000),(40529/100000)), ((338907/500000),(102311/125000)), ((4249/8000),(163757/250000)), ((606171/1000000),(164283/200000)), ((169617/250000),(191793/250000)), ((49471/125000),(533231/1000000)), ((153749/1000000),(141791/500000)), ((961057/2000000),(322603/500000)), ((676401/1000000),(817309/1000000)), ((452257/500000),1), ((30309/125000),(4499/10000)), ((131899/1000000),(379317/1000000)), ((944943/1000000),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(533231/1000000)⟩, ⟨17,7,false,(141791/500000)⟩, ⟨18,11,false,(4499/10000)⟩, ⟨19,8,false,(322603/500000)⟩, ⟨20,1,false,(40529/100000)⟩, ⟨21,4,true,(606171/1000000)⟩, ⟨22,9,true,(676401/1000000)⟩, ⟨23,6,true,(49471/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((40261/250000),(348271/1000000)), ((19859/100000),(395751/1000000)), ((338907/500000),(102311/125000)), ((4249/8000),(163757/250000)), ((606171/1000000),(164283/200000)), ((169617/250000),(191793/250000)), ((49471/125000),(524469/1000000)), ((679/4000),(52563/200000)), ((961057/2000000),(575377/1000000)), ((676401/1000000),(47529/62500)), ((452257/500000),1), ((30309/125000),(4499/10000)), ((931/6250),(379317/1000000)), ((944943/1000000),1)]
def cutGroup4 : List Cut := [⟨23,7,false,(52563/200000)⟩, ⟨24,7,true,(679/4000)⟩, ⟨25,6,false,(524469/1000000)⟩, ⟨26,1,false,(395751/1000000)⟩, ⟨27,9,false,(388161/500000)⟩, ⟨28,8,false,(575377/1000000)⟩, ⟨28,9,false,(47529/62500)⟩, ⟨28,12,true,(931/6250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((103077/500000),(348271/1000000)), ((11781/40000),(395751/1000000)), ((338907/500000),(774577/1000000)), ((4249/8000),(163757/250000)), ((314763/500000),(774577/1000000)), ((169617/250000),(191793/250000)), ((49471/125000),(524469/1000000)), ((679/4000),(52563/200000)), ((961057/2000000),(575377/1000000)), ((676401/1000000),(47529/62500)), ((452257/500000),1), ((30309/125000),(2931/8000)), ((19179/125000),(379317/1000000)), ((944943/1000000),1)]
def cutGroup5 : List Cut := [⟨29,4,true,(314763/500000)⟩, ⟨30,4,false,(102311/125000)⟩, ⟨31,2,false,(774577/1000000)⟩, ⟨31,11,false,(2931/8000)⟩, ⟨32,4,false,(774577/1000000)⟩, ⟨33,12,true,(19179/125000)⟩, ⟨34,0,true,(103077/500000)⟩, ⟨35,1,true,(11781/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((17793/62500),(348271/1000000)), ((11781/40000),(395751/1000000)), ((338907/500000),(774577/1000000)), ((4249/8000),(632499/1000000)), ((314763/500000),(11418/15625)), ((169617/250000),(191793/250000)), ((403647/1000000),(248497/500000)), ((48861/200000),(52563/200000)), ((961057/2000000),(575377/1000000)), ((676401/1000000),(694911/1000000)), ((452257/500000),1), ((30309/125000),(2931/8000)), ((19179/125000),(377649/1000000)), ((944943/1000000),1)]
def cutGroup6 : List Cut := [⟨35,4,false,(11418/15625)⟩, ⟨35,6,false,(248497/500000)⟩, ⟨35,7,true,(48861/200000)⟩, ⟨35,9,false,(694911/1000000)⟩, ⟨36,6,true,(403647/1000000)⟩, ⟨37,12,false,(377649/1000000)⟩, ⟨38,3,false,(632499/1000000)⟩, ⟨1,0,true,(17793/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨2,1,true,(330493/1000000)⟩, ⟨3,11,true,(298459/1000000)⟩, ⟨4,2,true,(744193/1000000)⟩, ⟨4,4,true,(65441/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state124, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state124, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor5.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor5 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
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
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hkept124 := retain_endpoints hstate123 retainChecked124
  have hstate124 := replayWithCorners_sound hs hx hr hkept124 checked124
  exact coordinate_false p hbox hs hstate124


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(961057/2000000),false⟩)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmmpppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpmph
