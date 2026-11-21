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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppmpmpmp

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpmpmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmph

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

def splitBox : Box := [((127733/1000000),(9519/20000)), ((124257/1000000),(434711/1000000)), ((284699/500000),(218811/250000)), ((106241/200000),(218811/250000)), ((531141/1000000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(645397/1000000)), ((123837/1000000),(382751/1000000)), ((243489/500000),(343331/500000)), ((10459/25000),(782929/1000000)), ((209283/250000),1), ((129847/1000000),(475387/1000000)), ((124257/1000000),(246643/500000)), ((814023/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9068593857/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-58713899151/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((28657915693/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-2752279391/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-41926037139/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6175671853/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-74227/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17551183141/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-17437679991/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1076645193/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1227711341/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,4) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (102510147669/125000000000)⟩, ⟨148, false, (186386668923/250000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨139, false, (67234600061/100000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨124, false, (876048807817/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨235, false, (750987/1000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨18, false, (74843/100000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3165364809/10000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124325118579/1000000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (389884526013/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨245, true, (44928783737/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (106480135167/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (11170910933/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (102510147669/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((102510147669/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (186386668923/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((186386668923/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (642216244567/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((642216244567/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (67234600061/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((67234600061/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (194133/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((194133/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (218811/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((218811/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (205052247351/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((205052247351/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (103295472071/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((103295472071/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (750987/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((750987/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (205727583313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((205727583313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (820689714879/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((820689714879/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (652776204971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((652776204971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (876048807817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((876048807817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (657987022881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((657987022881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (750987/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((750987/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (164324216457/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((164324216457/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (436002160351/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((436002160351/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (74843/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((74843/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (435572083963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((435572083963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51383298731/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51383298731/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (413227679393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((413227679393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (237814714463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((237814714463/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16376471673/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16376471673/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (218811/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218811/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (103178709717/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((103178709717/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (475880043309/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((475880043309/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (12887653627/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((12887653627/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3165364809/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3165364809/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (124325118579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124325118579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535878632109/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535878632109/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (106241/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-106241/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31189/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31189/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (41926037139/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-41926037139/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (389884526013/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-389884526013/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (106241/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-106241/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (44928783737/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-44928783737/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (106480135167/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-106480135167/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (11170910933/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11170910933/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 57, 79, 59, 7], ⟨24, true, (105373/500000)⟩⟩, ⟨.polynomial 1, [82, 52, 80, 54, 8], ⟨29, true, (54751/500000)⟩⟩, ⟨.polynomial 2, [60, 53, 58, 54, 14], ⟨269, true, (154419/1000000)⟩⟩, ⟨.polynomial 3, [80, 51, 76, 53, 28], ⟨358, true, (3009/25000)⟩⟩, ⟨.polynomial 4, [82, 50, 79, 53, 27], ⟨346, true, (63083/500000)⟩⟩, ⟨.polynomial 5, [81, 53, 78, 54, 30], ⟨138, true, (26373/125000)⟩⟩, ⟨.polynomial 6, [83, 52, 81, 53, 29], ⟨356, true, (10913/62500)⟩⟩, ⟨.polynomial 7, [84, 62, 76, 72, 34], ⟨357, true, (140427/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (140427/1000000)⟩, ⟨356, true, (10913/62500)⟩, ⟨138, true, (26373/125000)⟩, ⟨346, true, (63083/500000)⟩, ⟨358, true, (3009/25000)⟩, ⟨269, true, (154419/1000000)⟩, ⟨29, true, (54751/500000)⟩, ⟨24, true, (105373/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 41, 75, 55, 11], ⟨15, true, (22543/200000)⟩⟩, ⟨.polynomial 9, [85, 38, 76, 3, 27], ⟨139, true, (65111/500000)⟩⟩, ⟨.polynomial 10, [84, 65, 79, 73, 14], ⟨27, true, (26731/200000)⟩⟩, ⟨.polynomial 11, [9, 40, 78, 62, 28], ⟨129, true, (109051/1000000)⟩⟩, ⟨.polynomial 12, [73, 40, 63, 56, 14], ⟨279, true, (140901/1000000)⟩⟩, ⟨.polynomial 13, [73, 86, 54, 95, 70, 90, 38], ⟨258, true, (152899/500000)⟩⟩, ⟨.polynomial 14, [73, 89, 53, 96, 72, 90, 39], ⟨126, true, (122719/1000000)⟩⟩, ⟨.polynomial 15, [91, 73, 61, 14, 90, 74, 31], ⟨16, true, (36113/250000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (36113/250000)⟩, ⟨126, true, (122719/1000000)⟩, ⟨258, true, (152899/500000)⟩, ⟨279, true, (140901/1000000)⟩, ⟨129, true, (109051/1000000)⟩, ⟨27, true, (26731/200000)⟩, ⟨139, true, (65111/500000)⟩, ⟨15, true, (22543/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 81, 59, 71, 60, 2, 24], ⟨378, true, (10697/100000)⟩⟩, ⟨.polynomial 17, [67, 97, 89, 81, 94, 75, 42], ⟨256, true, (61841/500000)⟩⟩, ⟨.polynomial 18, [96, 73, 68, 7, 90, 81, 42], ⟨247, true, (14597/100000)⟩⟩, ⟨.polynomial 19, [18, 12, 77, 96, 99, 69, 34], ⟨46, true, (150391/1000000)⟩⟩, ⟨.polynomial 20, [78, 14, 72, 69, 77, 66, 34], ⟨468, true, (28867/200000)⟩⟩, ⟨.polynomial 21, [50, 85, 72, 67, 9, 66, 28], ⟨369, true, (4871/40000)⟩⟩, ⟨.polynomial 22, [72, 88, 94, 67, 99, 1, 47], ⟨568, true, (166843/1000000)⟩⟩, ⟨.polynomial 23, [100, 53, 14, 67, 99, 55, 28], ⟨79, true, (115363/1000000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (115363/1000000)⟩, ⟨568, true, (166843/1000000)⟩, ⟨369, true, (4871/40000)⟩, ⟨468, true, (28867/200000)⟩, ⟨46, true, (150391/1000000)⟩, ⟨247, true, (14597/100000)⟩, ⟨256, true, (61841/500000)⟩, ⟨378, true, (10697/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 93, 79], ⟨25, true, (63931/200000)⟩⟩, ⟨.polynomial 25, [100, 5, 20], ⟨34, true, (369557/1000000)⟩⟩, ⟨.polynomial 26, [101, 10, 72], ⟨13, true, (82613/250000)⟩⟩, ⟨.polynomial 27, [91, 85, 22], ⟨234, true, (156083/500000)⟩⟩, ⟨.polynomial 28, [92, 10, 21], ⟨235, true, (39129/100000)⟩⟩, ⟨.polynomial 29, [93, 26, 7], ⟨239, true, (184597/500000)⟩⟩, ⟨.polynomial 30, [88, 82, 9], ⟨248, true, (66067/200000)⟩⟩, ⟨.polynomial 31, [13, 83, 8], ⟨258, true, (15341/40000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (15341/40000)⟩, ⟨248, true, (66067/200000)⟩, ⟨239, true, (184597/500000)⟩, ⟨235, true, (39129/100000)⟩, ⟨234, true, (156083/500000)⟩, ⟨13, true, (82613/250000)⟩, ⟨34, true, (369557/1000000)⟩, ⟨25, true, (63931/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 19, 64], ⟨259, true, (326901/1000000)⟩⟩, ⟨.polynomial 33, [25, 77, 65], ⟨359, true, (326427/1000000)⟩⟩, ⟨.polynomial 34, [17, 78, 62], ⟨389, true, (29297/100000)⟩⟩, ⟨.polynomial 35, [2, 62], ⟨59, true, (120987/1000000)⟩⟩, ⟨.polynomial 36, [110, 58], ⟨78, true, (74641/500000)⟩⟩, ⟨.polynomial 37, [3, 39], ⟨589, true, (121503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 93, 107, 27, 115, 9], ⟨357, true, (156633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 94, 108, 28, 107, 7], ⟨578, true, (58411/500000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (58411/500000)⟩, ⟨357, true, (156633/1000000)⟩, ⟨589, true, (121503/1000000)⟩, ⟨78, true, (74641/500000)⟩, ⟨59, true, (120987/1000000)⟩, ⟨389, true, (29297/100000)⟩, ⟨359, true, (326427/1000000)⟩, ⟨259, true, (326901/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 86, 24, 115, 14, 89], ⟨346, true, (63941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 87, 25, 116, 113, 91, 83], ⟨456, true, (146379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 88, 26, 117, 110, 38, 76], ⟨568, true, (23949/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 88, 109, 118, 114, 92, 80], ⟨146, true, (328313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 89, 110, 119, 111, 34, 73], ⟨169, true, (68323/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 81, 21, 115, 125, 103, 42], ⟨267, true, (99947/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [66, 82, 22, 116, 119, 94, 11], ⟨378, true, (136661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 7, 10, 116, 114, 80, 76], ⟨179, true, (14107/125000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (14107/125000)⟩, ⟨378, true, (136661/1000000)⟩, ⟨267, true, (99947/1000000)⟩, ⟨169, true, (68323/500000)⟩, ⟨146, true, (328313/1000000)⟩, ⟨568, true, (23949/125000)⟩, ⟨456, true, (146379/1000000)⟩, ⟨346, true, (63941/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨179, true, (14107/125000)⟩, ⟨378, true, (136661/1000000)⟩, ⟨267, true, (99947/1000000)⟩, ⟨169, true, (68323/500000)⟩, ⟨146, true, (328313/1000000)⟩, ⟨568, true, (23949/125000)⟩, ⟨456, true, (146379/1000000)⟩, ⟨346, true, (63941/500000)⟩, ⟨578, true, (58411/500000)⟩, ⟨357, true, (156633/1000000)⟩, ⟨589, true, (121503/1000000)⟩, ⟨78, true, (74641/500000)⟩, ⟨59, true, (120987/1000000)⟩, ⟨259, true, (326901/1000000)⟩, ⟨248, true, (66067/200000)⟩, ⟨239, true, (184597/500000)⟩, ⟨235, true, (39129/100000)⟩, ⟨234, true, (156083/500000)⟩, ⟨13, true, (82613/250000)⟩, ⟨25, true, (63931/200000)⟩, ⟨79, true, (115363/1000000)⟩, ⟨46, true, (150391/1000000)⟩, ⟨247, true, (14597/100000)⟩, ⟨256, true, (61841/500000)⟩, ⟨126, true, (122719/1000000)⟩, ⟨279, true, (140901/1000000)⟩, ⟨129, true, (109051/1000000)⟩, ⟨356, true, (10913/62500)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨148, false, (186386668923/250000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨124, false, (876048807817/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 23, 24, 28, 29, 30, 33, 35, 36, 41, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 83, 84, 85, 86, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 106, 107, 110, 112, 114, 115, 117, 118, 119, 120, 121, 123, 125, 127, 128, 129, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [43, 53, 20, 11, 83, 62, 61], ⟨457, true, (112837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 8, 75, 78, 20, 87, 84], ⟨56, true, (345627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 9, 76, 79, 91, 20, 84], ⟨16, true, (152913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 10, 77, 80, 76, 12, 2], ⟨567, true, (10481/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [45, 69, 28, 81, 18, 71, 63], ⟨468, true, (76417/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 70, 29, 82, 30, 68, 5], ⟨679, true, (6411/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 66, 78, 28, 19, 67, 62], ⟨579, true, (11783/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [46, 2, 78, 81, 47, 36], ⟨146, false, (91581/125000)⟩⟩]
def state6 : List Endpoint := [⟨146, false, (91581/125000)⟩, ⟨579, true, (11783/100000)⟩, ⟨679, true, (6411/62500)⟩, ⟨468, true, (76417/500000)⟩, ⟨567, true, (10481/100000)⟩, ⟨16, true, (152913/1000000)⟩, ⟨56, true, (345627/1000000)⟩, ⟨457, true, (112837/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 65, 80, 81, 25, 77, 76], ⟨347, true, (192051/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 66, 81, 82, 83, 15, 13], ⟨467, true, (1333/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [47, 67, 82, 83, 24, 72, 69], ⟨478, true, (35243/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [44, 69, 74, 2, 29, 93, 90], ⟨17, true, (141013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 70, 75, 3, 77, 16, 15], ⟨167, true, (1299/10000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [43, 66, 76, 14, 28, 83], ⟨279, true, (76981/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [42, 69, 22, 71, 33, 103, 101], ⟨27, true, (34949/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 70, 23, 72, 101, 33, 99], ⟨37, true, (333391/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (333391/1000000)⟩, ⟨27, true, (34949/250000)⟩, ⟨279, true, (76981/500000)⟩, ⟨167, true, (1299/10000)⟩, ⟨17, true, (141013/1000000)⟩, ⟨478, true, (35243/250000)⟩, ⟨467, true, (1333/10000)⟩, ⟨347, true, (192051/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 71, 24, 73, 43, 81, 80], ⟨367, true, (51127/500000)⟩⟩, ⟨.polynomial 38, [31, 68], ⟨48, true, (245343/1000000)⟩⟩, ⟨.polynomial 39, [104, 65], ⟨58, true, (438217/1000000)⟩⟩, ⟨.polynomial 40, [37, 66], ⟨18, true, (9819/40000)⟩⟩, ⟨.polynomial 41, [74, 50], ⟨139, true, (1457/8000)⟩⟩, ⟨.polynomial 42, [4, 17], ⟨35, true, (356957/500000)⟩⟩, ⟨.polynomial 43, [24, 16], ⟨289, true, (709373/1000000)⟩⟩, ⟨.polynomial 44, [8, 103, 96], ⟨25, true, (81449/250000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (81449/250000)⟩, ⟨289, true, (709373/1000000)⟩, ⟨35, true, (356957/500000)⟩, ⟨139, true, (1457/8000)⟩, ⟨18, true, (9819/40000)⟩, ⟨58, true, (438217/1000000)⟩, ⟨48, true, (245343/1000000)⟩, ⟨367, true, (51127/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [109, 45, 31], ⟨34, true, (371273/1000000)⟩⟩, ⟨.polynomial 46, [110, 22, 90], ⟨13, true, (338913/1000000)⟩⟩, ⟨.polynomial 47, [107, 106, 25], ⟨45, true, (298837/1000000)⟩⟩, ⟨.polynomial 48, [108, 15, 87], ⟨14, true, (327013/1000000)⟩⟩, ⟨.polynomial 49, [105, 30, 11], ⟨237, true, (295201/1000000)⟩⟩, ⟨.polynomial 50, [103, 100, 24], ⟨248, true, (169417/500000)⟩⟩, ⟨.polynomial 51, [52, 16, 88], ⟨249, true, (98233/250000)⟩⟩, ⟨.polynomial 52, [54, 102, 36], ⟨258, true, (204137/500000)⟩⟩]
def state9 : List Endpoint := [⟨258, true, (204137/500000)⟩, ⟨249, true, (98233/250000)⟩, ⟨248, true, (169417/500000)⟩, ⟨237, true, (295201/1000000)⟩, ⟨14, true, (327013/1000000)⟩, ⟨45, true, (298837/1000000)⟩, ⟨13, true, (338913/1000000)⟩, ⟨34, true, (371273/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨258, true, (204137/500000)⟩, ⟨249, true, (98233/250000)⟩, ⟨248, true, (169417/500000)⟩, ⟨237, true, (295201/1000000)⟩, ⟨14, true, (327013/1000000)⟩, ⟨45, true, (298837/1000000)⟩, ⟨13, true, (338913/1000000)⟩, ⟨34, true, (371273/1000000)⟩, ⟨25, true, (81449/250000)⟩, ⟨289, true, (709373/1000000)⟩, ⟨35, true, (356957/500000)⟩, ⟨139, true, (1457/8000)⟩, ⟨18, true, (9819/40000)⟩, ⟨58, true, (438217/1000000)⟩, ⟨48, true, (245343/1000000)⟩, ⟨37, true, (333391/1000000)⟩, ⟨167, true, (1299/10000)⟩, ⟨478, true, (35243/250000)⟩, ⟨467, true, (1333/10000)⟩, ⟨146, false, (91581/125000)⟩, ⟨579, true, (11783/100000)⟩, ⟨679, true, (6411/62500)⟩, ⟨567, true, (10481/100000)⟩, ⟨56, true, (345627/1000000)⟩, ⟨457, true, (112837/1000000)⟩, ⟨179, true, (14107/125000)⟩, ⟨378, true, (136661/1000000)⟩, ⟨589, true, (121503/1000000)⟩, ⟨59, true, (120987/1000000)⟩, ⟨239, true, (184597/500000)⟩, ⟨235, true, (39129/100000)⟩, ⟨129, true, (109051/1000000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 24, 25, 26, 28, 30, 31, 32, 33, 42, 44, 47, 48, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 119, 120, 121, 122] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [26, 63, 55], ⟨389, true, (322661/1000000)⟩⟩, ⟨.polynomial 54, [61, 19, 17], ⟨146, true, (1781/5000)⟩⟩, ⟨.polynomial 55, [62, 19, 58], ⟨148, true, (81743/250000)⟩⟩, ⟨.polynomial 56, [25, 23, 24], ⟨569, true, (10163/31250)⟩⟩, ⟨.polynomial 57, [60, 29, 59], ⟨189, true, (37357/125000)⟩⟩, ⟨.polynomial 58, [15, 83, 11, 33, 53], ⟨15, true, (2599/20000)⟩⟩, ⟨.polynomial 0, [91, 8, 89, 80, 43], ⟨24, true, (5437/25000)⟩⟩, ⟨.polynomial 1, [92, 16, 90, 38, 44], ⟨29, true, (116651/1000000)⟩⟩]
def state10 : List Endpoint := [⟨29, true, (116651/1000000)⟩, ⟨24, true, (5437/25000)⟩, ⟨15, true, (2599/20000)⟩, ⟨189, true, (37357/125000)⟩, ⟨569, true, (10163/31250)⟩, ⟨148, true, (81743/250000)⟩, ⟨146, true, (1781/5000)⟩, ⟨389, true, (322661/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [81, 17, 9, 78, 50], ⟨269, true, (157043/1000000)⟩⟩, ⟨.polynomial 3, [19, 76, 90, 78, 61], ⟨358, true, (122603/1000000)⟩⟩, ⟨.polynomial 6, [20, 75, 92, 76, 60], ⟨356, true, (35487/200000)⟩⟩, ⟨.polynomial 59, [17, 1, 92, 77, 62], ⟨138, true, (43659/200000)⟩⟩, ⟨.polynomial 60, [20, 81, 17, 42, 63], ⟨245, true, (180037/1000000)⟩⟩, ⟨.polynomial 7, [23, 85, 92, 43, 67], ⟨357, true, (159507/1000000)⟩⟩, ⟨.polynomial 10, [29, 86, 93, 17, 48], ⟨27, true, (37641/250000)⟩⟩, ⟨.polynomial 61, [17, 42, 24, 77, 54], ⟨489, true, (130197/1000000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (130197/1000000)⟩, ⟨27, true, (37641/250000)⟩, ⟨357, true, (159507/1000000)⟩, ⟨245, true, (180037/1000000)⟩, ⟨138, true, (43659/200000)⟩, ⟨356, true, (35487/200000)⟩, ⟨358, true, (122603/1000000)⟩, ⟨269, true, (157043/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [8, 11, 94, 25, 61], ⟨129, true, (57817/500000)⟩⟩, ⟨.polynomial 12, [46, 72, 26, 80, 50], ⟨279, true, (39047/250000)⟩⟩, ⟨.polynomial 14, [92, 100, 16, 104, 91, 24, 70], ⟨126, true, (138167/1000000)⟩⟩, ⟨.polynomial 62, [6, 96, 81, 103, 21, 42, 58], ⟨46, true, (173169/1000000)⟩⟩, ⟨.polynomial 15, [26, 93, 85, 13, 102, 94, 64], ⟨16, true, (76941/500000)⟩⟩, ⟨.polynomial 16, [76, 51, 20, 93, 84, 21, 59], ⟨378, true, (138973/1000000)⟩⟩, ⟨.polynomial 17, [91, 106, 27, 98, 32, 95, 74], ⟨256, true, (128161/1000000)⟩⟩, ⟨.polynomial 18, [30, 95, 92, 8, 28, 26, 74], ⟨247, true, (80851/500000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (80851/500000)⟩, ⟨256, true, (128161/1000000)⟩, ⟨378, true, (138973/1000000)⟩, ⟨16, true, (76941/500000)⟩, ⟨46, true, (173169/1000000)⟩, ⟨126, true, (138167/1000000)⟩, ⟨279, true, (39047/250000)⟩, ⟨129, true, (57817/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [92, 94, 22, 99, 89, 26, 61], ⟨346, true, (69001/500000)⟩⟩, ⟨.polynomial 20, [98, 13, 95, 93, 27, 90, 68], ⟨468, true, (6153/40000)⟩⟩, ⟨.polynomial 21, [21, 102, 35, 91, 9, 90, 63], ⟨369, true, (1581/12500)⟩⟩, ⟨.polynomial 64, [29, 47, 11, 99, 36, 51, 68], ⟨578, true, (4713/31250)⟩⟩, ⟨.polynomial 23, [38, 53, 22, 91, 34, 48, 63], ⟨79, true, (151487/1000000)⟩⟩, ⟨.polynomial 24, [14, 108, 101], ⟨25, true, (84141/250000)⟩⟩, ⟨.polynomial 25, [112, 10, 5], ⟨34, true, (404171/1000000)⟩⟩, ⟨.polynomial 26, [113, 10, 96], ⟨13, true, (169941/500000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (169941/500000)⟩, ⟨34, true, (404171/1000000)⟩, ⟨25, true, (84141/250000)⟩, ⟨79, true, (151487/1000000)⟩, ⟨578, true, (4713/31250)⟩, ⟨369, true, (1581/12500)⟩, ⟨468, true, (6153/40000)⟩, ⟨346, true, (69001/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [108, 105, 7], ⟨234, true, (162001/500000)⟩⟩, ⟨.polynomial 28, [109, 10, 22], ⟨235, true, (99649/250000)⟩⟩, ⟨.polynomial 29, [110, 25, 7], ⟨239, true, (376523/1000000)⟩⟩, ⟨.polynomial 30, [108, 105, 9], ⟨248, true, (13593/40000)⟩⟩, ⟨.polynomial 65, [12, 18, 95], ⟨249, true, (41089/100000)⟩⟩, ⟨.polynomial 32, [109, 19, 57], ⟨259, true, (183509/500000)⟩⟩, ⟨.polynomial 33, [24, 101, 58], ⟨359, true, (370337/1000000)⟩⟩, ⟨.polynomial 34, [17, 102, 94], ⟨389, true, (324973/1000000)⟩⟩]
def state14 : List Endpoint := [⟨389, true, (324973/1000000)⟩, ⟨359, true, (370337/1000000)⟩, ⟨259, true, (183509/500000)⟩, ⟨249, true, (41089/100000)⟩, ⟨248, true, (13593/40000)⟩, ⟨239, true, (376523/1000000)⟩, ⟨235, true, (99649/250000)⟩, ⟨234, true, (162001/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨389, true, (324973/1000000)⟩, ⟨359, true, (370337/1000000)⟩, ⟨259, true, (183509/500000)⟩, ⟨249, true, (41089/100000)⟩, ⟨248, true, (13593/40000)⟩, ⟨239, true, (376523/1000000)⟩, ⟨235, true, (99649/250000)⟩, ⟨234, true, (162001/500000)⟩, ⟨13, true, (169941/500000)⟩, ⟨34, true, (404171/1000000)⟩, ⟨25, true, (84141/250000)⟩, ⟨79, true, (151487/1000000)⟩, ⟨578, true, (4713/31250)⟩, ⟨369, true, (1581/12500)⟩, ⟨346, true, (69001/500000)⟩, ⟨247, true, (80851/500000)⟩, ⟨256, true, (128161/1000000)⟩, ⟨16, true, (76941/500000)⟩, ⟨126, true, (138167/1000000)⟩, ⟨279, true, (39047/250000)⟩, ⟨129, true, (57817/500000)⟩, ⟨27, true, (37641/250000)⟩, ⟨245, true, (180037/1000000)⟩, ⟨356, true, (35487/200000)⟩, ⟨358, true, (122603/1000000)⟩, ⟨269, true, (157043/1000000)⟩, ⟨189, true, (37357/125000)⟩, ⟨569, true, (10163/31250)⟩, ⟨148, true, (81743/250000)⟩, ⟨14, true, (327013/1000000)⟩, ⟨45, true, (298837/1000000)⟩, ⟨289, true, (709373/1000000)⟩, ⟨35, true, (356957/500000)⟩, ⟨139, true, (1457/8000)⟩, ⟨18, true, (9819/40000)⟩, ⟨58, true, (438217/1000000)⟩, ⟨48, true, (245343/1000000)⟩, ⟨37, true, (333391/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 36, 37, 44, 45, 49, 50, 51, 52, 53, 54, 55, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 66, [65, 12, 63], ⟨158, true, (21051/62500)⟩⟩, ⟨.polynomial 35, [3, 62], ⟨59, true, (27167/200000)⟩⟩, ⟨.polynomial 36, [39, 58], ⟨78, true, (35677/200000)⟩⟩, ⟨.polynomial 37, [4, 43], ⟨589, true, (137847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [65, 83, 90, 25, 13, 11, 80], ⟨347, true, (96919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 84, 91, 26, 37, 11], ⟨357, true, (80281/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 85, 92, 27, 42, 10, 75], ⟨478, true, (150609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 84, 91, 98, 37, 29, 76], ⟨456, true, (30047/200000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (30047/200000)⟩, ⟨478, true, (150609/1000000)⟩, ⟨357, true, (80281/500000)⟩, ⟨347, true, (96919/500000)⟩, ⟨589, true, (137847/1000000)⟩, ⟨78, true, (35677/200000)⟩, ⟨59, true, (27167/200000)⟩, ⟨158, true, (21051/62500)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 80, 25, 97, 43, 32, 7], ⟨568, true, (197823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 80, 93, 98, 38, 84, 37], ⟨146, true, (366913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 81, 94, 99, 95, 43, 36], ⟨169, true, (150677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 77, 22, 98, 102, 91, 36], ⟨267, true, (25061/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [66, 78, 23, 99, 100, 86, 12], ⟨378, true, (140281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 25, 10, 99, 98, 77, 39], ⟨179, true, (3593/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 76, 25, 11, 44, 83, 82], ⟨457, true, (14369/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 29, 95, 98, 25, 47, 45], ⟨56, true, (182743/500000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (182743/500000)⟩, ⟨457, true, (14369/125000)⟩, ⟨179, true, (3593/31250)⟩, ⟨378, true, (140281/1000000)⟩, ⟨267, true, (25061/250000)⟩, ⟨169, true, (150677/1000000)⟩, ⟨146, true, (366913/1000000)⟩, ⟨568, true, (197823/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [67, 30, 96, 99, 108, 24, 45], ⟨16, true, (161041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 31, 97, 100, 96, 11, 2], ⟨567, true, (21133/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [68, 90, 36, 101, 22, 92, 46], ⟨468, true, (32191/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 91, 37, 102, 38, 89, 5], ⟨679, true, (105037/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [69, 1, 97, 100, 23, 51], ⟨269, true, (79801/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 86, 99, 100, 101, 13, 11], ⟨467, true, (138659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 88, 92, 17, 94, 12, 11], ⟨167, true, (17211/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [63, 85, 93, 10, 31, 57, 108], ⟨17, true, (150831/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (150831/1000000)⟩, ⟨167, true, (17211/125000)⟩, ⟨467, true, (138659/1000000)⟩, ⟨269, true, (79801/500000)⟩, ⟨679, true, (105037/1000000)⟩, ⟨468, true, (32191/200000)⟩, ⟨567, true, (21133/200000)⟩, ⟨16, true, (161041/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [64, 86, 94, 11, 29, 55], ⟨279, true, (157249/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [63, 2, 3, 92, 93, 89, 52], ⟨579, true, (30619/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 89, 38, 91, 58, 34, 114], ⟨37, true, (339517/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 90, 39, 92, 50, 99, 98], ⟨367, true, (4103/40000)⟩⟩, ⟨.polynomial 38, [32, 88], ⟨48, true, (31549/125000)⟩⟩, ⟨.polynomial 39, [61, 85], ⟨58, true, (450791/1000000)⟩⟩, ⟨.polynomial 40, [38, 86], ⟨18, true, (789/3125)⟩⟩, ⟨.polynomial 41, [57, 71], ⟨139, true, (195087/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (195087/1000000)⟩, ⟨18, true, (789/3125)⟩, ⟨58, true, (450791/1000000)⟩, ⟨48, true, (31549/125000)⟩, ⟨367, true, (4103/40000)⟩, ⟨37, true, (339517/1000000)⟩, ⟨579, true, (30619/250000)⟩, ⟨279, true, (157249/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨139, true, (195087/1000000)⟩, ⟨18, true, (789/3125)⟩, ⟨58, true, (450791/1000000)⟩, ⟨48, true, (31549/125000)⟩, ⟨367, true, (4103/40000)⟩, ⟨37, true, (339517/1000000)⟩, ⟨579, true, (30619/250000)⟩, ⟨279, true, (157249/1000000)⟩, ⟨17, true, (150831/1000000)⟩, ⟨167, true, (17211/125000)⟩, ⟨467, true, (138659/1000000)⟩, ⟨269, true, (79801/500000)⟩, ⟨679, true, (105037/1000000)⟩, ⟨468, true, (32191/200000)⟩, ⟨567, true, (21133/200000)⟩, ⟨16, true, (161041/1000000)⟩, ⟨56, true, (182743/500000)⟩, ⟨457, true, (14369/125000)⟩, ⟨179, true, (3593/31250)⟩, ⟨378, true, (140281/1000000)⟩, ⟨267, true, (25061/250000)⟩, ⟨568, true, (197823/1000000)⟩, ⟨478, true, (150609/1000000)⟩, ⟨589, true, (137847/1000000)⟩, ⟨59, true, (27167/200000)⟩, ⟨235, true, (99649/250000)⟩, ⟨34, true, (404171/1000000)⟩, ⟨25, true, (84141/250000)⟩, ⟨369, true, (1581/12500)⟩, ⟨247, true, (80851/500000)⟩, ⟨256, true, (128161/1000000)⟩, ⟨129, true, (57817/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 30, 38, 41, 42, 45, 47, 48, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [4, 14], ⟨35, true, (71509/100000)⟩⟩, ⟨.polynomial 43, [21, 13], ⟨289, true, (712131/1000000)⟩⟩, ⟨.polynomial 46, [85, 17, 68], ⟨13, true, (347041/1000000)⟩⟩, ⟨.polynomial 47, [84, 83, 20], ⟨45, true, (37619/125000)⟩⟩, ⟨.polynomial 48, [85, 12, 65], ⟨14, true, (336831/1000000)⟩⟩, ⟨.polynomial 49, [82, 25, 9], ⟨237, true, (295819/1000000)⟩⟩, ⟨.polynomial 67, [83, 17, 34], ⟨239, true, (189541/500000)⟩⟩, ⟨.polynomial 50, [81, 78, 20], ⟨248, true, (69391/200000)⟩⟩]
def state19 : List Endpoint := [⟨248, true, (69391/200000)⟩, ⟨239, true, (189541/500000)⟩, ⟨237, true, (295819/1000000)⟩, ⟨14, true, (336831/1000000)⟩, ⟨45, true, (37619/125000)⟩, ⟨13, true, (347041/1000000)⟩, ⟨289, true, (712131/1000000)⟩, ⟨35, true, (71509/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [37, 15, 68], ⟨249, true, (411951/1000000)⟩⟩, ⟨.polynomial 52, [39, 80, 30], ⟨258, true, (52373/125000)⟩⟩, ⟨.polynomial 53, [29, 74, 66], ⟨389, true, (326281/1000000)⟩⟩, ⟨.polynomial 54, [72, 21, 20], ⟨146, true, (369347/1000000)⟩⟩, ⟨.polynomial 55, [73, 34, 69], ⟨148, true, (336609/1000000)⟩⟩, ⟨.polynomial 56, [27, 19, 25], ⟨569, true, (166589/500000)⟩⟩, ⟨.polynomial 57, [71, 32, 70], ⟨189, true, (18811/62500)⟩⟩, ⟨.polynomial 58, [14, 94, 12, 39, 64], ⟨15, true, (137507/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (137507/1000000)⟩, ⟨189, true, (18811/62500)⟩, ⟨569, true, (166589/500000)⟩, ⟨148, true, (336609/1000000)⟩, ⟨146, true, (369347/1000000)⟩, ⟨389, true, (326281/1000000)⟩, ⟨258, true, (52373/125000)⟩, ⟨249, true, (411951/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 1, [102, 14, 100, 47, 54], ⟨29, true, (7449/62500)⟩⟩, ⟨.polynomial 2, [91, 15, 8, 88, 60], ⟨269, true, (80073/500000)⟩⟩, ⟨.polynomial 3, [17, 86, 100, 88, 71], ⟨358, true, (7671/62500)⟩⟩, ⟨.polynomial 6, [18, 85, 102, 86, 70], ⟨356, true, (88801/500000)⟩⟩, ⟨.polynomial 60, [47, 90, 16, 45, 72], ⟨245, true, (18503/100000)⟩⟩, ⟨.polynomial 7, [20, 94, 101, 46, 76], ⟨357, true, (160731/1000000)⟩⟩, ⟨.polynomial 10, [27, 95, 102, 16, 57], ⟨27, true, (152179/1000000)⟩⟩, ⟨.polynomial 61, [15, 46, 21, 86, 63], ⟨489, true, (138599/1000000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (138599/1000000)⟩, ⟨27, true, (152179/1000000)⟩, ⟨357, true, (160731/1000000)⟩, ⟨245, true, (18503/100000)⟩, ⟨356, true, (88801/500000)⟩, ⟨358, true, (7671/62500)⟩, ⟨269, true, (80073/500000)⟩, ⟨29, true, (7449/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [7, 9, 103, 22, 70], ⟨129, true, (58543/500000)⟩⟩, ⟨.polynomial 12, [18, 81, 23, 89, 59], ⟨279, true, (158019/1000000)⟩⟩, ⟨.polynomial 14, [101, 109, 14, 113, 100, 23, 79], ⟨126, true, (35141/250000)⟩⟩, ⟨.polynomial 62, [6, 105, 90, 112, 19, 43, 67], ⟨46, true, (185517/1000000)⟩⟩, ⟨.polynomial 16, [84, 53, 17, 101, 92, 18, 67], ⟨378, true, (35413/250000)⟩⟩, ⟨.polynomial 17, [99, 114, 25, 106, 28, 103, 82], ⟨256, true, (32133/250000)⟩⟩, ⟨.polynomial 18, [56, 103, 100, 7, 26, 24, 82], ⟨247, true, (83177/500000)⟩⟩, ⟨.polynomial 63, [100, 102, 19, 107, 97, 23, 69], ⟨346, true, (28079/200000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (28079/200000)⟩, ⟨247, true, (83177/500000)⟩, ⟨256, true, (32133/250000)⟩, ⟨378, true, (35413/250000)⟩, ⟨46, true, (185517/1000000)⟩, ⟨126, true, (35141/250000)⟩, ⟨279, true, (158019/1000000)⟩, ⟨129, true, (58543/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [17, 109, 30, 98, 7, 97, 70], ⟨369, true, (127193/1000000)⟩⟩, ⟨.polynomial 64, [25, 39, 9, 106, 31, 50, 75], ⟨578, true, (156717/1000000)⟩⟩, ⟨.polynomial 23, [33, 52, 18, 98, 31, 40, 70], ⟨79, true, (157111/1000000)⟩⟩, ⟨.polynomial 24, [12, 115, 108], ⟨25, true, (338179/1000000)⟩⟩, ⟨.polynomial 25, [119, 8, 4], ⟨34, true, (13091/31250)⟩⟩, ⟨.polynomial 27, [114, 111, 5], ⟨234, true, (65279/200000)⟩⟩, ⟨.polynomial 28, [115, 8, 18], ⟨235, true, (199567/500000)⟩⟩, ⟨.polynomial 29, [116, 21, 6], ⟨239, true, (380339/1000000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (380339/1000000)⟩, ⟨235, true, (199567/500000)⟩, ⟨234, true, (65279/200000)⟩, ⟨34, true, (13091/31250)⟩, ⟨25, true, (338179/1000000)⟩, ⟨79, true, (157111/1000000)⟩, ⟨578, true, (156717/1000000)⟩, ⟨369, true, (127193/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨239, true, (380339/1000000)⟩, ⟨235, true, (199567/500000)⟩, ⟨234, true, (65279/200000)⟩, ⟨34, true, (13091/31250)⟩, ⟨25, true, (338179/1000000)⟩, ⟨79, true, (157111/1000000)⟩, ⟨578, true, (156717/1000000)⟩, ⟨369, true, (127193/1000000)⟩, ⟨346, true, (28079/200000)⟩, ⟨247, true, (83177/500000)⟩, ⟨256, true, (32133/250000)⟩, ⟨378, true, (35413/250000)⟩, ⟨126, true, (35141/250000)⟩, ⟨279, true, (158019/1000000)⟩, ⟨129, true, (58543/500000)⟩, ⟨27, true, (152179/1000000)⟩, ⟨357, true, (160731/1000000)⟩, ⟨245, true, (18503/100000)⟩, ⟨356, true, (88801/500000)⟩, ⟨358, true, (7671/62500)⟩, ⟨269, true, (80073/500000)⟩, ⟨189, true, (18811/62500)⟩, ⟨569, true, (166589/500000)⟩, ⟨148, true, (336609/1000000)⟩, ⟨248, true, (69391/200000)⟩, ⟨14, true, (336831/1000000)⟩, ⟨45, true, (37619/125000)⟩, ⟨13, true, (347041/1000000)⟩, ⟨289, true, (712131/1000000)⟩, ⟨35, true, (71509/100000)⟩, ⟨139, true, (195087/1000000)⟩, ⟨18, true, (789/3125)⟩, ⟨58, true, (450791/1000000)⟩, ⟨48, true, (31549/125000)⟩, ⟨37, true, (339517/1000000)⟩, ⟨579, true, (30619/250000)⟩, ⟨16, true, (161041/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 26, 27, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [9, 13, 65], ⟨249, true, (417373/1000000)⟩⟩, ⟨.polynomial 32, [79, 14, 36], ⟨259, true, (74699/200000)⟩⟩, ⟨.polynomial 33, [18, 71, 37], ⟨359, true, (376207/1000000)⟩⟩, ⟨.polynomial 34, [14, 72, 64], ⟨389, true, (81913/250000)⟩⟩, ⟨.polynomial 66, [68, 10, 66], ⟨158, true, (342717/1000000)⟩⟩, ⟨.polynomial 35, [3, 65], ⟨59, true, (17279/125000)⟩⟩, ⟨.polynomial 36, [40, 61], ⟨78, true, (181663/1000000)⟩⟩, ⟨.polynomial 37, [4, 46], ⟨589, true, (2188/15625)⟩⟩]
def state24 : List Endpoint := [⟨589, true, (2188/15625)⟩, ⟨78, true, (181663/1000000)⟩, ⟨59, true, (17279/125000)⟩, ⟨158, true, (342717/1000000)⟩, ⟨389, true, (81913/250000)⟩, ⟨359, true, (376207/1000000)⟩, ⟨259, true, (74699/200000)⟩, ⟨249, true, (417373/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [68, 86, 93, 23, 11, 10, 83], ⟨347, true, (196311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 87, 94, 24, 38, 10], ⟨357, true, (160809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 88, 95, 25, 43, 34, 78], ⟨478, true, (30531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 87, 94, 101, 37, 28, 79], ⟨456, true, (18953/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 83, 48, 100, 44, 31, 7], ⟨568, true, (200541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 83, 96, 101, 38, 87, 36], ⟨146, true, (374701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [69, 84, 97, 102, 98, 44, 35], ⟨169, true, (76813/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [68, 80, 20, 101, 105, 94, 35], ⟨267, true, (20119/200000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (20119/200000)⟩, ⟨169, true, (76813/500000)⟩, ⟨146, true, (374701/1000000)⟩, ⟨568, true, (200541/1000000)⟩, ⟨456, true, (18953/125000)⟩, ⟨478, true, (30531/200000)⟩, ⟨357, true, (160809/1000000)⟩, ⟨347, true, (196311/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 22, 9, 101, 100, 79, 37], ⟨179, true, (57601/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 78, 22, 10, 43, 85, 84], ⟨457, true, (57589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 26, 97, 100, 22, 47, 44], ⟨56, true, (367499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [69, 27, 98, 101, 110, 46, 44], ⟨16, true, (163443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 28, 99, 102, 98, 10, 2], ⟨567, true, (26433/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [70, 92, 33, 103, 45, 94, 44], ⟨468, true, (6533/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 93, 34, 104, 35, 91, 5], ⟨679, true, (105327/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [71, 1, 99, 102, 22, 51], ⟨269, true, (80459/500000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (80459/500000)⟩, ⟨679, true, (105327/1000000)⟩, ⟨468, true, (6533/40000)⟩, ⟨567, true, (26433/250000)⟩, ⟨16, true, (163443/1000000)⟩, ⟨56, true, (367499/1000000)⟩, ⟨457, true, (57589/500000)⟩, ⟨179, true, (57601/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [70, 88, 101, 102, 103, 12, 10], ⟨467, true, (17487/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 90, 94, 16, 96, 11, 10], ⟨167, true, (139451/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [65, 87, 95, 37, 53, 57, 110], ⟨17, true, (76441/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [66, 88, 96, 38, 27, 55], ⟨279, true, (158201/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [65, 2, 3, 94, 95, 91, 50], ⟨579, true, (123487/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [67, 91, 35, 93, 58, 56, 116], ⟨37, true, (21341/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 92, 36, 94, 48, 101, 100], ⟨367, true, (51297/500000)⟩⟩, ⟨.polynomial 38, [55, 90], ⟨48, true, (257687/1000000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (257687/1000000)⟩, ⟨367, true, (51297/500000)⟩, ⟨37, true, (21341/62500)⟩, ⟨579, true, (123487/1000000)⟩, ⟨279, true, (158201/1000000)⟩, ⟨17, true, (76441/500000)⟩, ⟨167, true, (139451/1000000)⟩, ⟨467, true, (17487/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨48, true, (257687/1000000)⟩, ⟨367, true, (51297/500000)⟩, ⟨37, true, (21341/62500)⟩, ⟨579, true, (123487/1000000)⟩, ⟨279, true, (158201/1000000)⟩, ⟨17, true, (76441/500000)⟩, ⟨269, true, (80459/500000)⟩, ⟨679, true, (105327/1000000)⟩, ⟨468, true, (6533/40000)⟩, ⟨567, true, (26433/250000)⟩, ⟨16, true, (163443/1000000)⟩, ⟨56, true, (367499/1000000)⟩, ⟨457, true, (57589/500000)⟩, ⟨179, true, (57601/500000)⟩, ⟨267, true, (20119/200000)⟩, ⟨146, true, (374701/1000000)⟩, ⟨568, true, (200541/1000000)⟩, ⟨478, true, (30531/200000)⟩, ⟨589, true, (2188/15625)⟩, ⟨59, true, (17279/125000)⟩, ⟨389, true, (81913/250000)⟩, ⟨235, true, (199567/500000)⟩, ⟨34, true, (13091/31250)⟩, ⟨25, true, (338179/1000000)⟩, ⟨369, true, (127193/1000000)⟩, ⟨247, true, (83177/500000)⟩, ⟨256, true, (32133/250000)⟩, ⟨129, true, (58543/500000)⟩, ⟨189, true, (18811/62500)⟩, ⟨13, true, (347041/1000000)⟩, ⟨35, true, (71509/100000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 26, 28, 33, 35, 36, 39, 41, 42, 46, 53, 59, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [30, 49], ⟨58, true, (225767/500000)⟩⟩, ⟨.polynomial 40, [30, 50], ⟨18, true, (128899/500000)⟩⟩, ⟨.polynomial 41, [30, 35], ⟨139, true, (196471/1000000)⟩⟩, ⟨.polynomial 42, [4, 12], ⟨35, true, (89397/125000)⟩⟩, ⟨.polynomial 43, [18, 11], ⟨289, true, (178193/250000)⟩⟩, ⟨.polynomial 46, [87, 15, 70], ⟨13, true, (349443/1000000)⟩⟩, ⟨.polynomial 47, [86, 85, 18], ⟨45, true, (150589/500000)⟩⟩, ⟨.polynomial 48, [87, 12, 67], ⟨14, true, (169441/500000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (169441/500000)⟩, ⟨45, true, (150589/500000)⟩, ⟨13, true, (349443/1000000)⟩, ⟨289, true, (178193/250000)⟩, ⟨35, true, (89397/125000)⟩, ⟨139, true, (196471/1000000)⟩, ⟨18, true, (128899/500000)⟩, ⟨58, true, (225767/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [84, 22, 9], ⟨237, true, (296189/1000000)⟩⟩, ⟨.polynomial 67, [85, 15, 33], ⟨239, true, (381111/1000000)⟩⟩, ⟨.polynomial 50, [83, 80, 18], ⟨248, true, (13973/40000)⟩⟩, ⟨.polynomial 51, [36, 15, 70], ⟨249, true, (83511/200000)⟩⟩, ⟨.polynomial 52, [38, 82, 28], ⟨258, true, (422073/1000000)⟩⟩, ⟨.polynomial 55, [73, 30, 69], ⟨148, true, (67731/200000)⟩⟩, ⟨.polynomial 56, [23, 17, 21], ⟨569, true, (167273/500000)⟩⟩, ⟨.polynomial 57, [71, 28, 70], ⟨189, true, (150601/500000)⟩⟩]
def state29 : List Endpoint := [⟨189, true, (150601/500000)⟩, ⟨569, true, (167273/500000)⟩, ⟨148, true, (67731/200000)⟩, ⟨258, true, (422073/1000000)⟩, ⟨249, true, (83511/200000)⟩, ⟨248, true, (13973/40000)⟩, ⟨239, true, (381111/1000000)⟩, ⟨237, true, (296189/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [12, 94, 10, 35, 64], ⟨15, true, (5557/40000)⟩⟩, ⟨.polynomial 1, [102, 12, 100, 44, 54], ⟨29, true, (119747/1000000)⟩⟩, ⟨.polynomial 2, [91, 13, 6, 88, 60], ⟨269, true, (32207/200000)⟩⟩, ⟨.polynomial 3, [15, 86, 100, 88, 71], ⟨358, true, (61373/500000)⟩⟩, ⟨.polynomial 6, [16, 85, 102, 86, 70], ⟨356, true, (88807/500000)⟩⟩, ⟨.polynomial 60, [44, 90, 14, 42, 72], ⟨245, true, (46387/250000)⟩⟩, ⟨.polynomial 7, [18, 94, 101, 43, 76], ⟨357, true, (160821/1000000)⟩⟩, ⟨.polynomial 10, [25, 95, 102, 14, 57], ⟨27, true, (38183/250000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (38183/250000)⟩, ⟨357, true, (160821/1000000)⟩, ⟨245, true, (46387/250000)⟩, ⟨356, true, (88807/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨269, true, (32207/200000)⟩, ⟨29, true, (119747/1000000)⟩, ⟨15, true, (5557/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [13, 42, 19, 86, 63], ⟨489, true, (34999/250000)⟩⟩, ⟨.polynomial 11, [7, 9, 103, 20, 70], ⟨129, true, (117379/1000000)⟩⟩, ⟨.polynomial 12, [16, 81, 21, 89, 59], ⟨279, true, (79203/500000)⟩⟩, ⟨.polynomial 14, [101, 109, 42, 113, 100, 21, 79], ⟨126, true, (70719/500000)⟩⟩, ⟨.polynomial 62, [6, 105, 90, 112, 17, 39, 67], ⟨46, true, (93741/500000)⟩⟩, ⟨.polynomial 16, [84, 50, 49, 101, 92, 16, 67], ⟨378, true, (142271/1000000)⟩⟩, ⟨.polynomial 17, [99, 114, 23, 106, 26, 103, 82], ⟨256, true, (128567/1000000)⟩⟩, ⟨.polynomial 18, [53, 103, 100, 7, 24, 22, 82], ⟨247, true, (84101/500000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (84101/500000)⟩, ⟨256, true, (128567/1000000)⟩, ⟨378, true, (142271/1000000)⟩, ⟨46, true, (93741/500000)⟩, ⟨126, true, (70719/500000)⟩, ⟨279, true, (79203/500000)⟩, ⟨129, true, (117379/1000000)⟩, ⟨489, true, (34999/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [100, 102, 47, 107, 97, 21, 69], ⟨346, true, (28253/200000)⟩⟩, ⟨.polynomial 21, [17, 109, 28, 98, 7, 97, 70], ⟨369, true, (127323/1000000)⟩⟩, ⟨.polynomial 64, [23, 37, 9, 106, 29, 46, 75], ⟨578, true, (39467/250000)⟩⟩, ⟨.polynomial 23, [31, 48, 18, 98, 29, 38, 70], ⟨79, true, (158197/1000000)⟩⟩, ⟨.polynomial 24, [12, 115, 108], ⟨25, true, (84683/250000)⟩⟩, ⟨.polynomial 25, [119, 8, 4], ⟨34, true, (421747/1000000)⟩⟩, ⟨.polynomial 27, [114, 111, 5], ⟨234, true, (65453/200000)⟩⟩, ⟨.polynomial 28, [115, 8, 18], ⟨235, true, (399181/1000000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (399181/1000000)⟩, ⟨234, true, (65453/200000)⟩, ⟨34, true, (421747/1000000)⟩, ⟨25, true, (84683/250000)⟩, ⟨79, true, (158197/1000000)⟩, ⟨578, true, (39467/250000)⟩, ⟨369, true, (127323/1000000)⟩, ⟨346, true, (28253/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨235, true, (399181/1000000)⟩, ⟨234, true, (65453/200000)⟩, ⟨34, true, (421747/1000000)⟩, ⟨25, true, (84683/250000)⟩, ⟨79, true, (158197/1000000)⟩, ⟨578, true, (39467/250000)⟩, ⟨369, true, (127323/1000000)⟩, ⟨346, true, (28253/200000)⟩, ⟨247, true, (84101/500000)⟩, ⟨256, true, (128567/1000000)⟩, ⟨378, true, (142271/1000000)⟩, ⟨126, true, (70719/500000)⟩, ⟨279, true, (79203/500000)⟩, ⟨129, true, (117379/1000000)⟩, ⟨27, true, (38183/250000)⟩, ⟨357, true, (160821/1000000)⟩, ⟨245, true, (46387/250000)⟩, ⟨356, true, (88807/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨269, true, (32207/200000)⟩, ⟨189, true, (150601/500000)⟩, ⟨569, true, (167273/500000)⟩, ⟨148, true, (67731/200000)⟩, ⟨248, true, (13973/40000)⟩, ⟨14, true, (169441/500000)⟩, ⟨45, true, (150589/500000)⟩, ⟨13, true, (349443/1000000)⟩, ⟨289, true, (178193/250000)⟩, ⟨35, true, (89397/125000)⟩, ⟨139, true, (196471/1000000)⟩, ⟨18, true, (128899/500000)⟩, ⟨58, true, (225767/500000)⟩, ⟨48, true, (257687/1000000)⟩, ⟨37, true, (21341/62500)⟩, ⟨579, true, (123487/1000000)⟩, ⟨16, true, (163443/1000000)⟩, ⟨179, true, (57601/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 50, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [82, 19, 6], ⟨239, true, (190679/500000)⟩⟩, ⟨.polynomial 65, [9, 13, 66], ⟨249, true, (52451/125000)⟩⟩, ⟨.polynomial 32, [80, 14, 36], ⟨259, true, (374893/1000000)⟩⟩, ⟨.polynomial 33, [18, 72, 37], ⟨359, true, (94327/250000)⟩⟩, ⟨.polynomial 34, [14, 73, 65], ⟨389, true, (328271/1000000)⟩⟩, ⟨.polynomial 66, [69, 10, 67], ⟨158, true, (85967/250000)⟩⟩, ⟨.polynomial 35, [3, 66], ⟨59, true, (138749/1000000)⟩⟩, ⟨.polynomial 36, [40, 62], ⟨78, true, (1827/10000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (1827/10000)⟩, ⟨59, true, (138749/1000000)⟩, ⟨158, true, (85967/250000)⟩, ⟨389, true, (328271/1000000)⟩, ⟨359, true, (94327/250000)⟩, ⟨259, true, (374893/1000000)⟩, ⟨249, true, (52451/125000)⟩, ⟨239, true, (190679/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [4, 47], ⟨589, true, (70221/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [69, 87, 94, 23, 11, 10, 84], ⟨347, true, (39369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 88, 95, 24, 38, 10], ⟨357, true, (40207/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 89, 96, 25, 43, 34, 79], ⟨478, true, (76881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 88, 95, 102, 37, 28, 80], ⟨456, true, (15177/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 84, 48, 101, 44, 31, 7], ⟨568, true, (200817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 85, 49, 102, 18, 83, 50], ⟨679, true, (1647/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 85, 98, 103, 39, 89, 37], ⟨146, true, (94087/250000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (94087/250000)⟩, ⟨679, true, (1647/15625)⟩, ⟨568, true, (200817/1000000)⟩, ⟨456, true, (15177/100000)⟩, ⟨478, true, (76881/500000)⟩, ⟨357, true, (40207/250000)⟩, ⟨347, true, (39369/200000)⟩, ⟨589, true, (70221/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 86, 99, 104, 100, 45, 36], ⟨169, true, (153941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [70, 82, 21, 103, 107, 96, 36], ⟨267, true, (12587/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 23, 10, 103, 102, 81, 38], ⟨179, true, (57613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 80, 23, 11, 44, 87, 86], ⟨457, true, (57601/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 27, 99, 102, 23, 48, 45], ⟨56, true, (14713/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 28, 100, 103, 112, 47, 45], ⟨16, true, (164073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 29, 101, 104, 100, 11, 2], ⟨567, true, (52869/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [72, 94, 34, 105, 46, 96, 45], ⟨468, true, (163949/1000000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (163949/1000000)⟩, ⟨567, true, (52869/500000)⟩, ⟨16, true, (164073/1000000)⟩, ⟨56, true, (14713/40000)⟩, ⟨457, true, (57601/500000)⟩, ⟨179, true, (57613/500000)⟩, ⟨267, true, (12587/125000)⟩, ⟨169, true, (153941/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [72, 0, 100, 103, 22, 51], ⟨269, true, (10083/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [71, 89, 102, 103, 104, 12, 9], ⟨467, true, (3503/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 91, 95, 16, 97, 10, 9], ⟨167, true, (139753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [66, 88, 96, 37, 53, 57, 111], ⟨17, true, (77/500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [67, 89, 97, 38, 27, 55], ⟨279, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [66, 2, 3, 95, 96, 92, 50], ⟨579, true, (123661/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [68, 92, 35, 94, 58, 56, 117], ⟨37, true, (42753/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 93, 36, 95, 48, 102, 101], ⟨367, true, (20519/200000)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (20519/200000)⟩, ⟨37, true, (42753/125000)⟩, ⟨579, true, (123661/1000000)⟩, ⟨279, true, (79221/500000)⟩, ⟨17, true, (77/500)⟩, ⟨167, true, (139753/1000000)⟩, ⟨467, true, (3503/25000)⟩, ⟨269, true, (10083/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨367, true, (20519/200000)⟩, ⟨37, true, (42753/125000)⟩, ⟨579, true, (123661/1000000)⟩, ⟨279, true, (79221/500000)⟩, ⟨17, true, (77/500)⟩, ⟨269, true, (10083/62500)⟩, ⟨468, true, (163949/1000000)⟩, ⟨567, true, (52869/500000)⟩, ⟨16, true, (164073/1000000)⟩, ⟨56, true, (14713/40000)⟩, ⟨457, true, (57601/500000)⟩, ⟨179, true, (57613/500000)⟩, ⟨267, true, (12587/125000)⟩, ⟨146, true, (94087/250000)⟩, ⟨679, true, (1647/15625)⟩, ⟨568, true, (200817/1000000)⟩, ⟨478, true, (76881/500000)⟩, ⟨589, true, (70221/500000)⟩, ⟨59, true, (138749/1000000)⟩, ⟨389, true, (328271/1000000)⟩, ⟨235, true, (399181/1000000)⟩, ⟨34, true, (421747/1000000)⟩, ⟨25, true, (84683/250000)⟩, ⟨369, true, (127323/1000000)⟩, ⟨247, true, (84101/500000)⟩, ⟨256, true, (128567/1000000)⟩, ⟨129, true, (117379/1000000)⟩, ⟨358, true, (61373/500000)⟩, ⟨189, true, (150601/500000)⟩, ⟨248, true, (13973/40000)⟩, ⟨13, true, (349443/1000000)⟩, ⟨35, true, (89397/125000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 25, 27, 32, 34, 35, 38, 40, 41, 45, 50, 52, 55, 58, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 38, [29, 54], ⟨48, true, (259447/1000000)⟩⟩, ⟨.polynomial 39, [32, 51], ⟨58, true, (112897/250000)⟩⟩, ⟨.polynomial 40, [32, 52], ⟨18, true, (129791/500000)⟩⟩, ⟨.polynomial 41, [31, 37], ⟨139, true, (98309/500000)⟩⟩, ⟨.polynomial 42, [4, 11], ⟨35, true, (715183/1000000)⟩⟩, ⟨.polynomial 43, [17, 19], ⟨289, true, (356477/500000)⟩⟩, ⟨.polynomial 46, [89, 14, 72], ⟨13, true, (350073/1000000)⟩⟩, ⟨.polynomial 47, [88, 87, 17], ⟨45, true, (150601/500000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (150601/500000)⟩, ⟨13, true, (350073/1000000)⟩, ⟨289, true, (356477/500000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨139, true, (98309/500000)⟩, ⟨18, true, (129791/500000)⟩, ⟨58, true, (112897/250000)⟩, ⟨48, true, (259447/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [89, 12, 69], ⟨14, true, (17/50)⟩⟩, ⟨.polynomial 49, [86, 21, 9], ⟨237, true, (296291/1000000)⟩⟩, ⟨.polynomial 67, [87, 15, 33], ⟨239, true, (381651/1000000)⟩⟩, ⟨.polynomial 50, [85, 82, 17], ⟨248, true, (349949/1000000)⟩⟩, ⟨.polynomial 51, [36, 15, 72], ⟨249, true, (104911/250000)⟩⟩, ⟨.polynomial 52, [38, 84, 28], ⟨258, true, (26399/62500)⟩⟩, ⟨.polynomial 55, [75, 30, 71], ⟨148, true, (169881/500000)⟩⟩, ⟨.polynomial 56, [22, 17, 29], ⟨569, true, (334807/1000000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (334807/1000000)⟩, ⟨148, true, (169881/500000)⟩, ⟨258, true, (26399/62500)⟩, ⟨249, true, (104911/250000)⟩, ⟨248, true, (349949/1000000)⟩, ⟨239, true, (381651/1000000)⟩, ⟨237, true, (296291/1000000)⟩, ⟨14, true, (17/50)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [73, 27, 72], ⟨189, true, (150613/500000)⟩⟩, ⟨.polynomial 58, [12, 96, 10, 35, 66], ⟨15, true, (557/4000)⟩⟩, ⟨.polynomial 1, [104, 12, 102, 44, 56], ⟨29, true, (59933/500000)⟩⟩, ⟨.polynomial 2, [93, 13, 6, 90, 62], ⟨269, true, (161359/1000000)⟩⟩, ⟨.polynomial 6, [15, 86, 103, 87, 71], ⟨356, true, (35523/200000)⟩⟩, ⟨.polynomial 60, [43, 91, 13, 41, 73], ⟨245, true, (92827/500000)⟩⟩, ⟨.polynomial 7, [17, 95, 102, 42, 77], ⟨357, true, (160829/1000000)⟩⟩, ⟨.polynomial 10, [24, 96, 103, 13, 58], ⟨27, true, (152893/1000000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (152893/1000000)⟩, ⟨357, true, (160829/1000000)⟩, ⟨245, true, (92827/500000)⟩, ⟨356, true, (35523/200000)⟩, ⟨269, true, (161359/1000000)⟩, ⟨29, true, (59933/500000)⟩, ⟨15, true, (557/4000)⟩, ⟨189, true, (150613/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [12, 41, 18, 87, 64], ⟨489, true, (140297/1000000)⟩⟩, ⟨.polynomial 11, [6, 8, 104, 19, 71], ⟨129, true, (117443/1000000)⟩⟩, ⟨.polynomial 12, [15, 82, 20, 90, 60], ⟨279, true, (15851/100000)⟩⟩, ⟨.polynomial 14, [102, 110, 40, 114, 101, 20, 80], ⟨126, true, (70847/500000)⟩⟩, ⟨.polynomial 62, [6, 106, 91, 113, 16, 37, 68], ⟨46, true, (23489/125000)⟩⟩, ⟨.polynomial 16, [85, 49, 48, 102, 93, 15, 68], ⟨378, true, (17799/125000)⟩⟩, ⟨.polynomial 17, [100, 115, 22, 107, 25, 104, 83], ⟨256, true, (12857/100000)⟩⟩, ⟨.polynomial 18, [52, 104, 101, 7, 23, 21, 83], ⟨247, true, (16857/100000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (16857/100000)⟩, ⟨256, true, (12857/100000)⟩, ⟨378, true, (17799/125000)⟩, ⟨46, true, (23489/125000)⟩, ⟨126, true, (70847/500000)⟩, ⟨279, true, (15851/100000)⟩, ⟨129, true, (117443/1000000)⟩, ⟨489, true, (140297/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [101, 103, 45, 108, 98, 20, 70], ⟨346, true, (1769/12500)⟩⟩, ⟨.polynomial 21, [16, 110, 27, 99, 7, 98, 71], ⟨369, true, (63677/500000)⟩⟩, ⟨.polynomial 64, [22, 36, 9, 107, 28, 44, 76], ⟨578, true, (158101/1000000)⟩⟩, ⟨.polynomial 23, [30, 46, 17, 99, 28, 37, 71], ⟨79, true, (158411/1000000)⟩⟩, ⟨.polynomial 24, [12, 116, 109], ⟨25, true, (338893/1000000)⟩⟩, ⟨.polynomial 25, [120, 8, 4], ⟨34, true, (13201/31250)⟩⟩, ⟨.polynomial 27, [115, 112, 5], ⟨234, true, (2047/6250)⟩⟩, ⟨.polynomial 28, [116, 8, 18], ⟨235, true, (79837/200000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (79837/200000)⟩, ⟨234, true, (2047/6250)⟩, ⟨34, true, (13201/31250)⟩, ⟨25, true, (338893/1000000)⟩, ⟨79, true, (158411/1000000)⟩, ⟨578, true, (158101/1000000)⟩, ⟨369, true, (63677/500000)⟩, ⟨346, true, (1769/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨235, true, (79837/200000)⟩, ⟨234, true, (2047/6250)⟩, ⟨34, true, (13201/31250)⟩, ⟨25, true, (338893/1000000)⟩, ⟨79, true, (158411/1000000)⟩, ⟨578, true, (158101/1000000)⟩, ⟨369, true, (63677/500000)⟩, ⟨346, true, (1769/12500)⟩, ⟨247, true, (16857/100000)⟩, ⟨256, true, (12857/100000)⟩, ⟨378, true, (17799/125000)⟩, ⟨126, true, (70847/500000)⟩, ⟨279, true, (15851/100000)⟩, ⟨129, true, (117443/1000000)⟩, ⟨27, true, (152893/1000000)⟩, ⟨357, true, (160829/1000000)⟩, ⟨245, true, (92827/500000)⟩, ⟨356, true, (35523/200000)⟩, ⟨269, true, (161359/1000000)⟩, ⟨189, true, (150613/500000)⟩, ⟨569, true, (334807/1000000)⟩, ⟨148, true, (169881/500000)⟩, ⟨248, true, (349949/1000000)⟩, ⟨14, true, (17/50)⟩, ⟨45, true, (150601/500000)⟩, ⟨13, true, (350073/1000000)⟩, ⟨289, true, (356477/500000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨139, true, (98309/500000)⟩, ⟨18, true, (129791/500000)⟩, ⟨58, true, (112897/250000)⟩, ⟨48, true, (259447/1000000)⟩, ⟨367, true, (20519/200000)⟩, ⟨37, true, (42753/125000)⟩, ⟨579, true, (123661/1000000)⟩, ⟨567, true, (52869/500000)⟩, ⟨16, true, (164073/1000000)⟩, ⟨179, true, (57613/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 47, 48, 51, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [83, 18, 6], ⟨239, true, (381713/1000000)⟩⟩, ⟨.polynomial 65, [9, 13, 68], ⟨249, true, (5251/12500)⟩⟩, ⟨.polynomial 32, [81, 14, 36], ⟨259, true, (375171/1000000)⟩⟩, ⟨.polynomial 33, [18, 74, 37], ⟨359, true, (37749/100000)⟩⟩, ⟨.polynomial 34, [14, 75, 67], ⟨389, true, (41049/125000)⟩⟩, ⟨.polynomial 66, [71, 10, 69], ⟨158, true, (344101/1000000)⟩⟩, ⟨.polynomial 35, [3, 68], ⟨59, true, (34713/250000)⟩⟩, ⟨.polynomial 36, [40, 64], ⟨78, true, (45751/250000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (45751/250000)⟩, ⟨59, true, (34713/250000)⟩, ⟨158, true, (344101/1000000)⟩, ⟨389, true, (41049/125000)⟩, ⟨359, true, (37749/100000)⟩, ⟨259, true, (375171/1000000)⟩, ⟨249, true, (5251/12500)⟩, ⟨239, true, (381713/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [4, 49], ⟨589, true, (14051/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [71, 88, 95, 23, 11, 10, 85], ⟨347, true, (196981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 89, 96, 24, 37, 10], ⟨357, true, (16083/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 90, 97, 25, 42, 33, 81], ⟨478, true, (77053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 89, 96, 103, 36, 28, 82], ⟨456, true, (30359/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 86, 49, 102, 43, 51, 7], ⟨568, true, (100429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [72, 87, 50, 103, 18, 85, 51], ⟨679, true, (105441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 87, 99, 104, 38, 90, 36], ⟨146, true, (377241/1000000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (377241/1000000)⟩, ⟨679, true, (105441/1000000)⟩, ⟨568, true, (100429/500000)⟩, ⟨456, true, (30359/200000)⟩, ⟨478, true, (77053/500000)⟩, ⟨357, true, (16083/100000)⟩, ⟨347, true, (196981/1000000)⟩, ⟨589, true, (14051/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [73, 88, 100, 105, 101, 44, 35], ⟨169, true, (76987/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [72, 84, 21, 104, 108, 97, 35], ⟨267, true, (25183/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 23, 10, 104, 103, 83, 37], ⟨179, true, (115229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 82, 23, 11, 43, 89, 88], ⟨457, true, (28801/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 27, 100, 103, 23, 47, 44], ⟨56, true, (36789/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [73, 28, 101, 104, 113, 46, 44], ⟨16, true, (1027/6250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [73, 95, 33, 105, 44, 96, 43], ⟨468, true, (82097/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [73, 0, 100, 103, 21, 49], ⟨269, true, (161421/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (161421/1000000)⟩, ⟨468, true, (82097/500000)⟩, ⟨16, true, (1027/6250)⟩, ⟨56, true, (36789/100000)⟩, ⟨457, true, (28801/250000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨267, true, (25183/250000)⟩, ⟨169, true, (76987/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [72, 90, 102, 103, 104, 11, 8], ⟨467, true, (35057/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 92, 96, 15, 98, 9, 8], ⟨167, true, (4371/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [67, 89, 97, 36, 51, 55, 111], ⟨17, true, (154349/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [68, 90, 98, 37, 26, 53], ⟨279, true, (158519/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [67, 2, 3, 96, 97, 93, 48], ⟨579, true, (61847/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [69, 93, 34, 95, 56, 54, 117], ⟨37, true, (171083/500000)⟩⟩, ⟨.polynomial 38, [52, 91], ⟨48, true, (259911/1000000)⟩⟩, ⟨.polynomial 39, [58, 88], ⟨58, true, (56449/125000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (56449/125000)⟩, ⟨48, true, (259911/1000000)⟩, ⟨37, true, (171083/500000)⟩, ⟨579, true, (61847/500000)⟩, ⟨279, true, (158519/1000000)⟩, ⟨17, true, (154349/1000000)⟩, ⟨167, true, (4371/31250)⟩, ⟨467, true, (35057/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨58, true, (56449/125000)⟩, ⟨48, true, (259911/1000000)⟩, ⟨37, true, (171083/500000)⟩, ⟨579, true, (61847/500000)⟩, ⟨279, true, (158519/1000000)⟩, ⟨17, true, (154349/1000000)⟩, ⟨269, true, (161421/1000000)⟩, ⟨468, true, (82097/500000)⟩, ⟨16, true, (1027/6250)⟩, ⟨56, true, (36789/100000)⟩, ⟨457, true, (28801/250000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨267, true, (25183/250000)⟩, ⟨146, true, (377241/1000000)⟩, ⟨679, true, (105441/1000000)⟩, ⟨568, true, (100429/500000)⟩, ⟨478, true, (77053/500000)⟩, ⟨357, true, (16083/100000)⟩, ⟨589, true, (14051/100000)⟩, ⟨59, true, (34713/250000)⟩, ⟨389, true, (41049/125000)⟩, ⟨235, true, (79837/200000)⟩, ⟨34, true, (13201/31250)⟩, ⟨25, true, (338893/1000000)⟩, ⟨369, true, (63677/500000)⟩, ⟨247, true, (16857/100000)⟩, ⟨256, true, (12857/100000)⟩, ⟨129, true, (117443/1000000)⟩, ⟨356, true, (35523/200000)⟩, ⟨189, true, (150613/500000)⟩, ⟨13, true, (350073/1000000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨367, true, (20519/200000)⟩, ⟨567, true, (52869/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25, 27, 32, 34, 35, 38, 40, 41, 45, 49, 51, 57, 59, 64, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [30, 52], ⟨18, true, (5201/20000)⟩⟩, ⟨.polynomial 41, [30, 38], ⟨139, true, (98317/500000)⟩⟩, ⟨.polynomial 43, [14, 16], ⟨289, true, (713023/1000000)⟩⟩, ⟨.polynomial 46, [87, 11, 71], ⟨13, true, (4379/12500)⟩⟩, ⟨.polynomial 47, [86, 85, 14], ⟨45, true, (75301/250000)⟩⟩, ⟨.polynomial 48, [87, 10, 68], ⟨14, true, (340349/1000000)⟩⟩, ⟨.polynomial 49, [84, 18, 38], ⟨237, true, (296327/1000000)⟩⟩, ⟨.polynomial 67, [85, 13, 31], ⟨239, true, (15271/40000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (15271/40000)⟩, ⟨237, true, (296327/1000000)⟩, ⟨14, true, (340349/1000000)⟩, ⟨45, true, (75301/250000)⟩, ⟨13, true, (4379/12500)⟩, ⟨289, true, (713023/1000000)⟩, ⟨139, true, (98317/500000)⟩, ⟨18, true, (5201/20000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [83, 80, 15], ⟨248, true, (175097/500000)⟩⟩, ⟨.polynomial 51, [34, 13, 71], ⟨249, true, (420089/1000000)⟩⟩, ⟨.polynomial 52, [36, 82, 25], ⟨258, true, (105607/250000)⟩⟩, ⟨.polynomial 68, [28, 77, 14], ⟨359, true, (94381/250000)⟩⟩, ⟨.polynomial 55, [75, 28, 71], ⟨148, true, (170053/500000)⟩⟩, ⟨.polynomial 56, [46, 16, 27], ⟨569, true, (334873/1000000)⟩⟩, ⟨.polynomial 57, [73, 25, 72], ⟨189, true, (301229/1000000)⟩⟩, ⟨.polynomial 58, [46, 95, 11, 34, 66], ⟨15, true, (27867/200000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (27867/200000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨569, true, (334873/1000000)⟩, ⟨148, true, (170053/500000)⟩, ⟨359, true, (94381/250000)⟩, ⟨258, true, (105607/250000)⟩, ⟨249, true, (420089/1000000)⟩, ⟨248, true, (175097/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 1, [103, 13, 101, 43, 57], ⟨29, true, (14987/125000)⟩⟩, ⟨.polynomial 2, [92, 14, 7, 89, 63], ⟨269, true, (20179/125000)⟩⟩, ⟨.polynomial 60, [41, 89, 13, 39, 72], ⟨245, true, (185679/1000000)⟩⟩, ⟨.polynomial 10, [21, 93, 100, 12, 57], ⟨27, true, (19117/125000)⟩⟩, ⟨.polynomial 61, [11, 38, 17, 85, 63], ⟨489, true, (17547/125000)⟩⟩, ⟨.polynomial 11, [4, 6, 101, 18, 70], ⟨129, true, (117461/1000000)⟩⟩, ⟨.polynomial 12, [14, 80, 19, 88, 59], ⟨279, true, (79269/500000)⟩⟩, ⟨.polynomial 14, [99, 107, 36, 111, 98, 19, 78], ⟨126, true, (141823/1000000)⟩⟩]
def state48 : List Endpoint := [⟨126, true, (141823/1000000)⟩, ⟨279, true, (79269/500000)⟩, ⟨129, true, (117461/1000000)⟩, ⟨489, true, (17547/125000)⟩, ⟨27, true, (19117/125000)⟩, ⟨245, true, (185679/1000000)⟩, ⟨269, true, (20179/125000)⟩, ⟨29, true, (14987/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [5, 103, 89, 110, 15, 33, 67], ⟨46, true, (47013/250000)⟩⟩, ⟨.polynomial 16, [83, 46, 45, 99, 91, 14, 67], ⟨378, true, (142413/1000000)⟩⟩, ⟨.polynomial 18, [48, 100, 97, 6, 21, 19, 80], ⟨247, true, (84331/500000)⟩⟩, ⟨.polynomial 63, [97, 99, 40, 104, 95, 18, 68], ⟨346, true, (8853/62500)⟩⟩, ⟨.polynomial 21, [13, 106, 25, 96, 6, 95, 69], ⟨369, true, (31841/250000)⟩⟩, ⟨.polynomial 64, [20, 32, 8, 103, 26, 39, 74], ⟨578, true, (19771/125000)⟩⟩, ⟨.polynomial 23, [61, 41, 14, 96, 26, 33, 69], ⟨79, true, (15847/100000)⟩⟩, ⟨.polynomial 24, [11, 112, 105], ⟨25, true, (42367/125000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (42367/125000)⟩, ⟨79, true, (15847/100000)⟩, ⟨578, true, (19771/125000)⟩, ⟨369, true, (31841/250000)⟩, ⟨346, true, (8853/62500)⟩, ⟨247, true, (84331/500000)⟩, ⟨378, true, (142413/1000000)⟩, ⟨46, true, (47013/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 25, [116, 7, 4], ⟨34, true, (4227/10000)⟩⟩, ⟨.polynomial 27, [111, 108, 5], ⟨234, true, (10239/31250)⟩⟩, ⟨.polynomial 29, [112, 16, 5], ⟨239, true, (95449/250000)⟩⟩, ⟨.polynomial 65, [8, 12, 97], ⟨249, true, (2101/5000)⟩⟩, ⟨.polynomial 32, [110, 13, 39], ⟨259, true, (5863/15625)⟩⟩, ⟨.polynomial 34, [11, 103, 95], ⟨389, true, (328413/1000000)⟩⟩, ⟨.polynomial 66, [99, 8, 97], ⟨158, true, (43021/125000)⟩⟩, ⟨.polynomial 35, [2, 96], ⟨59, true, (1111/8000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (1111/8000)⟩, ⟨158, true, (43021/125000)⟩, ⟨389, true, (328413/1000000)⟩, ⟨259, true, (5863/15625)⟩, ⟨249, true, (2101/5000)⟩, ⟨239, true, (95449/250000)⟩, ⟨234, true, (10239/31250)⟩, ⟨34, true, (4227/10000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨59, true, (1111/8000)⟩, ⟨158, true, (43021/125000)⟩, ⟨389, true, (328413/1000000)⟩, ⟨249, true, (2101/5000)⟩, ⟨239, true, (95449/250000)⟩, ⟨234, true, (10239/31250)⟩, ⟨34, true, (4227/10000)⟩, ⟨25, true, (42367/125000)⟩, ⟨79, true, (15847/100000)⟩, ⟨578, true, (19771/125000)⟩, ⟨369, true, (31841/250000)⟩, ⟨346, true, (8853/62500)⟩, ⟨247, true, (84331/500000)⟩, ⟨378, true, (142413/1000000)⟩, ⟨126, true, (141823/1000000)⟩, ⟨129, true, (117461/1000000)⟩, ⟨27, true, (19117/125000)⟩, ⟨245, true, (185679/1000000)⟩, ⟨269, true, (20179/125000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨569, true, (334873/1000000)⟩, ⟨148, true, (170053/500000)⟩, ⟨359, true, (94381/250000)⟩, ⟨248, true, (175097/500000)⟩, ⟨14, true, (340349/1000000)⟩, ⟨45, true, (75301/250000)⟩, ⟨13, true, (4379/12500)⟩, ⟨289, true, (713023/1000000)⟩, ⟨139, true, (98317/500000)⟩, ⟨18, true, (5201/20000)⟩, ⟨58, true, (56449/125000)⟩, ⟨48, true, (259911/1000000)⟩, ⟨37, true, (171083/500000)⟩, ⟨16, true, (1027/6250)⟩, ⟨179, true, (115229/1000000)⟩, ⟨357, true, (16083/100000)⟩, ⟨235, true, (79837/200000)⟩, ⟨256, true, (12857/100000)⟩, ⟨356, true, (35523/200000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨367, true, (20519/200000)⟩, ⟨567, true, (52869/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 25, 26, 27, 28, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 48, 51, 57, 61, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [32, 60], ⟨78, true, (4577/25000)⟩⟩, ⟨.polynomial 37, [23, 46], ⟨589, true, (70261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [67, 84, 91, 18, 8, 7, 81], ⟨347, true, (98519/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 85, 92, 19, 34, 26, 76], ⟨478, true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 84, 91, 98, 29, 21, 77], ⟨456, true, (759/5000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 81, 38, 97, 35, 47, 6], ⟨568, true, (50217/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 82, 39, 98, 14, 80, 40], ⟨679, true, (2109/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 82, 94, 99, 31, 85, 28], ⟨146, true, (377519/1000000)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (377519/1000000)⟩, ⟨679, true, (2109/20000)⟩, ⟨568, true, (50217/250000)⟩, ⟨456, true, (759/5000)⟩, ⟨478, true, (4819/31250)⟩, ⟨347, true, (98519/500000)⟩, ⟨589, true, (70261/500000)⟩, ⟨78, true, (4577/25000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [68, 83, 95, 100, 96, 36, 27], ⟨169, true, (76989/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [67, 79, 17, 99, 103, 92, 27], ⟨267, true, (100741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 76, 18, 9, 35, 83, 82], ⟨457, true, (23041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 22, 94, 97, 18, 50, 36], ⟨56, true, (91977/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 23, 95, 98, 107, 38, 36], ⟨16, true, (41101/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [68, 89, 27, 99, 36, 90, 34], ⟨468, true, (164277/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [68, 0, 94, 97, 17, 41], ⟨269, true, (20181/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [67, 84, 96, 97, 98, 10, 7], ⟨467, true, (7013/50000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (7013/50000)⟩, ⟨269, true, (20181/125000)⟩, ⟨468, true, (164277/1000000)⟩, ⟨16, true, (41101/250000)⟩, ⟨56, true, (91977/250000)⟩, ⟨457, true, (23041/200000)⟩, ⟨267, true, (100741/1000000)⟩, ⟨169, true, (76989/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 86, 90, 13, 92, 8, 7], ⟨167, true, (139909/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [62, 83, 91, 30, 43, 46, 105], ⟨17, true, (154453/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 84, 92, 31, 22, 45], ⟨279, true, (158541/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [62, 2, 3, 90, 91, 87, 39], ⟨579, true, (61851/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 87, 29, 89, 59, 46, 111], ⟨37, true, (17111/50000)⟩⟩, ⟨.polynomial 38, [44, 85], ⟨48, true, (260093/1000000)⟩⟩, ⟨.polynomial 40, [48, 82], ⟨18, true, (130117/500000)⟩⟩, ⟨.polynomial 41, [42, 68], ⟨139, true, (49159/250000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (49159/250000)⟩, ⟨18, true, (130117/500000)⟩, ⟨48, true, (260093/1000000)⟩, ⟨37, true, (17111/50000)⟩, ⟨579, true, (61851/500000)⟩, ⟨279, true, (158541/1000000)⟩, ⟨17, true, (154453/1000000)⟩, ⟨167, true, (139909/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [14, 17], ⟨289, true, (713041/1000000)⟩⟩, ⟨.polynomial 46, [117, 12, 101], ⟨13, true, (87601/250000)⟩⟩, ⟨.polynomial 47, [116, 115, 15], ⟨45, true, (60241/200000)⟩⟩, ⟨.polynomial 48, [117, 9, 98], ⟨14, true, (340453/1000000)⟩⟩, ⟨.polynomial 49, [114, 18, 68], ⟨237, true, (18521/62500)⟩⟩, ⟨.polynomial 67, [115, 14, 39], ⟨239, true, (95453/250000)⟩⟩, ⟨.polynomial 50, [113, 110, 16], ⟨248, true, (350277/1000000)⟩⟩, ⟨.polynomial 51, [43, 12, 101], ⟨249, true, (420203/1000000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (420203/1000000)⟩, ⟨248, true, (350277/1000000)⟩, ⟨239, true, (95453/250000)⟩, ⟨237, true, (18521/62500)⟩, ⟨14, true, (340453/1000000)⟩, ⟨45, true, (60241/200000)⟩, ⟨13, true, (87601/250000)⟩, ⟨289, true, (713041/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨249, true, (420203/1000000)⟩, ⟨248, true, (350277/1000000)⟩, ⟨239, true, (95453/250000)⟩, ⟨237, true, (18521/62500)⟩, ⟨14, true, (340453/1000000)⟩, ⟨45, true, (60241/200000)⟩, ⟨13, true, (87601/250000)⟩, ⟨289, true, (713041/1000000)⟩, ⟨139, true, (49159/250000)⟩, ⟨18, true, (130117/500000)⟩, ⟨48, true, (260093/1000000)⟩, ⟨37, true, (17111/50000)⟩, ⟨579, true, (61851/500000)⟩, ⟨16, true, (41101/250000)⟩, ⟨56, true, (91977/250000)⟩, ⟨457, true, (23041/200000)⟩, ⟨146, true, (377519/1000000)⟩, ⟨679, true, (2109/20000)⟩, ⟨568, true, (50217/250000)⟩, ⟨478, true, (4819/31250)⟩, ⟨589, true, (70261/500000)⟩, ⟨59, true, (1111/8000)⟩, ⟨389, true, (328413/1000000)⟩, ⟨34, true, (4227/10000)⟩, ⟨25, true, (42367/125000)⟩, ⟨129, true, (117461/1000000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨58, true, (56449/125000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨357, true, (16083/100000)⟩, ⟨235, true, (79837/200000)⟩, ⟨256, true, (12857/100000)⟩, ⟨356, true, (35523/200000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨367, true, (20519/200000)⟩, ⟨567, true, (52869/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 24, 25, 26, 28, 30, 32, 34, 38, 39, 47, 51, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [31, 74, 18], ⟨258, true, (211219/500000)⟩⟩, ⟨.polynomial 55, [66, 20, 62], ⟨148, true, (21263/62500)⟩⟩, ⟨.polynomial 56, [37, 14, 19], ⟨569, true, (33489/100000)⟩⟩, ⟨.polynomial 58, [36, 85, 9, 24, 56], ⟨15, true, (139359/1000000)⟩⟩, ⟨.polynomial 1, [93, 11, 91, 29, 47], ⟨29, true, (3747/31250)⟩⟩, ⟨.polynomial 2, [82, 12, 5, 79, 53], ⟨269, true, (161451/1000000)⟩⟩, ⟨.polynomial 60, [30, 79, 11, 36, 62], ⟨245, true, (92843/500000)⟩⟩, ⟨.polynomial 10, [18, 83, 90, 10, 47], ⟨27, true, (152951/1000000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (152951/1000000)⟩, ⟨245, true, (92843/500000)⟩, ⟨269, true, (161451/1000000)⟩, ⟨29, true, (3747/31250)⟩, ⟨15, true, (139359/1000000)⟩, ⟨569, true, (33489/100000)⟩, ⟨148, true, (21263/62500)⟩, ⟨258, true, (211219/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 61, [9, 28, 15, 75, 53], ⟨489, true, (140397/1000000)⟩⟩, ⟨.polynomial 11, [4, 35, 91, 16, 60], ⟨129, true, (58733/500000)⟩⟩, ⟨.polynomial 12, [12, 70, 17, 78, 49], ⟨279, true, (79273/500000)⟩⟩, ⟨.polynomial 14, [89, 97, 27, 101, 88, 17, 68], ⟨126, true, (17733/125000)⟩⟩, ⟨.polynomial 62, [5, 93, 79, 100, 13, 26, 57], ⟨46, true, (188097/1000000)⟩⟩, ⟨.polynomial 16, [73, 43, 35, 89, 81, 12, 57], ⟨378, true, (142417/1000000)⟩⟩, ⟨.polynomial 17, [87, 102, 19, 94, 47, 91, 71], ⟨256, true, (128571/1000000)⟩⟩, ⟨.polynomial 18, [38, 91, 88, 7, 20, 18, 71], ⟨247, true, (21087/125000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (21087/125000)⟩, ⟨256, true, (128571/1000000)⟩, ⟨378, true, (142417/1000000)⟩, ⟨46, true, (188097/1000000)⟩, ⟨126, true, (17733/125000)⟩, ⟨279, true, (79273/500000)⟩, ⟨129, true, (58733/500000)⟩, ⟨489, true, (140397/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [88, 90, 32, 95, 86, 17, 59], ⟨346, true, (141689/1000000)⟩⟩, ⟨.polynomial 21, [43, 97, 24, 87, 7, 86, 60], ⟨369, true, (63683/500000)⟩⟩, ⟨.polynomial 64, [19, 30, 9, 94, 25, 33, 65], ⟨578, true, (39547/250000)⟩⟩, ⟨.polynomial 23, [52, 47, 15, 87, 25, 31, 60], ⟨79, true, (19811/125000)⟩⟩, ⟨.polynomial 24, [12, 103, 96], ⟨25, true, (338951/1000000)⟩⟩, ⟨.polynomial 25, [107, 8, 4], ⟨34, true, (211393/500000)⟩⟩, ⟨.polynomial 27, [102, 99, 5], ⟨234, true, (327689/1000000)⟩⟩, ⟨.polynomial 28, [103, 8, 55], ⟨235, true, (199593/500000)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (199593/500000)⟩, ⟨234, true, (327689/1000000)⟩, ⟨34, true, (211393/500000)⟩, ⟨25, true, (338951/1000000)⟩, ⟨79, true, (19811/125000)⟩, ⟨578, true, (39547/250000)⟩, ⟨369, true, (63683/500000)⟩, ⟨346, true, (141689/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [8, 13, 88], ⟨249, true, (210121/500000)⟩⟩, ⟨.polynomial 32, [101, 14, 37], ⟨259, true, (23453/62500)⟩⟩, ⟨.polynomial 34, [12, 94, 86], ⟨389, true, (328417/1000000)⟩⟩, ⟨.polynomial 66, [90, 8, 88], ⟨158, true, (86047/250000)⟩⟩, ⟨.polynomial 35, [2, 87], ⟨59, true, (138881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [88, 105, 112, 21, 7, 6, 102], ⟨347, true, (197057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [89, 106, 113, 22, 40, 31, 97], ⟨478, true, (77123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [89, 105, 112, 119, 36, 24, 98], ⟨456, true, (75901/500000)⟩⟩]
def state58 : List Endpoint := [⟨456, true, (75901/500000)⟩, ⟨478, true, (77123/500000)⟩, ⟨347, true, (197057/1000000)⟩, ⟨59, true, (138881/1000000)⟩, ⟨158, true, (86047/250000)⟩, ⟨389, true, (328417/1000000)⟩, ⟨259, true, (23453/62500)⟩, ⟨249, true, (210121/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨456, true, (75901/500000)⟩, ⟨478, true, (77123/500000)⟩, ⟨347, true, (197057/1000000)⟩, ⟨59, true, (138881/1000000)⟩, ⟨158, true, (86047/250000)⟩, ⟨389, true, (328417/1000000)⟩, ⟨249, true, (210121/500000)⟩, ⟨235, true, (199593/500000)⟩, ⟨34, true, (211393/500000)⟩, ⟨25, true, (338951/1000000)⟩, ⟨79, true, (19811/125000)⟩, ⟨578, true, (39547/250000)⟩, ⟨369, true, (63683/500000)⟩, ⟨346, true, (141689/1000000)⟩, ⟨256, true, (128571/1000000)⟩, ⟨378, true, (142417/1000000)⟩, ⟨126, true, (17733/125000)⟩, ⟨269, true, (161451/1000000)⟩, ⟨569, true, (33489/100000)⟩, ⟨148, true, (21263/62500)⟩, ⟨248, true, (350277/1000000)⟩, ⟨14, true, (340453/1000000)⟩, ⟨45, true, (60241/200000)⟩, ⟨13, true, (87601/250000)⟩, ⟨289, true, (713041/1000000)⟩, ⟨139, true, (49159/250000)⟩, ⟨18, true, (130117/500000)⟩, ⟨16, true, (41101/250000)⟩, ⟨457, true, (23041/200000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨58, true, (56449/125000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨357, true, (16083/100000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨367, true, (20519/200000)⟩, ⟨567, true, (52869/500000)⟩, ⟨358, true, (61373/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 26, 29, 30, 33, 36, 37, 38, 39, 40, 41, 45, 47, 58, 59, 60, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [54, 69, 27, 85, 30, 36, 4], ⟨568, true, (200871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 70, 28, 86, 11, 68, 32], ⟨679, true, (105453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 70, 82, 87, 23, 73, 21], ⟨146, true, (377601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [56, 71, 83, 88, 84, 28, 32], ⟨169, true, (153979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [55, 67, 14, 87, 91, 80, 21], ⟨267, true, (100743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 18, 81, 84, 14, 38, 27], ⟨56, true, (183957/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 19, 82, 85, 94, 29, 27], ⟨16, true, (164431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [56, 76, 23, 86, 27, 77, 26], ⟨468, true, (164303/1000000)⟩⟩]
def state59 : List Endpoint := [⟨468, true, (164303/1000000)⟩, ⟨16, true, (164431/1000000)⟩, ⟨56, true, (183957/500000)⟩, ⟨267, true, (100743/1000000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨146, true, (377601/1000000)⟩, ⟨679, true, (105453/1000000)⟩, ⟨568, true, (200871/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [56, 0, 81, 84, 14, 32], ⟨269, true, (161457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [55, 71, 83, 84, 85, 9, 6], ⟨467, true, (14027/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 73, 77, 12, 79, 7, 6], ⟨167, true, (1749/12500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [50, 70, 78, 26, 34, 37, 92], ⟨17, true, (38623/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [49, 1, 2, 76, 77, 73, 30], ⟨579, true, (15463/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 73, 24, 75, 46, 36, 97], ⟨37, true, (342237/1000000)⟩⟩, ⟨.polynomial 38, [34, 71], ⟨48, true, (130077/500000)⟩⟩, ⟨.polynomial 40, [38, 68], ⟨18, true, (32537/125000)⟩⟩]
def state60 : List Endpoint := [⟨18, true, (32537/125000)⟩, ⟨48, true, (130077/500000)⟩, ⟨37, true, (342237/1000000)⟩, ⟨579, true, (15463/125000)⟩, ⟨17, true, (38623/250000)⟩, ⟨167, true, (1749/12500)⟩, ⟨467, true, (14027/100000)⟩, ⟨269, true, (161457/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 43, [11, 14], ⟨289, true, (356523/500000)⟩⟩, ⟨.polynomial 46, [102, 10, 86], ⟨13, true, (350431/1000000)⟩⟩, ⟨.polynomial 48, [101, 6, 82], ⟨14, true, (85123/250000)⟩⟩, ⟨.polynomial 49, [98, 14, 53], ⟨237, true, (148169/500000)⟩⟩, ⟨.polynomial 67, [99, 11, 32], ⟨239, true, (381823/1000000)⟩⟩, ⟨.polynomial 50, [97, 94, 13], ⟨248, true, (350303/1000000)⟩⟩, ⟨.polynomial 52, [36, 95, 21], ⟨258, true, (211221/500000)⟩⟩, ⟨.polynomial 55, [87, 24, 83], ⟨148, true, (170123/500000)⟩⟩]
def state61 : List Endpoint := [⟨148, true, (170123/500000)⟩, ⟨258, true, (211221/500000)⟩, ⟨248, true, (350303/1000000)⟩, ⟨239, true, (381823/1000000)⟩, ⟨237, true, (148169/500000)⟩, ⟨14, true, (85123/250000)⟩, ⟨13, true, (350431/1000000)⟩, ⟨289, true, (356523/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨148, true, (170123/500000)⟩, ⟨258, true, (211221/500000)⟩, ⟨248, true, (350303/1000000)⟩, ⟨239, true, (381823/1000000)⟩, ⟨237, true, (148169/500000)⟩, ⟨14, true, (85123/250000)⟩, ⟨13, true, (350431/1000000)⟩, ⟨289, true, (356523/500000)⟩, ⟨18, true, (32537/125000)⟩, ⟨48, true, (130077/500000)⟩, ⟨37, true, (342237/1000000)⟩, ⟨579, true, (15463/125000)⟩, ⟨16, true, (164431/1000000)⟩, ⟨56, true, (183957/500000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨146, true, (377601/1000000)⟩, ⟨679, true, (105453/1000000)⟩, ⟨456, true, (75901/500000)⟩, ⟨59, true, (138881/1000000)⟩, ⟨389, true, (328417/1000000)⟩, ⟨235, true, (199593/500000)⟩, ⟨34, true, (211393/500000)⟩, ⟨25, true, (338951/1000000)⟩, ⟨45, true, (60241/200000)⟩, ⟨457, true, (23041/200000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨357, true, (16083/100000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨567, true, (52869/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨357, false, (194133/500000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨259, false, (750987/1000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (41926037139/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 20, 21, 22, 24, 27, 29, 31, 32, 33, 46, 52, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [28, 11, 16], ⟨569, true, (66979/200000)⟩⟩, ⟨.polynomial 58, [28, 73, 7, 19, 45], ⟨15, true, (69683/500000)⟩⟩, ⟨.polynomial 60, [24, 65, 25, 22, 49], ⟨245, true, (23211/125000)⟩⟩, ⟨.polynomial 10, [13, 69, 76, 7, 35], ⟨27, true, (30591/200000)⟩⟩, ⟨.polynomial 12, [7, 54, 11, 62, 35], ⟨279, true, (158549/1000000)⟩⟩, ⟨.polynomial 14, [73, 81, 20, 85, 72, 11, 53], ⟨126, true, (35469/250000)⟩⟩, ⟨.polynomial 62, [3, 77, 63, 84, 8, 19, 43], ⟨46, true, (11757/62500)⟩⟩, ⟨.polynomial 16, [57, 27, 26, 73, 65, 8, 43], ⟨378, true, (71209/500000)⟩⟩]
def state62 : List Endpoint := [⟨378, true, (71209/500000)⟩, ⟨46, true, (11757/62500)⟩, ⟨126, true, (35469/250000)⟩, ⟨279, true, (158549/1000000)⟩, ⟨27, true, (30591/200000)⟩, ⟨245, true, (23211/125000)⟩, ⟨15, true, (69683/500000)⟩, ⟨569, true, (66979/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 18, [29, 74, 71, 4, 31, 12, 55], ⟨247, true, (84353/500000)⟩⟩, ⟨.polynomial 63, [71, 73, 24, 78, 69, 11, 44], ⟨346, true, (141701/1000000)⟩⟩, ⟨.polynomial 23, [37, 35, 8, 68, 16, 21, 43], ⟨79, true, (158493/1000000)⟩⟩, ⟨.polynomial 25, [87, 4, 1], ⟨34, true, (422813/1000000)⟩⟩, ⟨.polynomial 27, [82, 79, 2], ⟨234, true, (327701/1000000)⟩⟩, ⟨.polynomial 65, [4, 8, 67], ⟨249, true, (84051/200000)⟩⟩, ⟨.polynomial 32, [80, 9, 25], ⟨259, true, (375253/1000000)⟩⟩, ⟨.polynomial 35, [0, 64], ⟨59, true, (69441/500000)⟩⟩]
def state63 : List Endpoint := [⟨59, true, (69441/500000)⟩, ⟨259, true, (375253/1000000)⟩, ⟨249, true, (84051/200000)⟩, ⟨234, true, (327701/1000000)⟩, ⟨34, true, (422813/1000000)⟩, ⟨79, true, (158493/1000000)⟩, ⟨346, true, (141701/1000000)⟩, ⟨247, true, (84353/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [65, 82, 89, 12, 4, 3, 79], ⟨347, true, (98531/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 83, 90, 13, 26, 19, 74], ⟨478, true, (154259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 78, 30, 94, 7, 76, 43], ⟨679, true, (52727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 78, 90, 95, 24, 81, 19], ⟨146, true, (11801/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 10, 87, 90, 99, 26, 25], ⟨16, true, (4111/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 81, 15, 91, 23, 82, 21], ⟨468, true, (164313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [62, 0, 86, 89, 8, 29], ⟨269, true, (161459/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 76, 88, 89, 90, 40, 3], ⟨467, true, (70137/500000)⟩⟩]
def state64 : List Endpoint := [⟨467, true, (70137/500000)⟩, ⟨269, true, (161459/1000000)⟩, ⟨468, true, (164313/1000000)⟩, ⟨16, true, (4111/25000)⟩, ⟨146, true, (11801/31250)⟩, ⟨679, true, (52727/500000)⟩, ⟨478, true, (154259/1000000)⟩, ⟨347, true, (98531/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨467, true, (70137/500000)⟩, ⟨269, true, (161459/1000000)⟩, ⟨468, true, (164313/1000000)⟩, ⟨16, true, (4111/25000)⟩, ⟨146, true, (11801/31250)⟩, ⟨679, true, (52727/500000)⟩, ⟨478, true, (154259/1000000)⟩, ⟨347, true, (98531/500000)⟩, ⟨59, true, (69441/500000)⟩, ⟨378, true, (71209/500000)⟩, ⟨279, true, (158549/1000000)⟩, ⟨569, true, (66979/200000)⟩, ⟨13, true, (350431/1000000)⟩, ⟨18, true, (32537/125000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨457, true, (23041/200000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨357, true, (16083/100000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨567, true, (52869/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106241/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 19, 23, 30, 32, 38, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 63, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [24, 38, 42, 7, 43, 4, 14], ⟨167, true, (139923/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [23, 35, 43, 10, 13, 14, 54], ⟨17, true, (30901/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 1, 2, 41, 42, 38, 13], ⟨579, true, (24741/200000)⟩⟩, ⟨.polynomial 46, [59, 6, 46], ⟨13, true, (8761/25000)⟩⟩, ⟨.polynomial 48, [58, 2, 43], ⟨14, true, (68101/200000)⟩⟩, ⟨.polynomial 50, [53, 51, 7], ⟨248, true, (350313/1000000)⟩⟩, ⟨.polynomial 69, [53, 16, 3], ⟨259, true, (187627/500000)⟩⟩, ⟨.polynomial 68, [24, 49, 4], ⟨359, true, (75507/200000)⟩⟩]
def state65 : List Endpoint := [⟨359, true, (75507/200000)⟩, ⟨259, true, (187627/500000)⟩, ⟨248, true, (350313/1000000)⟩, ⟨14, true, (68101/200000)⟩, ⟨13, true, (8761/25000)⟩, ⟨579, true, (24741/200000)⟩, ⟨17, true, (30901/200000)⟩, ⟨167, true, (139923/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 55, [47, 14, 43], ⟨148, true, (340259/1000000)⟩⟩, ⟨.polynomial 56, [28, 6, 14], ⟨569, true, (334897/1000000)⟩⟩, ⟨.polynomial 58, [28, 63, 6, 18, 41], ⟨15, true, (17421/125000)⟩⟩, ⟨.polynomial 14, [60, 67, 15, 71, 59, 7, 43], ⟨126, true, (3547/25000)⟩⟩, ⟨.polynomial 63, [57, 58, 16, 62, 55, 6, 37], ⟨346, true, (70853/500000)⟩⟩, ⟨.polynomial 23, [31, 29, 2, 55, 9, 10, 36], ⟨79, true, (31699/200000)⟩⟩, ⟨.polynomial 35, [7, 47], ⟨59, true, (138883/1000000)⟩⟩, ⟨.polynomial 37, [7, 37], ⟨589, true, (140527/1000000)⟩⟩]
def state66 : List Endpoint := [⟨589, true, (140527/1000000)⟩, ⟨59, true, (138883/1000000)⟩, ⟨79, true, (31699/200000)⟩, ⟨346, true, (70853/500000)⟩, ⟨126, true, (3547/25000)⟩, ⟨15, true, (17421/125000)⟩, ⟨569, true, (334897/1000000)⟩, ⟨148, true, (340259/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [46, 54, 2, 70, 74, 64, 17], ⟨267, true, (12593/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 4, 65, 68, 76, 13, 12], ⟨16, true, (164443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 61, 6, 69, 12, 62, 9], ⟨468, true, (41079/250000)⟩⟩, ⟨.polynomial 43, [2, 24], ⟨289, true, (89131/125000)⟩⟩, ⟨.polynomial 46, [76, 2, 63], ⟨13, true, (350443/1000000)⟩⟩, ⟨.polynomial 50, [69, 67, 2], ⟨248, true, (87579/250000)⟩⟩, ⟨.polynomial 58, [40, 75, 1, 7, 53], ⟨15, true, (139369/1000000)⟩⟩, ⟨.polynomial 61, [1, 7, 3, 64, 49], ⟨489, true, (70203/500000)⟩⟩]
def state67 : List Endpoint := [⟨489, true, (70203/500000)⟩, ⟨15, true, (139369/1000000)⟩, ⟨248, true, (87579/250000)⟩, ⟨13, true, (350443/1000000)⟩, ⟨289, true, (89131/125000)⟩, ⟨468, true, (41079/250000)⟩, ⟨16, true, (164443/1000000)⟩, ⟨267, true, (12593/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨489, true, (70203/500000)⟩, ⟨15, true, (139369/1000000)⟩, ⟨248, true, (87579/250000)⟩, ⟨13, true, (350443/1000000)⟩, ⟨289, true, (89131/125000)⟩, ⟨569, true, (334897/1000000)⟩, ⟨579, true, (24741/200000)⟩, ⟨457, true, (23041/200000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨35, true, (715183/1000000)⟩, ⟨567, true, (52869/500000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 14, 21, 39, 40, 42, 43, 45, 47, 51, 54, 59, 60, 61, 62, 63, 66, 67, 68, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 64, [2, 6, 0, 23, 4, 7, 13], ⟨578, true, (158197/1000000)⟩⟩, ⟨.polynomial 23, [10, 9, 2, 21, 4, 7, 13], ⟨79, true, (4953/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [16, 20, 0, 30, 33, 4, 6], ⟨278, true, (42731/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [14, 18, 2, 20, 12, 6, 32], ⟨37, true, (171123/500000)⟩⟩]
def state68 : List Endpoint := [⟨37, true, (171123/500000)⟩, ⟨278, true, (42731/125000)⟩, ⟨79, true, (4953/31250)⟩, ⟨578, true, (158197/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-715183/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-350443/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-87579/250000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-89131/125000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-334897/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-52869/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-171123/500000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-42731/125000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [((674661602569/876163000000),[]), (-1,[6]), (-1,[7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (715183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((715183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (350443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((350443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨248, true, (87579/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((87579/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (89131/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((89131/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (334897/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((334897/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (52869/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((52869/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (171123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((171123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (42731/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((42731/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hh : h ≤ ((876163/1000000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,splitBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((876163/1000000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,splitBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]

def terminalBox : Box := [((64271/500000),(236301/500000)), ((62283/500000),(107217/250000)), ((155661/250000),(8693/10000)), ((558813/1000000),(8693/10000)), ((155661/250000),(8693/10000)), ((311747/500000),(875129/1000000)), ((187371/500000),(627541/1000000)), ((71239/500000),(378677/1000000)), ((243489/500000),(17001/25000)), ((456163/1000000),(97477/125000)), ((52349/62500),1), ((31733/200000),(470069/1000000)), ((62283/500000),(483177/1000000)), ((10181/12500),1)]

def box0 : Box := [((127977/1000000),(475769/1000000)), ((1243/10000),(217117/500000)), ((569813/1000000),(218811/250000)), ((106241/200000),(218811/250000)), ((531141/1000000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(645397/1000000)), ((123837/1000000),(382751/1000000)), ((243489/500000),(343331/500000)), ((10459/25000),(782929/1000000)), ((209283/250000),1), ((65029/500000),(475203/1000000)), ((1243/10000),(246643/500000)), ((814023/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127977/1000000)⟩, ⟨1,1,true,(1243/10000)⟩, ⟨2,11,true,(65029/500000)⟩, ⟨3,2,true,(569813/1000000)⟩, ⟨4,0,false,(475769/1000000)⟩, ⟨5,12,true,(1243/10000)⟩, ⟨6,11,false,(475203/1000000)⟩, ⟨7,1,false,(217117/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127977/1000000),(475769/1000000)), ((1243/10000),(217117/500000)), ((569813/1000000),(875199/1000000)), ((106241/200000),(218811/250000)), ((133313/250000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(32267/50000)), ((123851/1000000),(382751/1000000)), ((243489/500000),(343331/500000)), ((10459/25000),(195679/250000)), ((209337/250000),1), ((65029/500000),(475203/1000000)), ((1243/10000),(493007/1000000)), ((40713/50000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(209337/250000)⟩, ⟨7,13,true,(40713/50000)⟩, ⟨8,2,false,(875199/1000000)⟩, ⟨9,7,true,(123851/1000000)⟩, ⟨10,12,false,(493007/1000000)⟩, ⟨11,6,false,(32267/50000)⟩, ⟨12,4,true,(133313/250000)⟩, ⟨13,9,false,(195679/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127977/1000000),(475769/1000000)), ((1243/10000),(217117/500000)), ((155109/250000),(875199/1000000)), ((106241/200000),(218811/250000)), ((155109/250000),(875199/1000000)), ((106241/200000),(876163/1000000)), ((354471/1000000),(32267/50000)), ((123851/1000000),(382569/1000000)), ((243489/500000),(34321/50000)), ((88847/200000),(195679/250000)), ((209337/250000),1), ((65029/500000),(475203/1000000)), ((1243/10000),(493007/1000000)), ((40713/50000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(382569/1000000)⟩, ⟨15,6,true,(354471/1000000)⟩, ⟨16,4,true,(155109/250000)⟩, ⟨16,8,false,(34321/50000)⟩, ⟨17,9,true,(418653/1000000)⟩, ⟨18,9,true,(88847/200000)⟩, ⟨19,2,true,(155109/250000)⟩, ⟨19,4,false,(875199/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128411/1000000),(237867/500000)), ((199/1600),(217117/500000)), ((155109/250000),(875199/1000000)), ((531267/1000000),(875199/1000000)), ((155109/250000),(875199/1000000)), ((154823/250000),(876149/1000000)), ((354471/1000000),(32267/50000)), ((123851/1000000),(382569/1000000)), ((243489/500000),(34321/50000)), ((88847/200000),(195679/250000)), ((209337/250000),1), ((79311/500000),(475203/1000000)), ((1243/10000),(493007/1000000)), ((40713/50000),1)]
def cutGroup3 : List Cut := [⟨20,5,false,(876149/1000000)⟩, ⟨21,5,true,(154823/250000)⟩, ⟨22,3,false,(875199/1000000)⟩, ⟨23,3,true,(531267/1000000)⟩, ⟨0,0,true,(128411/1000000)⟩, ⟨1,1,true,(199/1600)⟩, ⟨2,11,true,(79311/500000)⟩, ⟨4,0,false,(237867/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((128411/1000000),(237867/500000)), ((199/1600),(434119/1000000)), ((155109/250000),(870217/1000000)), ((558697/1000000),(875199/1000000)), ((155109/250000),(875199/1000000)), ((154823/250000),(876137/1000000)), ((354471/1000000),(32267/50000)), ((123851/1000000),(382569/1000000)), ((243489/500000),(34321/50000)), ((88847/200000),(195679/250000)), ((837423/1000000),1), ((79311/500000),(118781/250000)), ((199/1600),(493007/1000000)), ((81433/100000),1)]
def cutGroup4 : List Cut := [⟨5,12,true,(199/1600)⟩, ⟨6,3,true,(558697/1000000)⟩, ⟨6,11,false,(118781/250000)⟩, ⟨7,1,false,(434119/1000000)⟩, ⟨7,10,true,(837423/1000000)⟩, ⟨7,13,true,(81433/100000)⟩, ⟨8,2,false,(870217/1000000)⟩, ⟨24,5,false,(876137/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((128411/1000000),(237867/500000)), ((199/1600),(434119/1000000)), ((155109/250000),(870217/1000000)), ((558697/1000000),(875199/1000000)), ((620477/1000000),(875199/1000000)), ((154823/250000),(876137/1000000)), ((14617/40000),(640221/1000000)), ((134723/1000000),(191259/500000)), ((243489/500000),(34321/50000)), ((88847/200000),(782681/1000000)), ((837423/1000000),1), ((79311/500000),(118781/250000)), ((199/1600),(98519/200000)), ((81433/100000),1)]
def cutGroup5 : List Cut := [⟨9,7,true,(124691/1000000)⟩, ⟨10,12,false,(98519/200000)⟩, ⟨11,6,false,(640221/1000000)⟩, ⟨13,9,false,(782681/1000000)⟩, ⟨25,7,true,(134723/1000000)⟩, ⟨14,7,false,(191259/500000)⟩, ⟨15,6,true,(14617/40000)⟩, ⟨16,4,true,(620477/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128411/1000000),(237867/500000)), ((62257/500000),(434119/1000000)), ((620477/1000000),(870217/1000000)), ((558697/1000000),(875199/1000000)), ((620477/1000000),(870217/1000000)), ((622837/1000000),(875309/1000000)), ((14617/40000),(640221/1000000)), ((134723/1000000),(191259/500000)), ((243489/500000),(85793/125000)), ((456091/1000000),(782681/1000000)), ((837423/1000000),1), ((79311/500000),(118781/250000)), ((62257/500000),(98519/200000)), ((81433/100000),1)]
def cutGroup6 : List Cut := [⟨16,8,false,(85793/125000)⟩, ⟨18,9,true,(456091/1000000)⟩, ⟨19,2,true,(620477/1000000)⟩, ⟨19,4,false,(870217/1000000)⟩, ⟨20,5,false,(875309/1000000)⟩, ⟨26,12,true,(62257/500000)⟩, ⟨27,1,true,(62257/500000)⟩, ⟨21,5,true,(622837/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64271/500000),(236301/500000)), ((15567/125000),(434119/1000000)), ((620477/1000000),(870217/1000000)), ((558813/1000000),(870217/1000000)), ((620477/1000000),(870217/1000000)), ((622837/1000000),(875309/1000000)), ((14617/40000),(19853/31250)), ((134723/1000000),(191259/500000)), ((243489/500000),(85793/125000)), ((456091/1000000),(782681/1000000)), ((837423/1000000),1), ((31733/200000),(118781/250000)), ((15567/125000),(98519/200000)), ((81433/100000),1)]
def cutGroup7 : List Cut := [⟨28,6,false,(19853/31250)⟩, ⟨22,3,false,(870217/1000000)⟩, ⟨0,0,true,(64271/500000)⟩, ⟨1,1,true,(15567/125000)⟩, ⟨2,11,true,(31733/200000)⟩, ⟨4,0,false,(236301/500000)⟩, ⟨5,12,true,(15567/125000)⟩, ⟨6,3,true,(558813/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((64271/500000),(236301/500000)), ((15567/125000),(215511/500000)), ((620477/1000000),(8693/10000)), ((558813/1000000),(870217/1000000)), ((620477/1000000),(870217/1000000)), ((622837/1000000),(437641/500000)), ((14617/40000),(629247/1000000)), ((134723/1000000),(191259/500000)), ((243489/500000),(85793/125000)), ((456091/1000000),(782681/1000000)), ((52349/62500),1), ((31733/200000),(470069/1000000)), ((15567/125000),(483177/1000000)), ((10181/12500),1)]
def cutGroup8 : List Cut := [⟨6,11,false,(470069/1000000)⟩, ⟨7,1,false,(215511/500000)⟩, ⟨7,10,true,(52349/62500)⟩, ⟨7,13,true,(10181/12500)⟩, ⟨8,2,false,(8693/10000)⟩, ⟨24,5,false,(437641/500000)⟩, ⟨10,12,false,(483177/1000000)⟩, ⟨11,6,false,(629247/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64271/500000),(236301/500000)), ((15567/125000),(107217/250000)), ((620477/1000000),(8693/10000)), ((558813/1000000),(870217/1000000)), ((155661/250000),(870217/1000000)), ((622837/1000000),(437641/500000)), ((187371/500000),(629247/1000000)), ((71239/500000),(378677/1000000)), ((243489/500000),(17001/25000)), ((456163/1000000),(97477/125000)), ((52349/62500),1), ((31733/200000),(470069/1000000)), ((15567/125000),(483177/1000000)), ((10181/12500),1)]
def cutGroup9 : List Cut := [⟨13,9,false,(97477/125000)⟩, ⟨25,7,true,(71239/500000)⟩, ⟨14,7,false,(378677/1000000)⟩, ⟨15,1,false,(107217/250000)⟩, ⟨15,6,true,(187371/500000)⟩, ⟨16,4,true,(155661/250000)⟩, ⟨16,8,false,(17001/25000)⟩, ⟨18,9,true,(456163/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,2,true,(155661/250000)⟩, ⟨19,4,false,(8693/10000)⟩, ⟨20,5,false,(875129/1000000)⟩, ⟨26,12,true,(62283/500000)⟩, ⟨27,1,true,(62283/500000)⟩, ⟨21,5,true,(311747/500000)⟩, ⟨28,6,false,(627541/1000000)⟩, ⟨22,3,false,(8693/10000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hbox hs hb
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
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
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-26982044257/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-136190299101/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((7602742363/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-9024162903/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((41766474229/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3622889841/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-16035330557/250000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-204227020579/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-188323903081/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-100918420877/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((9629147/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((86644453361/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((19123166171/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (7805818497/10000000000)⟩, ⟨148, false, (44473857679/62500000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨124, false, (437201452393/500000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨235, false, (372367/500000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨18, false, (746587/1000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (733816119/2500000000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32125097969/250000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (80719578731/250000000000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (20064147101/50000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨245, true, (117665289/625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (108257464093/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (99111914131/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (7805818497/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((7805818497/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (44473857679/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((44473857679/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (305743513691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((305743513691/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (314277313119/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((314277313119/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (191161/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((191161/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (8693/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((8693/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (4051676027/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((4051676027/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (20616807401/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((20616807401/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (372367/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((372367/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (79640645413/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((79640645413/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50893925983/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50893925983/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437717/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437717/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (62211404059/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((62211404059/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437201452393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437201452393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (325869160343/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((325869160343/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (372367/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((372367/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (3236986331/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((3236986331/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (433852849191/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((433852849191/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (746587/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((746587/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (213175523697/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((213175523697/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (408930431307/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((408930431307/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (409833488667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((409833488667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (117756210687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((117756210687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (6490080791/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((6490080791/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (8693/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((8693/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (4087257857/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((4087257857/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (236143237161/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((236143237161/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (19906782627/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((19906782627/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (2787485393/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-2787485393/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (733816119/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-733816119/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32125097969/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32125097969/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (155661/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-155661/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (5672668067/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-5672668067/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (1307/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1307/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (80719578731/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-80719578731/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (3622889841/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3622889841/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (20064147101/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-20064147101/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (148938597223/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-148938597223/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (117665289/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-117665289/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (108257464093/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-108257464093/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (99111914131/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-99111914131/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 7 9 2 4 5 8
def clause : Clause := [[(-1,[245, 789]), (-1,[458, 279]), (1,[258, 479]), (-1,[248, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 58, 80, 60, 7], ⟨24, true, (29127/125000)⟩⟩, ⟨.polynomial 1, [83, 52, 81, 54, 8], ⟨29, true, (109727/1000000)⟩⟩, ⟨.polynomial 2, [62, 54, 61, 56, 14], ⟨126, true, (68663/500000)⟩⟩, ⟨.polynomial 3, [62, 54, 60, 55, 15], ⟨269, true, (81867/500000)⟩⟩, ⟨.polynomial 4, [82, 52, 78, 54, 29], ⟨358, true, (123563/1000000)⟩⟩, ⟨.polynomial 5, [84, 51, 81, 54, 28], ⟨346, true, (8631/62500)⟩⟩, ⟨.polynomial 6, [84, 52, 82, 53, 29], ⟨356, true, (188669/1000000)⟩⟩, ⟨.polynomial 7, [84, 2, 81, 54, 31], ⟨138, true, (239493/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (239493/1000000)⟩, ⟨356, true, (188669/1000000)⟩, ⟨346, true, (8631/62500)⟩, ⟨358, true, (123563/1000000)⟩, ⟨269, true, (81867/500000)⟩, ⟨126, true, (68663/500000)⟩, ⟨29, true, (109727/1000000)⟩, ⟨24, true, (29127/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 64, 78, 74, 35], ⟨357, true, (142051/1000000)⟩⟩, ⟨.polynomial 9, [86, 42, 77, 56, 12], ⟨15, true, (26681/200000)⟩⟩, ⟨.polynomial 10, [87, 39, 78, 2, 28], ⟨139, true, (26819/200000)⟩⟩, ⟨.polynomial 11, [86, 67, 81, 75, 15], ⟨27, true, (135733/1000000)⟩⟩, ⟨.polynomial 12, [10, 41, 80, 63, 29], ⟨129, true, (109663/1000000)⟩⟩, ⟨.polynomial 13, [75, 41, 64, 57, 15], ⟨279, true, (147981/1000000)⟩⟩, ⟨.polynomial 14, [75, 88, 55, 97, 72, 92, 39], ⟨258, true, (311701/1000000)⟩⟩, ⟨.polynomial 15, [92, 74, 61, 14, 91, 75, 31], ⟨16, true, (159133/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (159133/1000000)⟩, ⟨258, true, (311701/1000000)⟩, ⟨279, true, (147981/1000000)⟩, ⟨129, true, (109663/1000000)⟩, ⟨27, true, (135733/1000000)⟩, ⟨139, true, (26819/200000)⟩, ⟨15, true, (26681/200000)⟩, ⟨357, true, (142051/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 82, 59, 72, 60, 1, 24], ⟨378, true, (21721/200000)⟩⟩, ⟨.polynomial 17, [67, 98, 90, 82, 95, 76, 42], ⟨256, true, (25113/200000)⟩⟩, ⟨.polynomial 18, [97, 74, 68, 6, 91, 82, 42], ⟨247, true, (30473/200000)⟩⟩, ⟨.polynomial 19, [69, 99, 92, 82, 97, 77, 44], ⟨258, true, (62643/200000)⟩⟩, ⟨.polynomial 20, [79, 12, 72, 69, 78, 66, 34], ⟨468, true, (38733/250000)⟩⟩, ⟨.polynomial 21, [3, 13, 73, 68, 1, 67, 35], ⟨568, true, (179683/1000000)⟩⟩, ⟨.polynomial 22, [51, 87, 73, 68, 9, 67, 29], ⟨369, true, (61047/500000)⟩⟩, ⟨.polynomial 23, [18, 7, 92, 69, 97, 59, 47], ⟨168, true, (10197/62500)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (10197/62500)⟩, ⟨369, true, (61047/500000)⟩, ⟨568, true, (179683/1000000)⟩, ⟨468, true, (38733/250000)⟩, ⟨258, true, (62643/200000)⟩, ⟨247, true, (30473/200000)⟩, ⟨256, true, (25113/200000)⟩, ⟨378, true, (21721/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [102, 54, 14, 68, 101, 56, 29], ⟨79, true, (59183/500000)⟩⟩, ⟨.polynomial 25, [13, 95, 81], ⟨25, true, (321733/1000000)⟩⟩, ⟨.polynomial 26, [102, 10, 72], ⟨13, true, (345133/1000000)⟩⟩, ⟨.polynomial 27, [92, 86, 21], ⟨234, true, (5064/15625)⟩⟩, ⟨.polynomial 28, [93, 10, 21], ⟨235, true, (203617/500000)⟩⟩, ⟨.polynomial 29, [94, 25, 6], ⟨239, true, (94707/250000)⟩⟩, ⟨.polynomial 30, [89, 82, 9], ⟨248, true, (85233/250000)⟩⟩, ⟨.polynomial 31, [13, 83, 9], ⟨258, true, (49781/125000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (49781/125000)⟩, ⟨248, true, (85233/250000)⟩, ⟨239, true, (94707/250000)⟩, ⟨235, true, (203617/500000)⟩, ⟨234, true, (5064/15625)⟩, ⟨13, true, (345133/1000000)⟩, ⟨25, true, (321733/1000000)⟩, ⟨79, true, (59183/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 18, 64], ⟨259, true, (333981/1000000)⟩⟩, ⟨.polynomial 33, [30, 85, 9], ⟨128, true, (196739/500000)⟩⟩, ⟨.polynomial 34, [25, 78, 66], ⟨359, true, (328051/1000000)⟩⟩, ⟨.polynomial 35, [18, 79, 63], ⟨389, true, (58921/200000)⟩⟩, ⟨.polynomial 36, [9, 58], ⟨18, true, (186221/1000000)⟩⟩, ⟨.polynomial 37, [112, 59], ⟨78, true, (75269/500000)⟩⟩, ⟨.polynomial 38, [3, 40], ⟨589, true, (65981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 95, 109, 27, 117, 10], ⟨357, true, (40193/250000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (40193/250000)⟩, ⟨589, true, (65981/500000)⟩, ⟨78, true, (75269/500000)⟩, ⟨18, true, (186221/1000000)⟩, ⟨389, true, (58921/200000)⟩, ⟨359, true, (328051/1000000)⟩, ⟨128, true, (196739/500000)⟩, ⟨259, true, (333981/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [67, 96, 110, 28, 109, 8], ⟨578, true, (1517/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 93, 108, 122, 113, 101, 79], ⟨146, true, (341373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 88, 26, 118, 115, 92, 84], ⟨456, true, (30121/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 89, 27, 119, 112, 38, 77], ⟨568, true, (201329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 89, 111, 120, 112, 33, 73], ⟨169, true, (68919/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 82, 20, 116, 126, 104, 41], ⟨267, true, (101043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [66, 83, 21, 117, 120, 94, 10], ⟨378, true, (5483/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 6, 9, 117, 115, 80, 76], ⟨179, true, (56643/500000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (56643/500000)⟩, ⟨378, true, (5483/40000)⟩, ⟨267, true, (101043/1000000)⟩, ⟨169, true, (68919/500000)⟩, ⟨568, true, (201329/1000000)⟩, ⟨456, true, (30121/200000)⟩, ⟨146, true, (341373/1000000)⟩, ⟨578, true, (1517/12500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨179, true, (56643/500000)⟩, ⟨378, true, (5483/40000)⟩, ⟨267, true, (101043/1000000)⟩, ⟨169, true, (68919/500000)⟩, ⟨568, true, (201329/1000000)⟩, ⟨456, true, (30121/200000)⟩, ⟨146, true, (341373/1000000)⟩, ⟨578, true, (1517/12500)⟩, ⟨357, true, (40193/250000)⟩, ⟨589, true, (65981/500000)⟩, ⟨78, true, (75269/500000)⟩, ⟨18, true, (186221/1000000)⟩, ⟨128, true, (196739/500000)⟩, ⟨259, true, (333981/1000000)⟩, ⟨248, true, (85233/250000)⟩, ⟨239, true, (94707/250000)⟩, ⟨235, true, (203617/500000)⟩, ⟨234, true, (5064/15625)⟩, ⟨13, true, (345133/1000000)⟩, ⟨25, true, (321733/1000000)⟩, ⟨79, true, (59183/500000)⟩, ⟨168, true, (10197/62500)⟩, ⟨247, true, (30473/200000)⟩, ⟨256, true, (25113/200000)⟩, ⟨279, true, (147981/1000000)⟩, ⟨129, true, (109663/1000000)⟩, ⟨356, true, (188669/1000000)⟩, ⟨346, true, (8631/62500)⟩, ⟨126, true, (68663/500000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨148, false, (44473857679/62500000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨124, false, (437201452393/500000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨235, false, (372367/500000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32125097969/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (99111914131/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 34, 35, 41, 42, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 107, 108, 111, 113, 115, 116, 118, 119, 121, 122, 124, 126, 127, 128, 129, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [46, 56, 20, 10, 87, 66, 65], ⟨457, true, (22587/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 28, 80, 83, 20, 91, 88], ⟨56, true, (34773/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 29, 81, 84, 80, 10, 1], ⟨567, true, (105599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [47, 29, 26, 85, 17, 75, 69], ⟨468, true, (15581/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 74, 32, 86, 28, 72, 4], ⟨679, true, (5187/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 69, 82, 27, 18, 70, 64], ⟨579, true, (11863/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [47, 2, 82, 85, 86, 18], ⟨126, true, (3697/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [48, 3, 83, 86, 49, 37], ⟨146, false, (179837/250000)⟩⟩]
def state6 : List Endpoint := [⟨146, false, (179837/250000)⟩, ⟨126, true, (3697/25000)⟩, ⟨579, true, (11863/100000)⟩, ⟨679, true, (5187/50000)⟩, ⟨468, true, (15581/100000)⟩, ⟨567, true, (105599/1000000)⟩, ⟨56, true, (34773/100000)⟩, ⟨457, true, (22587/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 69, 85, 86, 25, 82, 81], ⟨347, true, (101323/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 70, 86, 87, 88, 14, 15], ⟨467, true, (17221/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [49, 71, 87, 88, 24, 76, 73], ⟨478, true, (71279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 73, 79, 2, 81, 17, 14], ⟨167, true, (66359/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [43, 68, 80, 13, 30, 23, 96], ⟨17, true, (36381/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 69, 81, 14, 28, 88], ⟨279, true, (40791/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [43, 72, 21, 75, 33, 108, 106], ⟨27, true, (35603/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 73, 22, 76, 105, 33, 103], ⟨37, true, (13549/40000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (13549/40000)⟩, ⟨27, true, (35603/250000)⟩, ⟨279, true, (40791/250000)⟩, ⟨17, true, (36381/250000)⟩, ⟨167, true, (66359/500000)⟩, ⟨478, true, (71279/500000)⟩, ⟨467, true, (17221/125000)⟩, ⟨347, true, (101323/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 74, 23, 77, 42, 86, 85], ⟨367, true, (52199/500000)⟩⟩, ⟨.polynomial 39, [31, 71], ⟨48, true, (63469/250000)⟩⟩, ⟨.polynomial 40, [108, 68], ⟨58, true, (440693/1000000)⟩⟩, ⟨.polynomial 41, [37, 69], ⟨18, true, (6431/25000)⟩⟩, ⟨.polynomial 42, [77, 51], ⟨139, true, (186761/1000000)⟩⟩, ⟨.polynomial 43, [4, 18], ⟨35, true, (716847/1000000)⟩⟩, ⟨.polynomial 44, [24, 17], ⟨289, true, (711633/1000000)⟩⟩, ⟨.polynomial 45, [8, 108, 101], ⟨25, true, (82103/250000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (82103/250000)⟩, ⟨289, true, (711633/1000000)⟩, ⟨35, true, (716847/1000000)⟩, ⟨139, true, (186761/1000000)⟩, ⟨18, true, (6431/25000)⟩, ⟨58, true, (440693/1000000)⟩, ⟨48, true, (63469/250000)⟩, ⟨367, true, (52199/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [110, 109, 23], ⟨45, true, (59787/200000)⟩⟩, ⟨.polynomial 47, [111, 12, 89], ⟨14, true, (82881/250000)⟩⟩, ⟨.polynomial 48, [108, 28, 9], ⟨237, true, (298441/1000000)⟩⟩, ⟨.polynomial 49, [106, 103, 23], ⟨248, true, (34181/100000)⟩⟩, ⟨.polynomial 50, [50, 14, 90], ⟨249, true, (408529/1000000)⟩⟩, ⟨.polynomial 51, [52, 105, 33], ⟨258, true, (209947/500000)⟩⟩, ⟨.polynomial 52, [23, 106, 51], ⟨128, true, (6313/15625)⟩⟩, ⟨.polynomial 53, [32, 99, 87], ⟨389, true, (12923/40000)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (12923/40000)⟩, ⟨128, true, (6313/15625)⟩, ⟨258, true, (209947/500000)⟩, ⟨249, true, (408529/1000000)⟩, ⟨248, true, (34181/100000)⟩, ⟨237, true, (298441/1000000)⟩, ⟨14, true, (82881/250000)⟩, ⟨45, true, (59787/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨389, true, (12923/40000)⟩, ⟨128, true, (6313/15625)⟩, ⟨258, true, (209947/500000)⟩, ⟨249, true, (408529/1000000)⟩, ⟨248, true, (34181/100000)⟩, ⟨237, true, (298441/1000000)⟩, ⟨14, true, (82881/250000)⟩, ⟨45, true, (59787/200000)⟩, ⟨25, true, (82103/250000)⟩, ⟨289, true, (711633/1000000)⟩, ⟨35, true, (716847/1000000)⟩, ⟨139, true, (186761/1000000)⟩, ⟨18, true, (6431/25000)⟩, ⟨58, true, (440693/1000000)⟩, ⟨48, true, (63469/250000)⟩, ⟨37, true, (13549/40000)⟩, ⟨167, true, (66359/500000)⟩, ⟨478, true, (71279/500000)⟩, ⟨467, true, (17221/125000)⟩, ⟨146, false, (179837/250000)⟩, ⟨579, true, (11863/100000)⟩, ⟨679, true, (5187/50000)⟩, ⟨567, true, (105599/1000000)⟩, ⟨56, true, (34773/100000)⟩, ⟨457, true, (22587/200000)⟩, ⟨179, true, (56643/500000)⟩, ⟨589, true, (65981/500000)⟩, ⟨239, true, (94707/250000)⟩, ⟨235, true, (203617/500000)⟩, ⟨13, true, (345133/1000000)⟩, ⟨129, true, (109663/1000000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32125097969/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (99111914131/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22, 24, 26, 27, 29, 30, 31, 32, 41, 47, 48, 50, 57, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124, 125, 126] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [61, 18, 16], ⟨146, true, (181743/500000)⟩⟩, ⟨.polynomial 55, [62, 18, 57], ⟨148, true, (164279/500000)⟩⟩, ⟨.polynomial 56, [61, 24, 18], ⟨156, true, (331317/1000000)⟩⟩, ⟨.polynomial 57, [25, 23, 24], ⟨569, true, (327969/1000000)⟩⟩, ⟨.polynomial 58, [60, 29, 59], ⟨189, true, (149643/500000)⟩⟩, ⟨.polynomial 0, [93, 9, 91, 81, 42], ⟨24, true, (240099/1000000)⟩⟩, ⟨.polynomial 1, [94, 15, 92, 36, 43], ⟨29, true, (117353/1000000)⟩⟩, ⟨.polynomial 2, [83, 79, 82, 8, 49], ⟨126, true, (74729/500000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (74729/500000)⟩, ⟨29, true, (117353/1000000)⟩, ⟨24, true, (240099/1000000)⟩, ⟨189, true, (149643/500000)⟩, ⟨569, true, (327969/1000000)⟩, ⟨156, true, (331317/1000000)⟩, ⟨148, true, (164279/500000)⟩, ⟨146, true, (181743/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [83, 17, 11, 80, 50], ⟨269, true, (167453/1000000)⟩⟩, ⟨.polynomial 4, [19, 78, 92, 80, 61], ⟨358, true, (63081/500000)⟩⟩, ⟨.polynomial 6, [20, 77, 94, 78, 60], ⟨356, true, (191943/1000000)⟩⟩, ⟨.polynomial 7, [40, 1, 94, 79, 62], ⟨138, true, (9997/40000)⟩⟩, ⟨.polynomial 59, [20, 83, 19, 40, 63], ⟨245, true, (23677/125000)⟩⟩, ⟨.polynomial 8, [23, 87, 94, 41, 67], ⟨357, true, (164107/1000000)⟩⟩, ⟨.polynomial 9, [43, 71, 94, 82, 47], ⟨15, true, (14319/100000)⟩⟩, ⟨.polynomial 11, [30, 89, 96, 20, 49], ⟨27, true, (15499/100000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (15499/100000)⟩, ⟨15, true, (14319/100000)⟩, ⟨357, true, (164107/1000000)⟩, ⟨245, true, (23677/125000)⟩, ⟨138, true, (9997/40000)⟩, ⟨356, true, (191943/1000000)⟩, ⟨358, true, (63081/500000)⟩, ⟨269, true, (167453/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [20, 42, 25, 79, 55], ⟨489, true, (139737/1000000)⟩⟩, ⟨.polynomial 12, [10, 12, 97, 26, 62], ⟨129, true, (116749/1000000)⟩⟩, ⟨.polynomial 13, [45, 73, 27, 83, 50], ⟨279, true, (82923/500000)⟩⟩, ⟨.polynomial 61, [6, 98, 82, 106, 23, 42, 58], ⟨46, true, (182221/1000000)⟩⟩, ⟨.polynomial 15, [49, 95, 87, 14, 104, 96, 64], ⟨16, true, (169651/1000000)⟩⟩, ⟨.polynomial 16, [76, 49, 21, 95, 86, 23, 59], ⟨378, true, (143633/1000000)⟩⟩, ⟨.polynomial 17, [93, 109, 29, 100, 32, 97, 74], ⟨256, true, (130433/1000000)⟩⟩, ⟨.polynomial 18, [108, 97, 94, 7, 30, 28, 74], ⟨247, true, (168343/1000000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (168343/1000000)⟩, ⟨256, true, (130433/1000000)⟩, ⟨378, true, (143633/1000000)⟩, ⟨16, true, (169651/1000000)⟩, ⟨46, true, (182221/1000000)⟩, ⟨279, true, (82923/500000)⟩, ⟨129, true, (116749/1000000)⟩, ⟨489, true, (139737/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [94, 96, 23, 101, 91, 28, 61], ⟨346, true, (143509/1000000)⟩⟩, ⟨.polynomial 20, [100, 13, 97, 95, 29, 92, 68], ⟨468, true, (20673/125000)⟩⟩, ⟨.polynomial 22, [21, 104, 35, 93, 8, 92, 63], ⟨369, true, (127169/1000000)⟩⟩, ⟨.polynomial 63, [31, 47, 10, 101, 36, 51, 68], ⟨578, true, (152967/1000000)⟩⟩, ⟨.polynomial 23, [18, 7, 41, 95, 111, 25, 79], ⟨168, true, (178103/1000000)⟩⟩, ⟨.polynomial 24, [39, 54, 14, 94, 58, 49, 64], ⟨79, true, (38959/250000)⟩⟩, ⟨.polynomial 25, [14, 111, 104], ⟨25, true, (34099/100000)⟩⟩, ⟨.polynomial 64, [115, 11, 6], ⟨34, true, (41873/100000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (41873/100000)⟩, ⟨25, true, (34099/100000)⟩, ⟨79, true, (38959/250000)⟩, ⟨168, true, (178103/1000000)⟩, ⟨578, true, (152967/1000000)⟩, ⟨369, true, (127169/1000000)⟩, ⟨468, true, (20673/125000)⟩, ⟨346, true, (143509/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [116, 11, 99], ⟨13, true, (355651/1000000)⟩⟩, ⟨.polynomial 27, [111, 108, 8], ⟨234, true, (329509/1000000)⟩⟩, ⟨.polynomial 28, [112, 11, 23], ⟨235, true, (25961/62500)⟩⟩, ⟨.polynomial 29, [113, 26, 8], ⟨239, true, (193811/500000)⟩⟩, ⟨.polynomial 30, [111, 108, 10], ⟨248, true, (43923/125000)⟩⟩, ⟨.polynomial 65, [13, 18, 97], ⟨249, true, (427189/1000000)⟩⟩, ⟨.polynomial 33, [30, 110, 9], ⟨128, true, (420561/1000000)⟩⟩, ⟨.polynomial 34, [25, 104, 59], ⟨359, true, (375737/1000000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (375737/1000000)⟩, ⟨128, true, (420561/1000000)⟩, ⟨249, true, (427189/1000000)⟩, ⟨248, true, (43923/125000)⟩, ⟨239, true, (193811/500000)⟩, ⟨235, true, (25961/62500)⟩, ⟨234, true, (329509/1000000)⟩, ⟨13, true, (355651/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨359, true, (375737/1000000)⟩, ⟨128, true, (420561/1000000)⟩, ⟨249, true, (427189/1000000)⟩, ⟨248, true, (43923/125000)⟩, ⟨239, true, (193811/500000)⟩, ⟨235, true, (25961/62500)⟩, ⟨234, true, (329509/1000000)⟩, ⟨13, true, (355651/1000000)⟩, ⟨34, true, (41873/100000)⟩, ⟨25, true, (34099/100000)⟩, ⟨79, true, (38959/250000)⟩, ⟨168, true, (178103/1000000)⟩, ⟨578, true, (152967/1000000)⟩, ⟨369, true, (127169/1000000)⟩, ⟨468, true, (20673/125000)⟩, ⟨346, true, (143509/1000000)⟩, ⟨247, true, (168343/1000000)⟩, ⟨256, true, (130433/1000000)⟩, ⟨378, true, (143633/1000000)⟩, ⟨16, true, (169651/1000000)⟩, ⟨279, true, (82923/500000)⟩, ⟨129, true, (116749/1000000)⟩, ⟨27, true, (15499/100000)⟩, ⟨15, true, (14319/100000)⟩, ⟨356, true, (191943/1000000)⟩, ⟨358, true, (63081/500000)⟩, ⟨269, true, (167453/1000000)⟩, ⟨126, true, (74729/500000)⟩, ⟨189, true, (149643/500000)⟩, ⟨569, true, (327969/1000000)⟩, ⟨148, true, (164279/500000)⟩, ⟨14, true, (82881/250000)⟩, ⟨45, true, (59787/200000)⟩, ⟨289, true, (711633/1000000)⟩, ⟨35, true, (716847/1000000)⟩, ⟨139, true, (186761/1000000)⟩, ⟨18, true, (6431/25000)⟩, ⟨58, true, (440693/1000000)⟩, ⟨48, true, (63469/250000)⟩, ⟨37, true, (13549/40000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32125097969/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 29, 30, 31, 32, 35, 36, 38, 46, 47, 49, 50, 51, 52, 53, 54, 55, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [18, 74, 65], ⟨389, true, (329633/1000000)⟩⟩, ⟨.polynomial 37, [40, 60], ⟨78, true, (45691/250000)⟩⟩, ⟨.polynomial 38, [2, 44], ⟨589, true, (18893/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 86, 93, 25, 37, 8], ⟨357, true, (10331/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 87, 94, 26, 42, 7, 76], ⟨478, true, (154209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 86, 93, 100, 36, 90, 35], ⟨146, true, (95439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 2, 96, 45, 29, 83], ⟨157, true, (93839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [67, 83, 26, 100, 39, 87, 80], ⟨456, true, (153497/1000000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (153497/1000000)⟩, ⟨157, true, (93839/1000000)⟩, ⟨146, true, (95439/250000)⟩, ⟨478, true, (154209/1000000)⟩, ⟨357, true, (10331/62500)⟩, ⟨589, true, (18893/125000)⟩, ⟨78, true, (45691/250000)⟩, ⟨389, true, (329633/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 84, 27, 101, 45, 33, 76], ⟨568, true, (102141/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [68, 84, 97, 102, 98, 44, 37], ⟨169, true, (152241/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [67, 79, 20, 101, 105, 94, 36], ⟨267, true, (50733/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 23, 9, 101, 100, 78, 39], ⟨179, true, (57749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 77, 22, 10, 44, 84, 83], ⟨457, true, (115071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 28, 97, 100, 22, 47, 45], ⟨56, true, (368291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 29, 98, 101, 97, 10, 1], ⟨567, true, (26639/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 91, 42, 102, 35, 89, 3], ⟨679, true, (21321/200000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (21321/200000)⟩, ⟨567, true, (26639/250000)⟩, ⟨56, true, (368291/1000000)⟩, ⟨457, true, (115071/1000000)⟩, ⟨179, true, (57749/500000)⟩, ⟨267, true, (50733/500000)⟩, ⟨169, true, (152241/1000000)⟩, ⟨568, true, (102141/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 92, 43, 103, 49, 15, 44], ⟨689, true, (73017/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [69, 31, 98, 101, 102, 18], ⟨126, true, (151929/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [70, 32, 99, 102, 20, 51], ⟨269, true, (85121/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [69, 12, 101, 102, 25, 99, 98], ⟨347, true, (203469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [70, 13, 102, 103, 104, 12, 14], ⟨467, true, (35801/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 90, 95, 1, 97, 15, 11], ⟨167, true, (70507/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [64, 87, 96, 40, 29, 58, 111], ⟨17, true, (6317/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 88, 97, 41, 27, 56], ⟨279, true, (167183/1000000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (167183/1000000)⟩, ⟨17, true, (6317/40000)⟩, ⟨167, true, (70507/500000)⟩, ⟨467, true, (35801/250000)⟩, ⟨347, true, (203469/1000000)⟩, ⟨269, true, (85121/500000)⟩, ⟨126, true, (151929/1000000)⟩, ⟨689, true, (73017/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [64, 2, 3, 94, 95, 91, 53], ⟨579, true, (123377/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [66, 91, 37, 18, 59, 32, 117], ⟨37, true, (173093/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 92, 38, 19, 50, 102, 101], ⟨367, true, (26197/250000)⟩⟩, ⟨.polynomial 39, [30, 90], ⟨48, true, (261659/1000000)⟩⟩, ⟨.polynomial 40, [62, 87], ⟨58, true, (455201/1000000)⟩⟩, ⟨.polynomial 41, [36, 88], ⟨18, true, (265079/1000000)⟩⟩, ⟨.polynomial 42, [58, 72], ⟨139, true, (10017/50000)⟩⟩, ⟨.polynomial 43, [4, 16], ⟨35, true, (359097/500000)⟩⟩]
def state18 : List Endpoint := [⟨35, true, (359097/500000)⟩, ⟨139, true, (10017/50000)⟩, ⟨18, true, (265079/1000000)⟩, ⟨58, true, (455201/1000000)⟩, ⟨48, true, (261659/1000000)⟩, ⟨367, true, (26197/250000)⟩, ⟨37, true, (173093/500000)⟩, ⟨579, true, (123377/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨35, true, (359097/500000)⟩, ⟨139, true, (10017/50000)⟩, ⟨18, true, (265079/1000000)⟩, ⟨58, true, (455201/1000000)⟩, ⟨48, true, (261659/1000000)⟩, ⟨367, true, (26197/250000)⟩, ⟨37, true, (173093/500000)⟩, ⟨579, true, (123377/1000000)⟩, ⟨279, true, (167183/1000000)⟩, ⟨17, true, (6317/40000)⟩, ⟨269, true, (85121/500000)⟩, ⟨126, true, (151929/1000000)⟩, ⟨689, true, (73017/200000)⟩, ⟨679, true, (21321/200000)⟩, ⟨567, true, (26639/250000)⟩, ⟨56, true, (368291/1000000)⟩, ⟨457, true, (115071/1000000)⟩, ⟨179, true, (57749/500000)⟩, ⟨267, true, (50733/500000)⟩, ⟨568, true, (102141/500000)⟩, ⟨146, true, (95439/250000)⟩, ⟨478, true, (154209/1000000)⟩, ⟨589, true, (18893/125000)⟩, ⟨389, true, (329633/1000000)⟩, ⟨248, true, (43923/125000)⟩, ⟨235, true, (25961/62500)⟩, ⟨13, true, (355651/1000000)⟩, ⟨34, true, (41873/100000)⟩, ⟨25, true, (34099/100000)⟩, ⟨168, true, (178103/1000000)⟩, ⟨369, true, (127169/1000000)⟩, ⟨247, true, (168343/1000000)⟩, ⟨256, true, (130433/1000000)⟩, ⟨129, true, (116749/1000000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 29, 31, 35, 37, 39, 40, 41, 43, 45, 48, 49, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [18, 13], ⟨289, true, (714921/1000000)⟩⟩, ⟨.polynomial 46, [85, 84, 17], ⟨45, true, (301071/1000000)⟩⟩, ⟨.polynomial 47, [86, 11, 66], ⟨14, true, (13757/40000)⟩⟩, ⟨.polynomial 48, [83, 21, 8], ⟨237, true, (149627/500000)⟩⟩, ⟨.polynomial 66, [84, 14, 34], ⟨239, true, (390411/1000000)⟩⟩, ⟨.polynomial 50, [36, 13, 68], ⟨249, true, (214263/500000)⟩⟩, ⟨.polynomial 51, [38, 80, 25], ⟨258, true, (85543/200000)⟩⟩, ⟨.polynomial 52, [18, 81, 36], ⟨128, true, (52879/125000)⟩⟩]
def state19 : List Endpoint := [⟨128, true, (52879/125000)⟩, ⟨258, true, (85543/200000)⟩, ⟨249, true, (214263/500000)⟩, ⟨239, true, (390411/1000000)⟩, ⟨237, true, (149627/500000)⟩, ⟨14, true, (13757/40000)⟩, ⟨45, true, (301071/1000000)⟩, ⟨289, true, (714921/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [72, 29, 68], ⟨148, true, (340209/1000000)⟩⟩, ⟨.polynomial 57, [23, 16, 22], ⟨569, true, (168269/500000)⟩⟩, ⟨.polynomial 58, [70, 27, 69], ⟨189, true, (150749/500000)⟩⟩, ⟨.polynomial 0, [100, 35, 98, 89, 52], ⟨24, true, (241179/1000000)⟩⟩, ⟨.polynomial 1, [101, 11, 99, 45, 53], ⟨29, true, (120121/1000000)⟩⟩, ⟨.polynomial 2, [91, 87, 90, 5, 59], ⟨126, true, (76149/500000)⟩⟩, ⟨.polynomial 3, [91, 13, 8, 88, 60], ⟨269, true, (85467/500000)⟩⟩, ⟨.polynomial 4, [15, 86, 100, 88, 71], ⟨358, true, (31579/250000)⟩⟩]
def state20 : List Endpoint := [⟨358, true, (31579/250000)⟩, ⟨269, true, (85467/500000)⟩, ⟨126, true, (76149/500000)⟩, ⟨29, true, (120121/1000000)⟩, ⟨24, true, (241179/1000000)⟩, ⟨189, true, (150749/500000)⟩, ⟨569, true, (168269/500000)⟩, ⟨148, true, (340209/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [16, 85, 102, 86, 70], ⟨356, true, (24017/125000)⟩⟩, ⟨.polynomial 7, [43, 1, 102, 87, 72], ⟨138, true, (50303/200000)⟩⟩, ⟨.polynomial 59, [46, 91, 16, 43, 73], ⟨245, true, (24391/125000)⟩⟩, ⟨.polynomial 8, [19, 95, 102, 44, 77], ⟨357, true, (165493/1000000)⟩⟩, ⟨.polynomial 9, [46, 81, 102, 90, 57], ⟨15, true, (144747/1000000)⟩⟩, ⟨.polynomial 11, [27, 97, 104, 17, 59], ⟨27, true, (157003/1000000)⟩⟩, ⟨.polynomial 60, [46, 44, 21, 88, 65], ⟨489, true, (150171/1000000)⟩⟩, ⟨.polynomial 12, [10, 12, 105, 22, 72], ⟨129, true, (59181/500000)⟩⟩]
def state21 : List Endpoint := [⟨129, true, (59181/500000)⟩, ⟨489, true, (150171/1000000)⟩, ⟨27, true, (157003/1000000)⟩, ⟨15, true, (144747/1000000)⟩, ⟨357, true, (165493/1000000)⟩, ⟨245, true, (24391/125000)⟩, ⟨138, true, (50303/200000)⟩, ⟨356, true, (24017/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [19, 83, 23, 91, 60], ⟨279, true, (42027/250000)⟩⟩, ⟨.polynomial 61, [6, 106, 91, 113, 49, 40, 68], ⟨46, true, (9807/50000)⟩⟩, ⟨.polynomial 15, [52, 103, 95, 14, 112, 104, 74], ⟨16, true, (171317/1000000)⟩⟩, ⟨.polynomial 16, [86, 52, 50, 103, 94, 20, 69], ⟨378, true, (73223/500000)⟩⟩, ⟨.polynomial 17, [101, 116, 26, 108, 28, 105, 84], ⟨256, true, (130829/1000000)⟩⟩, ⟨.polynomial 18, [56, 105, 102, 7, 27, 25, 84], ⟨247, true, (34409/200000)⟩⟩, ⟨.polynomial 62, [102, 104, 50, 109, 99, 54, 71], ⟨346, true, (146649/1000000)⟩⟩, ⟨.polynomial 20, [108, 13, 105, 103, 55, 100, 78], ⟨468, true, (166977/1000000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (166977/1000000)⟩, ⟨346, true, (146649/1000000)⟩, ⟨247, true, (34409/200000)⟩, ⟨256, true, (130829/1000000)⟩, ⟨378, true, (73223/500000)⟩, ⟨16, true, (171317/1000000)⟩, ⟨46, true, (9807/50000)⟩, ⟨279, true, (42027/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [21, 112, 31, 101, 8, 100, 73], ⟨369, true, (127971/1000000)⟩⟩, ⟨.polynomial 67, [59, 40, 34, 116, 115, 13, 85], ⟨157, true, (297/3125)⟩⟩, ⟨.polynomial 63, [58, 41, 11, 110, 33, 50, 79], ⟨578, true, (79723/500000)⟩⟩, ⟨.polynomial 68, [61, 47, 36, 116, 117, 103, 87], ⟨168, true, (191691/1000000)⟩⟩, ⟨.polynomial 24, [36, 53, 15, 103, 62, 43, 75], ⟨79, true, (161383/1000000)⟩⟩, ⟨.polynomial 69, [18, 96, 103, 12, 61, 44, 80], ⟨479, true, (24213/250000)⟩⟩, ⟨.polynomial 25, [16, 121, 114], ⟨25, true, (343003/1000000)⟩⟩, ⟨.polynomial 64, [125, 13, 8], ⟨34, true, (435789/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (435789/1000000)⟩, ⟨25, true, (343003/1000000)⟩, ⟨479, true, (24213/250000)⟩, ⟨79, true, (161383/1000000)⟩, ⟨168, true, (191691/1000000)⟩, ⟨578, true, (79723/500000)⟩, ⟨157, true, (297/3125)⟩, ⟨369, true, (127971/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨34, true, (435789/1000000)⟩, ⟨25, true, (343003/1000000)⟩, ⟨479, true, (24213/250000)⟩, ⟨79, true, (161383/1000000)⟩, ⟨168, true, (191691/1000000)⟩, ⟨578, true, (79723/500000)⟩, ⟨157, true, (297/3125)⟩, ⟨369, true, (127971/1000000)⟩, ⟨468, true, (166977/1000000)⟩, ⟨346, true, (146649/1000000)⟩, ⟨247, true, (34409/200000)⟩, ⟨256, true, (130829/1000000)⟩, ⟨378, true, (73223/500000)⟩, ⟨16, true, (171317/1000000)⟩, ⟨279, true, (42027/250000)⟩, ⟨129, true, (59181/500000)⟩, ⟨27, true, (157003/1000000)⟩, ⟨357, true, (165493/1000000)⟩, ⟨245, true, (24391/125000)⟩, ⟨356, true, (24017/125000)⟩, ⟨358, true, (31579/250000)⟩, ⟨269, true, (85467/500000)⟩, ⟨126, true, (76149/500000)⟩, ⟨189, true, (150749/500000)⟩, ⟨569, true, (168269/500000)⟩, ⟨148, true, (340209/1000000)⟩, ⟨14, true, (13757/40000)⟩, ⟨45, true, (301071/1000000)⟩, ⟨289, true, (714921/1000000)⟩, ⟨35, true, (359097/500000)⟩, ⟨139, true, (10017/50000)⟩, ⟨18, true, (265079/1000000)⟩, ⟨58, true, (455201/1000000)⟩, ⟨48, true, (261659/1000000)⟩, ⟨37, true, (173093/500000)⟩, ⟨579, true, (123377/1000000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 24, 25, 26, 29, 30, 31, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [87, 13, 70], ⟨13, true, (357317/1000000)⟩⟩, ⟨.polynomial 27, [82, 79, 10], ⟨234, true, (332649/1000000)⟩⟩, ⟨.polynomial 28, [83, 13, 21], ⟨235, true, (83193/200000)⟩⟩, ⟨.polynomial 29, [84, 24, 10], ⟨239, true, (78381/200000)⟩⟩, ⟨.polynomial 30, [82, 79, 12], ⟨248, true, (352977/1000000)⟩⟩, ⟨.polynomial 65, [15, 19, 7], ⟨249, true, (87401/200000)⟩⟩, ⟨.polynomial 33, [28, 81, 10], ⟨128, true, (436989/1000000)⟩⟩, ⟨.polynomial 34, [24, 75, 42], ⟨359, true, (38187/100000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (38187/100000)⟩, ⟨128, true, (436989/1000000)⟩, ⟨249, true, (87401/200000)⟩, ⟨248, true, (352977/1000000)⟩, ⟨239, true, (78381/200000)⟩, ⟨235, true, (83193/200000)⟩, ⟨234, true, (332649/1000000)⟩, ⟨13, true, (357317/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [20, 76, 69], ⟨389, true, (166223/500000)⟩⟩, ⟨.polynomial 37, [43, 64], ⟨78, true, (186789/1000000)⟩⟩, ⟨.polynomial 38, [2, 48], ⟨589, true, (153611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [71, 88, 95, 27, 11, 9, 85], ⟨347, true, (204723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 89, 96, 28, 41, 9], ⟨357, true, (165579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 90, 97, 29, 46, 8, 80], ⟨478, true, (155577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 89, 96, 103, 41, 32, 81], ⟨456, true, (77041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 90, 97, 104, 41, 94, 40], ⟨146, true, (391261/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (391261/1000000)⟩, ⟨456, true, (77041/500000)⟩, ⟨478, true, (155577/1000000)⟩, ⟨357, true, (165579/1000000)⟩, ⟨347, true, (204723/1000000)⟩, ⟨589, true, (153611/1000000)⟩, ⟨78, true, (186789/1000000)⟩, ⟨389, true, (166223/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [72, 86, 29, 103, 48, 36, 80], ⟨568, true, (20647/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [72, 86, 99, 104, 100, 47, 40], ⟨169, true, (155359/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [71, 20, 21, 103, 107, 96, 39], ⟨267, true, (101861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 24, 9, 103, 102, 82, 42], ⟨179, true, (115739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 81, 23, 10, 47, 87, 86], ⟨457, true, (1153/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 30, 99, 102, 22, 50, 48], ⟨56, true, (37049/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 31, 100, 103, 99, 9, 1], ⟨567, true, (106629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 93, 45, 104, 37, 91, 3], ⟨679, true, (53481/500000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (53481/500000)⟩, ⟨567, true, (106629/1000000)⟩, ⟨56, true, (37049/100000)⟩, ⟨457, true, (1153/10000)⟩, ⟨179, true, (115739/1000000)⟩, ⟨267, true, (101861/1000000)⟩, ⟨169, true, (155359/1000000)⟩, ⟨568, true, (20647/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 94, 46, 105, 52, 15, 47], ⟨689, true, (367723/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [73, 33, 100, 103, 104, 18], ⟨126, true, (30877/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [74, 34, 101, 104, 20, 54], ⟨269, true, (172201/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [73, 33, 103, 104, 105, 12, 11], ⟨467, true, (18057/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 30, 96, 16, 98, 12, 10], ⟨167, true, (17873/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [67, 90, 97, 41, 28, 60, 112], ⟨17, true, (15937/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [68, 91, 98, 42, 26, 58], ⟨279, true, (33667/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [67, 2, 3, 96, 97, 94, 55], ⟨579, true, (24897/200000)⟩⟩]
def state27 : List Endpoint := [⟨579, true, (24897/200000)⟩, ⟨279, true, (33667/200000)⟩, ⟨17, true, (15937/100000)⟩, ⟨167, true, (17873/125000)⟩, ⟨467, true, (18057/125000)⟩, ⟨269, true, (172201/1000000)⟩, ⟨126, true, (30877/200000)⟩, ⟨689, true, (367723/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨579, true, (24897/200000)⟩, ⟨279, true, (33667/200000)⟩, ⟨17, true, (15937/100000)⟩, ⟨269, true, (172201/1000000)⟩, ⟨126, true, (30877/200000)⟩, ⟨689, true, (367723/1000000)⟩, ⟨679, true, (53481/500000)⟩, ⟨567, true, (106629/1000000)⟩, ⟨56, true, (37049/100000)⟩, ⟨457, true, (1153/10000)⟩, ⟨179, true, (115739/1000000)⟩, ⟨267, true, (101861/1000000)⟩, ⟨568, true, (20647/100000)⟩, ⟨146, true, (391261/1000000)⟩, ⟨478, true, (155577/1000000)⟩, ⟨589, true, (153611/1000000)⟩, ⟨389, true, (166223/500000)⟩, ⟨248, true, (352977/1000000)⟩, ⟨235, true, (83193/200000)⟩, ⟨13, true, (357317/1000000)⟩, ⟨34, true, (435789/1000000)⟩, ⟨25, true, (343003/1000000)⟩, ⟨479, true, (24213/250000)⟩, ⟨168, true, (191691/1000000)⟩, ⟨578, true, (79723/500000)⟩, ⟨157, true, (297/3125)⟩, ⟨369, true, (127971/1000000)⟩, ⟨247, true, (34409/200000)⟩, ⟨256, true, (130829/1000000)⟩, ⟨129, true, (59181/500000)⟩, ⟨356, true, (24017/125000)⟩, ⟨189, true, (150749/500000)⟩, ⟨35, true, (359097/500000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨139, false, (314277313119/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 23, 27, 29, 31, 32, 33, 34, 36, 37, 38, 39, 42, 43, 47, 51, 55, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 59, 24, 25, 32, 19, 83], ⟨37, true, (347323/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 60, 25, 26, 31, 68, 67], ⟨367, true, (104811/1000000)⟩⟩, ⟨.polynomial 39, [19, 58], ⟨48, true, (131423/500000)⟩⟩, ⟨.polynomial 40, [35, 55], ⟨58, true, (57007/125000)⟩⟩, ⟨.polynomial 41, [23, 56], ⟨18, true, (266321/1000000)⟩⟩, ⟨.polynomial 42, [36, 40], ⟨139, true, (201821/1000000)⟩⟩, ⟨.polynomial 43, [4, 13], ⟨35, true, (71829/100000)⟩⟩, ⟨.polynomial 44, [18, 13], ⟨289, true, (715673/1000000)⟩⟩]
def state28 : List Endpoint := [⟨289, true, (715673/1000000)⟩, ⟨35, true, (71829/100000)⟩, ⟨139, true, (201821/1000000)⟩, ⟨18, true, (266321/1000000)⟩, ⟨58, true, (57007/125000)⟩, ⟨48, true, (131423/500000)⟩, ⟨367, true, (104811/1000000)⟩, ⟨37, true, (347323/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [90, 89, 17], ⟨45, true, (3013/10000)⟩⟩, ⟨.polynomial 47, [91, 11, 71], ⟨14, true, (34537/100000)⟩⟩, ⟨.polynomial 48, [88, 21, 8], ⟨237, true, (37459/125000)⟩⟩, ⟨.polynomial 66, [89, 14, 37], ⟨239, true, (98293/250000)⟩⟩, ⟨.polynomial 50, [39, 13, 34], ⟨249, true, (27327/62500)⟩⟩, ⟨.polynomial 51, [41, 85, 25], ⟨258, true, (430299/1000000)⟩⟩, ⟨.polynomial 52, [18, 86, 37], ⟨128, true, (109769/250000)⟩⟩, ⟨.polynomial 55, [77, 29, 74], ⟨148, true, (341577/1000000)⟩⟩]
def state29 : List Endpoint := [⟨148, true, (341577/1000000)⟩, ⟨128, true, (109769/250000)⟩, ⟨258, true, (430299/1000000)⟩, ⟨249, true, (27327/62500)⟩, ⟨239, true, (98293/250000)⟩, ⟨237, true, (37459/125000)⟩, ⟨14, true, (34537/100000)⟩, ⟨45, true, (3013/10000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [23, 16, 22], ⟨569, true, (84519/250000)⟩⟩, ⟨.polynomial 58, [76, 27, 75], ⟨189, true, (301739/1000000)⟩⟩, ⟨.polynomial 0, [105, 35, 103, 94, 58], ⟨24, true, (241359/1000000)⟩⟩, ⟨.polynomial 1, [106, 11, 104, 48, 59], ⟨29, true, (120751/1000000)⟩⟩, ⟨.polynomial 2, [96, 92, 95, 5, 65], ⟨126, true, (154697/1000000)⟩⟩, ⟨.polynomial 3, [96, 13, 8, 93, 66], ⟨269, true, (43087/250000)⟩⟩, ⟨.polynomial 4, [15, 91, 105, 93, 77], ⟨358, true, (126327/1000000)⟩⟩, ⟨.polynomial 6, [16, 90, 107, 91, 76], ⟨356, true, (192149/1000000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (192149/1000000)⟩, ⟨358, true, (126327/1000000)⟩, ⟨269, true, (43087/250000)⟩, ⟨126, true, (154697/1000000)⟩, ⟨29, true, (120751/1000000)⟩, ⟨24, true, (241359/1000000)⟩, ⟨189, true, (301739/1000000)⟩, ⟨569, true, (84519/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [43, 1, 107, 92, 78], ⟨138, true, (251761/1000000)⟩⟩, ⟨.polynomial 59, [46, 96, 16, 43, 79], ⟨245, true, (6117/31250)⟩⟩, ⟨.polynomial 8, [19, 100, 107, 44, 83], ⟨357, true, (165593/1000000)⟩⟩, ⟨.polynomial 9, [46, 87, 107, 95, 63], ⟨15, true, (144993/1000000)⟩⟩, ⟨.polynomial 11, [27, 102, 109, 17, 65], ⟨27, true, (157381/1000000)⟩⟩, ⟨.polynomial 60, [46, 44, 21, 93, 71], ⟨489, true, (75827/500000)⟩⟩, ⟨.polynomial 12, [10, 12, 110, 22, 78], ⟨129, true, (23739/200000)⟩⟩, ⟨.polynomial 13, [19, 89, 23, 96, 66], ⟨279, true, (84321/500000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (84321/500000)⟩, ⟨129, true, (23739/200000)⟩, ⟨489, true, (75827/500000)⟩, ⟨27, true, (157381/1000000)⟩, ⟨15, true, (144993/1000000)⟩, ⟨357, true, (165593/1000000)⟩, ⟨245, true, (6117/31250)⟩, ⟨138, true, (251761/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [6, 111, 96, 118, 49, 40, 74], ⟨46, true, (197923/1000000)⟩⟩, ⟨.polynomial 15, [52, 108, 100, 14, 117, 109, 80], ⟨16, true, (85791/500000)⟩⟩, ⟨.polynomial 16, [92, 52, 50, 108, 99, 20, 75], ⟨378, true, (147193/1000000)⟩⟩, ⟨.polynomial 17, [106, 121, 26, 113, 28, 110, 90], ⟨256, true, (65433/500000)⟩⟩, ⟨.polynomial 18, [56, 110, 107, 7, 27, 25, 90], ⟨247, true, (3483/20000)⟩⟩, ⟨.polynomial 62, [107, 109, 50, 114, 104, 54, 77], ⟨346, true, (147901/1000000)⟩⟩, ⟨.polynomial 20, [113, 13, 110, 108, 55, 105, 84], ⟨468, true, (167239/1000000)⟩⟩, ⟨.polynomial 22, [21, 117, 31, 106, 8, 105, 79], ⟨369, true, (128121/1000000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (128121/1000000)⟩, ⟨468, true, (167239/1000000)⟩, ⟨346, true, (147901/1000000)⟩, ⟨247, true, (3483/20000)⟩, ⟨256, true, (65433/500000)⟩, ⟨378, true, (147193/1000000)⟩, ⟨16, true, (85791/500000)⟩, ⟨46, true, (197923/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨369, true, (128121/1000000)⟩, ⟨468, true, (167239/1000000)⟩, ⟨346, true, (147901/1000000)⟩, ⟨247, true, (3483/20000)⟩, ⟨256, true, (65433/500000)⟩, ⟨378, true, (147193/1000000)⟩, ⟨16, true, (85791/500000)⟩, ⟨46, true, (197923/1000000)⟩, ⟨279, true, (84321/500000)⟩, ⟨129, true, (23739/200000)⟩, ⟨489, true, (75827/500000)⟩, ⟨27, true, (157381/1000000)⟩, ⟨15, true, (144993/1000000)⟩, ⟨357, true, (165593/1000000)⟩, ⟨245, true, (6117/31250)⟩, ⟨356, true, (192149/1000000)⟩, ⟨358, true, (126327/1000000)⟩, ⟨269, true, (43087/250000)⟩, ⟨126, true, (154697/1000000)⟩, ⟨189, true, (301739/1000000)⟩, ⟨569, true, (84519/250000)⟩, ⟨148, true, (341577/1000000)⟩, ⟨14, true, (34537/100000)⟩, ⟨45, true, (3013/10000)⟩, ⟨289, true, (715673/1000000)⟩, ⟨35, true, (71829/100000)⟩, ⟨139, true, (201821/1000000)⟩, ⟨18, true, (266321/1000000)⟩, ⟨58, true, (57007/125000)⟩, ⟨48, true, (131423/500000)⟩, ⟨37, true, (347323/1000000)⟩, ⟨579, true, (24897/200000)⟩, ⟨689, true, (367723/1000000)⟩, ⟨457, true, (1153/10000)⟩, ⟨179, true, (115739/1000000)⟩, ⟨248, true, (352977/1000000)⟩, ⟨13, true, (357317/1000000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 45, 49, 50, 57, 59, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [36, 31, 26, 84, 83, 13, 54], ⟨157, true, (95953/1000000)⟩⟩, ⟨.polynomial 63, [36, 32, 11, 78, 25, 34, 48], ⟨578, true, (160561/1000000)⟩⟩, ⟨.polynomial 68, [38, 34, 28, 84, 85, 71, 56], ⟨168, true, (193751/1000000)⟩⟩, ⟨.polynomial 24, [28, 37, 15, 71, 39, 34, 44], ⟨79, true, (162313/1000000)⟩⟩, ⟨.polynomial 69, [18, 65, 71, 12, 39, 35, 49], ⟨479, true, (24431/250000)⟩⟩, ⟨.polynomial 25, [16, 89, 82], ⟨25, true, (343381/1000000)⟩⟩, ⟨.polynomial 64, [93, 13, 8], ⟨34, true, (54853/125000)⟩⟩, ⟨.polynomial 26, [94, 13, 77], ⟨13, true, (178791/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (178791/500000)⟩, ⟨34, true, (54853/125000)⟩, ⟨25, true, (343381/1000000)⟩, ⟨479, true, (24431/250000)⟩, ⟨79, true, (162313/1000000)⟩, ⟨168, true, (193751/1000000)⟩, ⟨578, true, (160561/1000000)⟩, ⟨157, true, (95953/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [89, 86, 10], ⟨234, true, (333901/1000000)⟩⟩, ⟨.polynomial 28, [90, 13, 24], ⟨235, true, (83203/200000)⟩⟩, ⟨.polynomial 29, [91, 27, 10], ⟨239, true, (393469/1000000)⟩⟩, ⟨.polynomial 30, [89, 86, 12], ⟨248, true, (353239/1000000)⟩⟩, ⟨.polynomial 65, [15, 20, 7], ⟨249, true, (110129/250000)⟩⟩, ⟨.polynomial 32, [90, 21, 44], ⟨259, true, (386127/1000000)⟩⟩, ⟨.polynomial 33, [32, 89, 11], ⟨128, true, (55181/125000)⟩⟩, ⟨.polynomial 34, [28, 83, 46], ⟨359, true, (191539/500000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (191539/500000)⟩, ⟨128, true, (55181/125000)⟩, ⟨259, true, (386127/1000000)⟩, ⟨249, true, (110129/250000)⟩, ⟨248, true, (353239/1000000)⟩, ⟨239, true, (393469/1000000)⟩, ⟨235, true, (83203/200000)⟩, ⟨234, true, (333901/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 35, [21, 84, 77], ⟨389, true, (333193/1000000)⟩⟩, ⟨.polynomial 70, [3, 77], ⟨59, true, (145687/1000000)⟩⟩, ⟨.polynomial 37, [48, 73], ⟨78, true, (187403/1000000)⟩⟩, ⟨.polynomial 38, [3, 58], ⟨589, true, (154097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [80, 97, 104, 31, 13, 11, 94], ⟨347, true, (205349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 98, 105, 32, 46, 11], ⟨357, true, (207/1250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 99, 106, 33, 51, 10, 89], ⟨478, true, (155789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 98, 105, 112, 46, 37, 90], ⟨456, true, (154249/1000000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (154249/1000000)⟩, ⟨478, true, (155789/1000000)⟩, ⟨357, true, (207/1250)⟩, ⟨347, true, (205349/1000000)⟩, ⟨589, true, (154097/1000000)⟩, ⟨78, true, (187403/1000000)⟩, ⟨59, true, (145687/1000000)⟩, ⟨389, true, (333193/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 99, 106, 113, 46, 103, 45], ⟨146, true, (3139/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 95, 31, 112, 53, 41, 89], ⟨568, true, (206601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 95, 108, 113, 109, 52, 45], ⟨169, true, (155699/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [80, 22, 23, 112, 116, 105, 44], ⟨267, true, (51011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 26, 9, 112, 111, 91, 47], ⟨179, true, (57883/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [80, 90, 25, 10, 52, 96, 95], ⟨457, true, (4613/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [80, 32, 108, 111, 24, 55, 53], ⟨56, true, (74163/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [81, 33, 109, 112, 108, 9, 1], ⟨567, true, (26659/250000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (26659/250000)⟩, ⟨56, true, (74163/200000)⟩, ⟨457, true, (4613/40000)⟩, ⟨179, true, (57883/500000)⟩, ⟨267, true, (51011/500000)⟩, ⟨169, true, (155699/1000000)⟩, ⟨568, true, (206601/1000000)⟩, ⟨146, true, (3139/8000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 102, 50, 113, 40, 100, 3], ⟨679, true, (53521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 103, 51, 114, 57, 16, 52], ⟨689, true, (368271/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [82, 35, 109, 112, 113, 19], ⟨126, true, (155051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [83, 36, 110, 113, 22, 59], ⟨269, true, (172839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [82, 35, 112, 113, 114, 12, 11], ⟨467, true, (144631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [79, 32, 105, 16, 107, 12, 10], ⟨167, true, (143247/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [77, 99, 106, 43, 30, 65, 121], ⟨17, true, (159599/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [78, 100, 107, 44, 28, 63], ⟨279, true, (168687/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (168687/1000000)⟩, ⟨17, true, (159599/1000000)⟩, ⟨167, true, (143247/1000000)⟩, ⟨467, true, (144631/1000000)⟩, ⟨269, true, (172839/1000000)⟩, ⟨126, true, (155051/1000000)⟩, ⟨689, true, (368271/1000000)⟩, ⟨679, true, (53521/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨279, true, (168687/1000000)⟩, ⟨17, true, (159599/1000000)⟩, ⟨167, true, (143247/1000000)⟩, ⟨467, true, (144631/1000000)⟩, ⟨269, true, (172839/1000000)⟩, ⟨126, true, (155051/1000000)⟩, ⟨689, true, (368271/1000000)⟩, ⟨679, true, (53521/500000)⟩, ⟨567, true, (26659/250000)⟩, ⟨56, true, (74163/200000)⟩, ⟨457, true, (4613/40000)⟩, ⟨179, true, (57883/500000)⟩, ⟨267, true, (51011/500000)⟩, ⟨568, true, (206601/1000000)⟩, ⟨146, true, (3139/8000)⟩, ⟨478, true, (155789/1000000)⟩, ⟨589, true, (154097/1000000)⟩, ⟨59, true, (145687/1000000)⟩, ⟨389, true, (333193/1000000)⟩, ⟨248, true, (353239/1000000)⟩, ⟨235, true, (83203/200000)⟩, ⟨13, true, (178791/500000)⟩, ⟨34, true, (54853/125000)⟩, ⟨25, true, (343381/1000000)⟩, ⟨479, true, (24431/250000)⟩, ⟨168, true, (193751/1000000)⟩, ⟨578, true, (160561/1000000)⟩, ⟨157, true, (95953/1000000)⟩, ⟨369, true, (128121/1000000)⟩, ⟨247, true, (3483/20000)⟩, ⟨256, true, (65433/500000)⟩, ⟨129, true, (23739/200000)⟩, ⟨356, true, (192149/1000000)⟩, ⟨358, true, (126327/1000000)⟩, ⟨189, true, (301739/1000000)⟩, ⟨569, true, (84519/250000)⟩, ⟨35, true, (71829/100000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 20, 22, 23, 28, 30, 32, 33, 34, 35, 37, 38, 39, 40, 43, 44, 49, 55, 56, 59, 60, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 2, 3, 65, 66, 63, 35], ⟨579, true, (31171/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 63, 27, 28, 37, 22, 87], ⟨37, true, (347501/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 64, 28, 29, 34, 72, 71], ⟨367, true, (26203/250000)⟩⟩, ⟨.polynomial 39, [22, 62], ⟨48, true, (263041/1000000)⟩⟩, ⟨.polynomial 40, [40, 59], ⟨58, true, (456117/1000000)⟩⟩, ⟨.polynomial 41, [26, 60], ⟨18, true, (266519/1000000)⟩⟩, ⟨.polynomial 42, [40, 45], ⟨139, true, (100991/500000)⟩⟩, ⟨.polynomial 43, [4, 15], ⟨35, true, (359149/500000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (359149/500000)⟩, ⟨139, true, (100991/500000)⟩, ⟨18, true, (266519/1000000)⟩, ⟨58, true, (456117/1000000)⟩, ⟨48, true, (263041/1000000)⟩, ⟨367, true, (26203/250000)⟩, ⟨37, true, (347501/1000000)⟩, ⟨579, true, (31171/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [20, 15], ⟨289, true, (357957/500000)⟩⟩, ⟨.polynomial 46, [94, 93, 19], ⟨45, true, (12053/40000)⟩⟩, ⟨.polynomial 47, [95, 11, 75], ⟨14, true, (345599/1000000)⟩⟩, ⟨.polynomial 48, [92, 23, 8], ⟨237, true, (149917/500000)⟩⟩, ⟨.polynomial 66, [93, 16, 40], ⟨239, true, (9849/25000)⟩⟩, ⟨.polynomial 50, [42, 13, 37], ⟨249, true, (440561/1000000)⟩⟩, ⟨.polynomial 51, [44, 89, 27], ⟨258, true, (430467/1000000)⟩⟩, ⟨.polynomial 52, [20, 90, 40], ⟨128, true, (220901/500000)⟩⟩]
def state39 : List Endpoint := [⟨128, true, (220901/500000)⟩, ⟨258, true, (430467/1000000)⟩, ⟨249, true, (440561/1000000)⟩, ⟨239, true, (9849/25000)⟩, ⟨237, true, (149917/500000)⟩, ⟨14, true, (345599/1000000)⟩, ⟨45, true, (12053/40000)⟩, ⟨289, true, (357957/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [81, 31, 78], ⟨148, true, (341789/1000000)⟩⟩, ⟨.polynomial 57, [25, 16, 24], ⟨569, true, (169181/500000)⟩⟩, ⟨.polynomial 58, [80, 29, 79], ⟨189, true, (150883/500000)⟩⟩, ⟨.polynomial 71, [11, 102, 40, 36, 73], ⟨15, true, (72527/500000)⟩⟩, ⟨.polynomial 0, [110, 39, 108, 99, 63], ⟨24, true, (60347/250000)⟩⟩, ⟨.polynomial 1, [111, 12, 109, 52, 64], ⟨29, true, (120891/1000000)⟩⟩, ⟨.polynomial 2, [101, 97, 100, 6, 70], ⟨126, true, (4847/31250)⟩⟩, ⟨.polynomial 3, [101, 14, 9, 98, 71], ⟨269, true, (172881/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, true, (172881/1000000)⟩, ⟨126, true, (4847/31250)⟩, ⟨29, true, (120891/1000000)⟩, ⟨24, true, (60347/250000)⟩, ⟨15, true, (72527/500000)⟩, ⟨189, true, (150883/500000)⟩, ⟨569, true, (169181/500000)⟩, ⟨148, true, (341789/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 6, [16, 94, 111, 95, 80], ⟨356, true, (192151/1000000)⟩⟩, ⟨.polynomial 7, [46, 58, 111, 96, 82], ⟨138, true, (1259/5000)⟩⟩, ⟨.polynomial 59, [49, 100, 16, 46, 83], ⟨245, true, (19583/100000)⟩⟩, ⟨.polynomial 8, [19, 104, 111, 47, 87], ⟨357, true, (165601/1000000)⟩⟩, ⟨.polynomial 11, [26, 105, 112, 16, 68], ⟨27, true, (19683/125000)⟩⟩, ⟨.polynomial 60, [48, 45, 20, 96, 74], ⟨489, true, (37987/250000)⟩⟩, ⟨.polynomial 12, [8, 11, 113, 21, 81], ⟨129, true, (118773/1000000)⟩⟩, ⟨.polynomial 13, [18, 92, 22, 99, 70], ⟨279, true, (84399/500000)⟩⟩]
def state41 : List Endpoint := [⟨279, true, (84399/500000)⟩, ⟨129, true, (118773/1000000)⟩, ⟨489, true, (37987/250000)⟩, ⟨27, true, (19683/125000)⟩, ⟨357, true, (165601/1000000)⟩, ⟨245, true, (19583/100000)⟩, ⟨138, true, (1259/5000)⟩, ⟨356, true, (192151/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 61, [5, 114, 99, 121, 51, 41, 77], ⟨46, true, (198199/1000000)⟩⟩, ⟨.polynomial 15, [54, 111, 103, 12, 120, 112, 83], ⟨16, true, (21453/125000)⟩⟩, ⟨.polynomial 16, [95, 54, 52, 111, 102, 19, 78], ⟨378, true, (73657/500000)⟩⟩, ⟨.polynomial 17, [109, 124, 25, 116, 27, 113, 93], ⟨256, true, (13087/100000)⟩⟩, ⟨.polynomial 18, [58, 113, 110, 7, 26, 24, 93], ⟨247, true, (21819/125000)⟩⟩, ⟨.polynomial 62, [110, 112, 51, 117, 107, 56, 80], ⟨346, true, (18507/125000)⟩⟩, ⟨.polynomial 20, [116, 12, 113, 111, 57, 108, 87], ⟨468, true, (83641/500000)⟩⟩, ⟨.polynomial 22, [20, 120, 30, 109, 8, 108, 82], ⟨369, true, (801/6250)⟩⟩]
def state42 : List Endpoint := [⟨369, true, (801/6250)⟩, ⟨468, true, (83641/500000)⟩, ⟨346, true, (18507/125000)⟩, ⟨247, true, (21819/125000)⟩, ⟨256, true, (13087/100000)⟩, ⟨378, true, (73657/500000)⟩, ⟨16, true, (21453/125000)⟩, ⟨46, true, (198199/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨369, true, (801/6250)⟩, ⟨468, true, (83641/500000)⟩, ⟨346, true, (18507/125000)⟩, ⟨247, true, (21819/125000)⟩, ⟨256, true, (13087/100000)⟩, ⟨378, true, (73657/500000)⟩, ⟨16, true, (21453/125000)⟩, ⟨46, true, (198199/1000000)⟩, ⟨279, true, (84399/500000)⟩, ⟨129, true, (118773/1000000)⟩, ⟨489, true, (37987/250000)⟩, ⟨27, true, (19683/125000)⟩, ⟨357, true, (165601/1000000)⟩, ⟨245, true, (19583/100000)⟩, ⟨356, true, (192151/1000000)⟩, ⟨269, true, (172881/1000000)⟩, ⟨126, true, (4847/31250)⟩, ⟨15, true, (72527/500000)⟩, ⟨189, true, (150883/500000)⟩, ⟨569, true, (169181/500000)⟩, ⟨148, true, (341789/1000000)⟩, ⟨14, true, (345599/1000000)⟩, ⟨45, true, (12053/40000)⟩, ⟨289, true, (357957/500000)⟩, ⟨35, true, (359149/500000)⟩, ⟨139, true, (100991/500000)⟩, ⟨18, true, (266519/1000000)⟩, ⟨58, true, (456117/1000000)⟩, ⟨48, true, (263041/1000000)⟩, ⟨37, true, (347501/1000000)⟩, ⟨579, true, (31171/250000)⟩, ⟨689, true, (368271/1000000)⟩, ⟨567, true, (26659/250000)⟩, ⟨457, true, (4613/40000)⟩, ⟨179, true, (57883/500000)⟩, ⟨248, true, (353239/1000000)⟩, ⟨13, true, (178791/500000)⟩, ⟨358, true, (126327/1000000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨58, false, (213175523697/250000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨13, false, (6490080791/10000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2787485393/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 46, 48, 50, 51, 59, 61, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [36, 30, 25, 85, 84, 12, 55], ⟨157, true, (96099/1000000)⟩⟩, ⟨.polynomial 63, [36, 31, 11, 79, 24, 34, 49], ⟨578, true, (80381/500000)⟩⟩, ⟨.polynomial 68, [38, 33, 27, 85, 86, 72, 57], ⟨168, true, (12133/62500)⟩⟩, ⟨.polynomial 24, [27, 37, 20, 72, 39, 33, 45], ⟨79, true, (162463/1000000)⟩⟩, ⟨.polynomial 69, [17, 66, 72, 12, 39, 34, 50], ⟨479, true, (97881/1000000)⟩⟩, ⟨.polynomial 25, [16, 90, 83], ⟨25, true, (42933/125000)⟩⟩, ⟨.polynomial 64, [94, 13, 8], ⟨34, true, (87851/200000)⟩⟩, ⟨.polynomial 26, [95, 13, 78], ⟨13, true, (44703/125000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (44703/125000)⟩, ⟨34, true, (87851/200000)⟩, ⟨25, true, (42933/125000)⟩, ⟨479, true, (97881/1000000)⟩, ⟨79, true, (162463/1000000)⟩, ⟨168, true, (12133/62500)⟩, ⟨578, true, (80381/500000)⟩, ⟨157, true, (96099/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [90, 87, 10], ⟨234, true, (41757/125000)⟩⟩, ⟨.polynomial 28, [91, 13, 23], ⟨235, true, (416021/1000000)⟩⟩, ⟨.polynomial 29, [92, 25, 10], ⟨239, true, (394041/1000000)⟩⟩, ⟨.polynomial 30, [90, 87, 12], ⟨248, true, (176641/500000)⟩⟩, ⟨.polynomial 65, [15, 20, 7], ⟨249, true, (441231/1000000)⟩⟩, ⟨.polynomial 32, [91, 21, 43], ⟨259, true, (193241/500000)⟩⟩, ⟨.polynomial 33, [30, 90, 11], ⟨128, true, (55279/125000)⟩⟩, ⟨.polynomial 34, [27, 84, 45], ⟨359, true, (76657/200000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (76657/200000)⟩, ⟨128, true, (55279/125000)⟩, ⟨259, true, (193241/500000)⟩, ⟨249, true, (441231/1000000)⟩, ⟨248, true, (176641/500000)⟩, ⟨239, true, (394041/1000000)⟩, ⟨235, true, (416021/1000000)⟩, ⟨234, true, (41757/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [21, 85, 78], ⟨389, true, (166657/500000)⟩⟩, ⟨.polynomial 70, [3, 78], ⟨59, true, (145821/1000000)⟩⟩, ⟨.polynomial 37, [47, 74], ⟨78, true, (187499/1000000)⟩⟩, ⟨.polynomial 38, [3, 59], ⟨589, true, (7709/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [81, 98, 105, 31, 13, 11, 95], ⟨347, true, (41087/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 99, 106, 32, 45, 11], ⟨357, true, (82801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 100, 107, 33, 50, 10, 90], ⟨478, true, (9739/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 99, 106, 113, 45, 36, 91], ⟨456, true, (15427/100000)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (15427/100000)⟩, ⟨478, true, (9739/62500)⟩, ⟨357, true, (82801/500000)⟩, ⟨347, true, (41087/200000)⟩, ⟨589, true, (7709/50000)⟩, ⟨78, true, (187499/1000000)⟩, ⟨59, true, (145821/1000000)⟩, ⟨389, true, (166657/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 100, 107, 114, 45, 104, 44], ⟨146, true, (98137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [82, 96, 31, 113, 52, 62, 90], ⟨568, true, (206609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [82, 96, 109, 114, 110, 51, 44], ⟨169, true, (19467/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [81, 22, 23, 113, 117, 106, 42], ⟨267, true, (102083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 26, 9, 113, 112, 92, 46], ⟨179, true, (115769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [81, 91, 25, 10, 51, 97, 96], ⟨457, true, (1802/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [81, 32, 109, 112, 24, 54, 52], ⟨56, true, (370861/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 102, 47, 113, 39, 100, 2], ⟨679, true, (21413/200000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (21413/200000)⟩, ⟨56, true, (370861/1000000)⟩, ⟨457, true, (1802/15625)⟩, ⟨179, true, (115769/1000000)⟩, ⟨267, true, (102083/1000000)⟩, ⟨169, true, (19467/125000)⟩, ⟨568, true, (206609/1000000)⟩, ⟨146, true, (98137/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨679, true, (21413/200000)⟩, ⟨56, true, (370861/1000000)⟩, ⟨457, true, (1802/15625)⟩, ⟨179, true, (115769/1000000)⟩, ⟨267, true, (102083/1000000)⟩, ⟨169, true, (19467/125000)⟩, ⟨568, true, (206609/1000000)⟩, ⟨146, true, (98137/250000)⟩, ⟨456, true, (15427/100000)⟩, ⟨478, true, (9739/62500)⟩, ⟨357, true, (82801/500000)⟩, ⟨347, true, (41087/200000)⟩, ⟨589, true, (7709/50000)⟩, ⟨59, true, (145821/1000000)⟩, ⟨389, true, (166657/500000)⟩, ⟨128, true, (55279/125000)⟩, ⟨249, true, (441231/1000000)⟩, ⟨248, true, (176641/500000)⟩, ⟨239, true, (394041/1000000)⟩, ⟨235, true, (416021/1000000)⟩, ⟨13, true, (44703/125000)⟩, ⟨34, true, (87851/200000)⟩, ⟨25, true, (42933/125000)⟩, ⟨479, true, (97881/1000000)⟩, ⟨168, true, (12133/62500)⟩, ⟨578, true, (80381/500000)⟩, ⟨157, true, (96099/1000000)⟩, ⟨369, true, (801/6250)⟩, ⟨468, true, (83641/500000)⟩, ⟨247, true, (21819/125000)⟩, ⟨256, true, (13087/100000)⟩, ⟨378, true, (73657/500000)⟩, ⟨129, true, (118773/1000000)⟩, ⟨356, true, (192151/1000000)⟩, ⟨126, true, (4847/31250)⟩, ⟨189, true, (150883/500000)⟩, ⟨569, true, (169181/500000)⟩, ⟨289, true, (357957/500000)⟩, ⟨35, true, (359149/500000)⟩, ⟨18, true, (266519/1000000)⟩, ⟨567, true, (26659/250000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 41, 46, 48, 50, 51, 55, 56, 58, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [53, 71, 34, 82, 37, 14, 35], ⟨689, true, (36837/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [53, 29, 77, 80, 81, 16], ⟨126, true, (4849/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [54, 30, 78, 81, 18, 39], ⟨269, true, (172981/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [53, 29, 80, 81, 82, 11, 10], ⟨467, true, (9041/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 27, 73, 15, 75, 11, 9], ⟨167, true, (143283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [48, 68, 74, 36, 25, 44, 89], ⟨17, true, (39909/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [49, 69, 75, 37, 24, 43], ⟨279, true, (168811/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 2, 3, 73, 74, 72, 43], ⟨579, true, (124721/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (124721/1000000)⟩, ⟨279, true, (168811/1000000)⟩, ⟨17, true, (39909/250000)⟩, ⟨167, true, (143283/1000000)⟩, ⟨467, true, (9041/62500)⟩, ⟨269, true, (172981/1000000)⟩, ⟨126, true, (4849/31250)⟩, ⟨689, true, (36837/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 72, 33, 34, 46, 28, 95], ⟨37, true, (347531/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 73, 34, 35, 42, 80, 79], ⟨367, true, (104813/1000000)⟩⟩, ⟨.polynomial 39, [27, 71], ⟨48, true, (263073/1000000)⟩⟩, ⟨.polynomial 41, [31, 69], ⟨18, true, (5331/20000)⟩⟩, ⟨.polynomial 42, [47, 55], ⟨139, true, (101/500)⟩⟩, ⟨.polynomial 43, [3, 53], ⟨35, true, (718299/1000000)⟩⟩, ⟨.polynomial 44, [18, 14], ⟨289, true, (357999/500000)⟩⟩, ⟨.polynomial 46, [101, 100, 17], ⟨45, true, (18833/62500)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (18833/62500)⟩, ⟨289, true, (357999/500000)⟩, ⟨35, true, (718299/1000000)⟩, ⟨139, true, (101/500)⟩, ⟨18, true, (5331/20000)⟩, ⟨48, true, (263073/1000000)⟩, ⟨367, true, (104813/1000000)⟩, ⟨37, true, (347531/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [102, 10, 82], ⟨14, true, (86409/250000)⟩⟩, ⟨.polynomial 48, [99, 21, 7], ⟨237, true, (37487/125000)⟩⟩, ⟨.polynomial 66, [100, 15, 45], ⟨239, true, (394141/1000000)⟩⟩, ⟨.polynomial 50, [48, 12, 42], ⟨249, true, (110311/250000)⟩⟩, ⟨.polynomial 51, [50, 96, 26], ⟨258, true, (430479/1000000)⟩⟩, ⟨.polynomial 52, [19, 97, 45], ⟨128, true, (55287/125000)⟩⟩, ⟨.polynomial 55, [88, 31, 86], ⟨148, true, (5341/15625)⟩⟩, ⟨.polynomial 57, [63, 15, 23], ⟨569, true, (169211/500000)⟩⟩]
def state49 : List Endpoint := [⟨569, true, (169211/500000)⟩, ⟨148, true, (5341/15625)⟩, ⟨128, true, (55287/125000)⟩, ⟨258, true, (430479/1000000)⟩, ⟨249, true, (110311/250000)⟩, ⟨239, true, (394141/1000000)⟩, ⟨237, true, (37487/125000)⟩, ⟨14, true, (86409/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨569, true, (169211/500000)⟩, ⟨148, true, (5341/15625)⟩, ⟨128, true, (55287/125000)⟩, ⟨258, true, (430479/1000000)⟩, ⟨249, true, (110311/250000)⟩, ⟨239, true, (394141/1000000)⟩, ⟨237, true, (37487/125000)⟩, ⟨14, true, (86409/250000)⟩, ⟨45, true, (18833/62500)⟩, ⟨289, true, (357999/500000)⟩, ⟨35, true, (718299/1000000)⟩, ⟨139, true, (101/500)⟩, ⟨18, true, (5331/20000)⟩, ⟨48, true, (263073/1000000)⟩, ⟨367, true, (104813/1000000)⟩, ⟨37, true, (347531/1000000)⟩, ⟨579, true, (124721/1000000)⟩, ⟨689, true, (36837/100000)⟩, ⟨56, true, (370861/1000000)⟩, ⟨457, true, (1802/15625)⟩, ⟨179, true, (115769/1000000)⟩, ⟨146, true, (98137/250000)⟩, ⟨357, true, (82801/500000)⟩, ⟨589, true, (7709/50000)⟩, ⟨59, true, (145821/1000000)⟩, ⟨389, true, (166657/500000)⟩, ⟨248, true, (176641/500000)⟩, ⟨235, true, (416021/1000000)⟩, ⟨13, true, (44703/125000)⟩, ⟨34, true, (87851/200000)⟩, ⟨25, true, (42933/125000)⟩, ⟨129, true, (118773/1000000)⟩, ⟨567, true, (26659/250000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨259, false, (372367/500000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨249, false, (437717/500000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨34, false, (4087257857/5000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 25, 26, 27, 31, 34, 36, 37, 38, 41, 43, 44, 45, 46, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 58, [56, 20, 55], ⟨189, true, (301769/1000000)⟩⟩, ⟨.polynomial 71, [11, 77, 29, 25, 50], ⟨15, true, (145121/1000000)⟩⟩, ⟨.polynomial 0, [85, 28, 83, 74, 41], ⟨24, true, (241393/1000000)⟩⟩, ⟨.polynomial 1, [86, 12, 84, 34, 42], ⟨29, true, (120927/1000000)⟩⟩, ⟨.polynomial 2, [76, 72, 75, 6, 48], ⟨126, true, (77589/500000)⟩⟩, ⟨.polynomial 3, [76, 14, 9, 73, 49], ⟨269, true, (43249/250000)⟩⟩, ⟨.polynomial 4, [16, 71, 85, 73, 58], ⟨358, true, (15791/125000)⟩⟩, ⟨.polynomial 7, [35, 0, 86, 71, 58], ⟨138, true, (125903/500000)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (125903/500000)⟩, ⟨358, true, (15791/125000)⟩, ⟨269, true, (43249/250000)⟩, ⟨126, true, (77589/500000)⟩, ⟨29, true, (120927/1000000)⟩, ⟨24, true, (241393/1000000)⟩, ⟨15, true, (145121/1000000)⟩, ⟨189, true, (301769/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [38, 75, 16, 35, 59], ⟨245, true, (97923/500000)⟩⟩, ⟨.polynomial 11, [24, 79, 86, 15, 45], ⟨27, true, (78743/500000)⟩⟩, ⟨.polynomial 60, [36, 33, 19, 70, 51], ⟨489, true, (152003/1000000)⟩⟩, ⟨.polynomial 12, [7, 10, 87, 20, 58], ⟨129, true, (23759/200000)⟩⟩, ⟨.polynomial 13, [17, 67, 21, 73, 47], ⟨279, true, (168839/1000000)⟩⟩, ⟨.polynomial 61, [4, 88, 73, 95, 39, 31, 54], ⟨46, true, (198241/1000000)⟩⟩, ⟨.polynomial 15, [42, 85, 77, 11, 94, 86, 60], ⟨16, true, (171631/1000000)⟩⟩, ⟨.polynomial 16, [70, 42, 40, 85, 76, 18, 55], ⟨378, true, (147331/1000000)⟩⟩]
def state51 : List Endpoint := [⟨378, true, (147331/1000000)⟩, ⟨16, true, (171631/1000000)⟩, ⟨46, true, (198241/1000000)⟩, ⟨279, true, (168839/1000000)⟩, ⟨129, true, (23759/200000)⟩, ⟨489, true, (152003/1000000)⟩, ⟨27, true, (78743/500000)⟩, ⟨245, true, (97923/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [45, 86, 83, 6, 24, 22, 67], ⟨247, true, (5457/31250)⟩⟩, ⟨.polynomial 62, [83, 85, 38, 90, 80, 43, 56], ⟨346, true, (1851/12500)⟩⟩, ⟨.polynomial 20, [89, 10, 86, 84, 44, 81, 63], ⟨468, true, (167289/1000000)⟩⟩, ⟨.polynomial 22, [18, 93, 28, 82, 7, 81, 58], ⟨369, true, (32043/250000)⟩⟩, ⟨.polynomial 67, [48, 36, 31, 97, 96, 42, 69], ⟨157, true, (24031/250000)⟩⟩, ⟨.polynomial 63, [47, 37, 10, 91, 30, 40, 64], ⟨578, true, (160803/1000000)⟩⟩, ⟨.polynomial 68, [50, 39, 33, 97, 98, 84, 71], ⟨168, true, (12137/62500)⟩⟩, ⟨.polynomial 24, [33, 43, 21, 84, 51, 39, 60], ⟨79, true, (81247/500000)⟩⟩]
def state52 : List Endpoint := [⟨79, true, (81247/500000)⟩, ⟨168, true, (12137/62500)⟩, ⟨578, true, (160803/1000000)⟩, ⟨157, true, (24031/250000)⟩, ⟨369, true, (32043/250000)⟩, ⟨468, true, (167289/1000000)⟩, ⟨346, true, (1851/12500)⟩, ⟨247, true, (5457/31250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 69, [15, 79, 84, 11, 50, 40, 65], ⟨479, true, (97911/1000000)⟩⟩, ⟨.polynomial 25, [15, 102, 95], ⟨25, true, (171743/500000)⟩⟩, ⟨.polynomial 64, [106, 12, 8], ⟨34, true, (439321/1000000)⟩⟩, ⟨.polynomial 26, [107, 12, 90], ⟨13, true, (357631/1000000)⟩⟩, ⟨.polynomial 27, [102, 99, 10], ⟨234, true, (1044/3125)⟩⟩, ⟨.polynomial 29, [103, 23, 9], ⟨239, true, (49271/125000)⟩⟩, ⟨.polynomial 30, [101, 98, 11], ⟨248, true, (353289/1000000)⟩⟩, ⟨.polynomial 65, [14, 18, 6], ⟨249, true, (220687/500000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (220687/500000)⟩, ⟨248, true, (353289/1000000)⟩, ⟨239, true, (49271/125000)⟩, ⟨234, true, (1044/3125)⟩, ⟨13, true, (357631/1000000)⟩, ⟨34, true, (439321/1000000)⟩, ⟨25, true, (171743/500000)⟩, ⟨479, true, (97911/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 32, [102, 19, 48], ⟨259, true, (1208/3125)⟩⟩, ⟨.polynomial 33, [28, 101, 10], ⟨128, true, (44237/100000)⟩⟩, ⟨.polynomial 70, [1, 88], ⟨59, true, (2917/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [89, 105, 112, 25, 8, 6, 102], ⟨347, true, (25681/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 106, 113, 26, 49, 5, 96], ⟨478, true, (155829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 105, 112, 119, 45, 28, 97], ⟨456, true, (77137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 106, 113, 120, 45, 110, 39], ⟨146, true, (392577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [89, 101, 114, 119, 115, 50, 38], ⟨169, true, (7787/50000)⟩⟩]
def state54 : List Endpoint := [⟨169, true, (7787/50000)⟩, ⟨146, true, (392577/1000000)⟩, ⟨456, true, (77137/500000)⟩, ⟨478, true, (155829/1000000)⟩, ⟨347, true, (25681/125000)⟩, ⟨59, true, (2917/20000)⟩, ⟨128, true, (44237/100000)⟩, ⟨259, true, (1208/3125)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨169, true, (7787/50000)⟩, ⟨146, true, (392577/1000000)⟩, ⟨456, true, (77137/500000)⟩, ⟨478, true, (155829/1000000)⟩, ⟨347, true, (25681/125000)⟩, ⟨59, true, (2917/20000)⟩, ⟨128, true, (44237/100000)⟩, ⟨249, true, (220687/500000)⟩, ⟨248, true, (353289/1000000)⟩, ⟨239, true, (49271/125000)⟩, ⟨13, true, (357631/1000000)⟩, ⟨34, true, (439321/1000000)⟩, ⟨25, true, (171743/500000)⟩, ⟨479, true, (97911/1000000)⟩, ⟨79, true, (81247/500000)⟩, ⟨168, true, (12137/62500)⟩, ⟨578, true, (160803/1000000)⟩, ⟨157, true, (24031/250000)⟩, ⟨369, true, (32043/250000)⟩, ⟨468, true, (167289/1000000)⟩, ⟨346, true, (1851/12500)⟩, ⟨247, true, (5457/31250)⟩, ⟨378, true, (147331/1000000)⟩, ⟨279, true, (168839/1000000)⟩, ⟨129, true, (23759/200000)⟩, ⟨358, true, (15791/125000)⟩, ⟨269, true, (43249/250000)⟩, ⟨126, true, (77589/500000)⟩, ⟨189, true, (301769/1000000)⟩, ⟨569, true, (169211/500000)⟩, ⟨45, true, (18833/62500)⟩, ⟨289, true, (357999/500000)⟩, ⟨35, true, (718299/1000000)⟩, ⟨18, true, (5331/20000)⟩, ⟨367, true, (104813/1000000)⟩, ⟨179, true, (115769/1000000)⟩, ⟨357, true, (82801/500000)⟩, ⟨235, true, (416021/1000000)⟩, ⟨567, true, (26659/250000)⟩, ⟨146, false, (179837/250000)⟩, ⟨158, false, (7805818497/10000000000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 33, 34, 35, 39, 40, 48, 49, 50, 52, 54, 60, 62, 67, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [52, 13, 14, 81, 85, 74, 26], ⟨267, true, (6381/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 21, 75, 78, 13, 33, 31], ⟨56, true, (370869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 68, 29, 79, 25, 66, 37], ⟨679, true, (10707/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [51, 22, 74, 77, 78, 9], ⟨126, true, (155189/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [52, 23, 75, 78, 11, 35], ⟨269, true, (34603/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 22, 77, 78, 79, 7, 6], ⟨467, true, (144661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 19, 70, 10, 72, 7, 6], ⟨167, true, (17911/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [48, 65, 71, 29, 17, 40, 86], ⟨17, true, (79821/500000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (79821/500000)⟩, ⟨167, true, (17911/125000)⟩, ⟨467, true, (144661/1000000)⟩, ⟨269, true, (34603/200000)⟩, ⟨126, true, (155189/1000000)⟩, ⟨679, true, (10707/100000)⟩, ⟨56, true, (370869/1000000)⟩, ⟨267, true, (6381/62500)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [49, 66, 72, 30, 17, 39], ⟨279, true, (168843/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 2, 3, 70, 71, 69, 38], ⟨579, true, (124729/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 69, 26, 27, 42, 20, 92], ⟨37, true, (347537/1000000)⟩⟩, ⟨.polynomial 42, [39, 52], ⟨139, true, (101001/500000)⟩⟩, ⟨.polynomial 44, [11, 9], ⟨289, true, (44751/62500)⟩⟩, ⟨.polynomial 47, [94, 5, 74], ⟨14, true, (172821/500000)⟩⟩, ⟨.polynomial 48, [91, 13, 48], ⟨237, true, (299909/1000000)⟩⟩, ⟨.polynomial 66, [92, 10, 33], ⟨239, true, (394187/1000000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (394187/1000000)⟩, ⟨237, true, (299909/1000000)⟩, ⟨14, true, (172821/500000)⟩, ⟨289, true, (44751/62500)⟩, ⟨139, true, (101001/500000)⟩, ⟨37, true, (347537/1000000)⟩, ⟨579, true, (124729/1000000)⟩, ⟨279, true, (168843/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 50, [37, 7, 29], ⟨249, true, (220689/500000)⟩⟩, ⟨.polynomial 52, [13, 88, 32], ⟨128, true, (442381/1000000)⟩⟩, ⟨.polynomial 55, [79, 21, 77], ⟨148, true, (341829/1000000)⟩⟩, ⟨.polynomial 57, [57, 9, 16], ⟨569, true, (67687/200000)⟩⟩, ⟨.polynomial 71, [52, 99, 30, 25, 73], ⟨15, true, (72567/500000)⟩⟩, ⟨.polynomial 0, [107, 29, 105, 96, 66], ⟨24, true, (120697/500000)⟩⟩, ⟨.polynomial 1, [108, 9, 106, 46, 67], ⟨29, true, (15117/125000)⟩⟩, ⟨.polynomial 2, [98, 94, 97, 5, 71], ⟨126, true, (155191/1000000)⟩⟩]
def state57 : List Endpoint := [⟨126, true, (155191/1000000)⟩, ⟨29, true, (15117/125000)⟩, ⟨24, true, (120697/500000)⟩, ⟨15, true, (72567/500000)⟩, ⟨569, true, (67687/200000)⟩, ⟨148, true, (341829/1000000)⟩, ⟨128, true, (442381/1000000)⟩, ⟨249, true, (220689/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨126, true, (155191/1000000)⟩, ⟨29, true, (15117/125000)⟩, ⟨24, true, (120697/500000)⟩, ⟨15, true, (72567/500000)⟩, ⟨569, true, (67687/200000)⟩, ⟨148, true, (341829/1000000)⟩, ⟨249, true, (220689/500000)⟩, ⟨239, true, (394187/1000000)⟩, ⟨237, true, (299909/1000000)⟩, ⟨14, true, (172821/500000)⟩, ⟨289, true, (44751/62500)⟩, ⟨139, true, (101001/500000)⟩, ⟨37, true, (347537/1000000)⟩, ⟨579, true, (124729/1000000)⟩, ⟨56, true, (370869/1000000)⟩, ⟨146, true, (392577/1000000)⟩, ⟨248, true, (353289/1000000)⟩, ⟨13, true, (357631/1000000)⟩, ⟨34, true, (439321/1000000)⟩, ⟨25, true, (171743/500000)⟩, ⟨358, true, (15791/125000)⟩, ⟨189, true, (301769/1000000)⟩, ⟨45, true, (18833/62500)⟩, ⟨35, true, (718299/1000000)⟩, ⟨179, true, (115769/1000000)⟩, ⟨357, true, (82801/500000)⟩, ⟨235, true, (416021/1000000)⟩, ⟨567, true, (26659/250000)⟩, ⟨146, false, (179837/250000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨357, false, (191161/500000)⟩, ⟨135, false, (8693/10000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨128, false, (20616807401/25000000000)⟩, ⟨258, false, (79640645413/100000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨234, false, (3236986331/5000000000)⟩, ⟨89, false, (433852849191/500000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨39, false, (409833488667/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨35, false, (8693/10000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (155661/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5672668067/10000000000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 22, 25, 32, 34, 35, 36, 49, 52, 54, 56, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 3, [61, 10, 6, 58, 36], ⟨269, true, (173019/1000000)⟩⟩, ⟨.polynomial 7, [18, 21, 70, 55, 44], ⟨138, true, (251807/1000000)⟩⟩, ⟨.polynomial 59, [21, 59, 24, 28, 45], ⟨245, true, (195849/1000000)⟩⟩, ⟨.polynomial 11, [15, 63, 70, 11, 33], ⟨27, true, (157491/1000000)⟩⟩, ⟨.polynomial 12, [5, 25, 70, 14, 43], ⟨129, true, (297/2500)⟩⟩, ⟨.polynomial 13, [12, 51, 15, 56, 34], ⟨279, true, (10553/62500)⟩⟩, ⟨.polynomial 61, [3, 71, 56, 78, 22, 20, 40], ⟨46, true, (198249/1000000)⟩⟩, ⟨.polynomial 15, [24, 68, 60, 9, 77, 69, 45], ⟨16, true, (10727/62500)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (10727/62500)⟩, ⟨46, true, (198249/1000000)⟩, ⟨279, true, (10553/62500)⟩, ⟨129, true, (297/2500)⟩, ⟨27, true, (157491/1000000)⟩, ⟨245, true, (195849/1000000)⟩, ⟨138, true, (251807/1000000)⟩, ⟨269, true, (173019/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [26, 68, 65, 4, 30, 16, 51], ⟨247, true, (43659/250000)⟩⟩, ⟨.polynomial 62, [65, 67, 24, 72, 62, 25, 42], ⟨346, true, (37021/250000)⟩⟩, ⟨.polynomial 20, [71, 8, 68, 66, 26, 63, 47], ⟨468, true, (16729/100000)⟩⟩, ⟨.polynomial 22, [32, 75, 21, 64, 6, 63, 44], ⟨369, true, (5127/40000)⟩⟩, ⟨.polynomial 67, [29, 25, 23, 79, 78, 37, 53], ⟨157, true, (96129/1000000)⟩⟩, ⟨.polynomial 24, [36, 37, 16, 64, 30, 26, 44], ⟨79, true, (162499/1000000)⟩⟩, ⟨.polynomial 69, [11, 60, 64, 8, 30, 27, 48], ⟨479, true, (97917/1000000)⟩⟩, ⟨.polynomial 64, [85, 8, 5], ⟨34, true, (439333/1000000)⟩⟩]
def state59 : List Endpoint := [⟨34, true, (439333/1000000)⟩, ⟨479, true, (97917/1000000)⟩, ⟨79, true, (162499/1000000)⟩, ⟨157, true, (96129/1000000)⟩, ⟨369, true, (5127/40000)⟩, ⟨468, true, (16729/100000)⟩, ⟨346, true, (37021/250000)⟩, ⟨247, true, (43659/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨34, true, (439333/1000000)⟩, ⟨479, true, (97917/1000000)⟩, ⟨79, true, (162499/1000000)⟩, ⟨157, true, (96129/1000000)⟩, ⟨369, true, (5127/40000)⟩, ⟨468, true, (16729/100000)⟩, ⟨346, true, (37021/250000)⟩, ⟨247, true, (43659/250000)⟩, ⟨16, true, (10727/62500)⟩, ⟨279, true, (10553/62500)⟩, ⟨27, true, (157491/1000000)⟩, ⟨245, true, (195849/1000000)⟩, ⟨269, true, (173019/1000000)⟩, ⟨126, true, (155191/1000000)⟩, ⟨569, true, (67687/200000)⟩, ⟨148, true, (341829/1000000)⟩, ⟨14, true, (172821/500000)⟩, ⟨289, true, (44751/62500)⟩, ⟨139, true, (101001/500000)⟩, ⟨189, true, (301769/1000000)⟩, ⟨45, true, (18833/62500)⟩, ⟨179, true, (115769/1000000)⟩, ⟨567, true, (26659/250000)⟩, ⟨146, false, (179837/250000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨349, false, (4051676027/5000000000)⟩, ⟨125, false, (50893925983/62500000000)⟩, ⟨248, false, (62211404059/100000000000)⟩, ⟨123, false, (325869160343/500000000000)⟩, ⟨49, false, (408930431307/500000000000)⟩, ⟨38, false, (117756210687/250000000000)⟩, ⟨28, false, (236143237161/500000000000)⟩, ⟨25, false, (19906782627/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1307/10000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (3622889841/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148938597223/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 20, 21, 25, 26, 27, 37, 38, 40, 43, 44, 45, 48, 51, 52, 53, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 26, [54, 8, 40], ⟨13, true, (5588/15625)⟩⟩, ⟨.polynomial 27, [49, 47, 7], ⟨234, true, (83521/250000)⟩⟩, ⟨.polynomial 30, [48, 45, 7], ⟨248, true, (35329/100000)⟩⟩, ⟨.polynomial 65, [10, 12, 4], ⟨249, true, (441401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [36, 49, 55, 14, 4, 2, 46], ⟨347, true, (4109/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [36, 48, 54, 61, 25, 16, 42], ⟨456, true, (6171/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [37, 49, 55, 62, 22, 53, 21], ⟨146, true, (392581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [37, 46, 56, 61, 57, 25, 26], ⟨169, true, (155741/1000000)⟩⟩]
def state60 : List Endpoint := [⟨169, true, (155741/1000000)⟩, ⟨146, true, (392581/1000000)⟩, ⟨456, true, (6171/40000)⟩, ⟨347, true, (4109/20000)⟩, ⟨249, true, (441401/1000000)⟩, ⟨248, true, (35329/100000)⟩, ⟨234, true, (83521/250000)⟩, ⟨13, true, (5588/15625)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [37, 9, 10, 60, 64, 54, 20], ⟨267, true, (102099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [38, 10, 11, 61, 64, 6, 26], ⟨278, true, (171727/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [38, 50, 23, 58, 19, 48, 31], ⟨679, true, (1673/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [38, 16, 54, 57, 7, 28], ⟨269, true, (86511/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 15, 56, 57, 58, 6, 5], ⟨467, true, (72331/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 14, 51, 8, 53, 6, 5], ⟨167, true, (143289/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 0, 1, 49, 50, 48, 28], ⟨579, true, (12473/100000)⟩⟩, ⟨.polynomial 44, [6, 4], ⟨289, true, (716021/1000000)⟩⟩]
def state61 : List Endpoint := [⟨289, true, (716021/1000000)⟩, ⟨579, true, (12473/100000)⟩, ⟨167, true, (143289/1000000)⟩, ⟨467, true, (72331/500000)⟩, ⟨269, true, (86511/500000)⟩, ⟨679, true, (1673/15625)⟩, ⟨278, true, (171727/500000)⟩, ⟨267, true, (102099/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨289, true, (716021/1000000)⟩, ⟨579, true, (12473/100000)⟩, ⟨167, true, (143289/1000000)⟩, ⟨467, true, (72331/500000)⟩, ⟨269, true, (86511/500000)⟩, ⟨679, true, (1673/15625)⟩, ⟨278, true, (171727/500000)⟩, ⟨248, true, (35329/100000)⟩, ⟨13, true, (5588/15625)⟩, ⟨369, true, (5127/40000)⟩, ⟨567, true, (26659/250000)⟩, ⟨146, false, (179837/250000)⟩, ⟨389, false, (305743513691/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 13, 15, 20, 38, 39, 40, 49, 50, 51, 52, 54, 56, 57, 61, 62, 64, 65, 66, 69, 70, 71, 73] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [22, 4, 9], ⟨239, true, (394197/1000000)⟩⟩, ⟨.polynomial 57, [11, 2, 6], ⟨569, true, (169219/500000)⟩⟩, ⟨.polynomial 13, [1, 15, 2, 19, 14], ⟨279, true, (168851/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 5, 6, 18, 19, 17, 1], ⟨579, true, (124731/1000000)⟩⟩, ⟨.polynomial 72, [24, 1, 0], ⟨259, true, (193291/500000)⟩⟩, ⟨.polynomial 57, [15, 1, 10], ⟨569, true, (338439/1000000)⟩⟩]
def state62 : List Endpoint := [⟨569, true, (338439/1000000)⟩, ⟨259, true, (193291/500000)⟩, ⟨579, true, (124731/1000000)⟩, ⟨279, true, (168851/1000000)⟩, ⟨569, true, (169219/500000)⟩, ⟨239, true, (394197/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-5588/15625),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-35329/100000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-716021/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-193291/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-338439/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-171727/500000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (5588/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((5588/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (35329/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((35329/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (716021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((716021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (193291/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((193291/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (338439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((338439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (171727/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((171727/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((38073/250000),(28861/62500)), ((128873/1000000),(399179/1000000)), ((78959/125000),(216623/250000)), ((576037/1000000),(216623/250000)), ((78959/125000),(216623/250000)), ((125103/200000),(109241/125000)), ((24301/62500),(305887/500000)), ((19003/125000),(184347/500000)), ((243489/500000),(167513/250000)), ((232169/500000),(777651/1000000)), ((844841/1000000),1), ((170507/1000000),(461561/1000000)), ((128873/1000000),(469113/1000000)), ((821897/1000000),1)]

def box0 : Box := [((33881/250000),(463727/1000000)), ((62871/500000),(210811/500000)), ((155661/250000),(8693/10000)), ((70721/125000),(8693/10000)), ((155661/250000),(8693/10000)), ((311747/500000),(875129/1000000)), ((187371/500000),(627541/1000000)), ((71239/500000),(378677/1000000)), ((243489/500000),(17001/25000)), ((456163/1000000),(97477/125000)), ((52349/62500),1), ((80833/500000),(232599/500000)), ((62871/500000),(483177/1000000)), ((10181/12500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(33881/250000)⟩, ⟨1,1,true,(62871/500000)⟩, ⟨2,11,true,(80833/500000)⟩, ⟨3,0,false,(463727/1000000)⟩, ⟨4,12,true,(62871/500000)⟩, ⟨5,3,true,(70721/125000)⟩, ⟨5,11,false,(232599/500000)⟩, ⟨6,1,false,(210811/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((33881/250000),(463727/1000000)), ((62871/500000),(210811/500000)), ((155661/250000),(868577/1000000)), ((70721/125000),(8693/10000)), ((155661/250000),(8693/10000)), ((311747/500000),(437463/500000)), ((187371/500000),(620839/1000000)), ((71239/500000),(378677/1000000)), ((243489/500000),(17001/25000)), ((456163/1000000),(779187/1000000)), ((841763/1000000),1), ((80833/500000),(232599/500000)), ((62871/500000),(47463/100000)), ((204751/250000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(841763/1000000)⟩, ⟨6,13,true,(204751/250000)⟩, ⟨7,12,false,(241359/500000)⟩, ⟨8,2,false,(868577/1000000)⟩, ⟨9,5,false,(437463/500000)⟩, ⟨10,12,false,(47463/100000)⟩, ⟨11,6,false,(620839/1000000)⟩, ⟨12,9,false,(779187/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((33881/250000),(463727/1000000)), ((62871/500000),(415949/1000000)), ((313231/500000),(868577/1000000)), ((70721/125000),(8693/10000)), ((313231/500000),(8693/10000)), ((311747/500000),(437463/500000)), ((379281/1000000),(620839/1000000)), ((72863/500000),(371641/1000000)), ((243489/500000),(135239/200000)), ((459651/1000000),(779187/1000000)), ((841763/1000000),1), ((80833/500000),(232599/500000)), ((62871/500000),(47463/100000)), ((204751/250000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(72863/500000)⟩, ⟨14,7,false,(371641/1000000)⟩, ⟨15,1,false,(415949/1000000)⟩, ⟨15,6,true,(379281/1000000)⟩, ⟨16,4,true,(313231/500000)⟩, ⟨16,8,false,(135239/200000)⟩, ⟨17,9,true,(459651/1000000)⟩, ⟨18,2,true,(313231/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((146393/1000000),(463727/1000000)), ((5107/40000),(415949/1000000)), ((313231/500000),(868577/1000000)), ((70721/125000),(868577/1000000)), ((313231/500000),(868577/1000000)), ((624013/1000000),(218701/250000)), ((379281/1000000),(620839/1000000)), ((72863/500000),(371641/1000000)), ((243489/500000),(135239/200000)), ((459651/1000000),(779187/1000000)), ((841763/1000000),1), ((80833/500000),(232599/500000)), ((62899/500000),(47463/100000)), ((204751/250000),1)]
def cutGroup3 : List Cut := [⟨18,4,false,(868577/1000000)⟩, ⟨19,5,false,(218701/250000)⟩, ⟨20,12,true,(62899/500000)⟩, ⟨21,1,true,(62899/500000)⟩, ⟨22,5,true,(624013/1000000)⟩, ⟨23,3,false,(868577/1000000)⟩, ⟨0,0,true,(146393/1000000)⟩, ⟨1,1,true,(5107/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((146393/1000000),(23153/50000)), ((5107/40000),(415949/1000000)), ((313231/500000),(867091/1000000)), ((573851/1000000),(868577/1000000)), ((313231/500000),(868577/1000000)), ((624013/1000000),(218701/250000)), ((379281/1000000),(620839/1000000)), ((72863/500000),(371641/1000000)), ((243489/500000),(135239/200000)), ((459651/1000000),(779187/1000000)), ((52731/62500),1), ((168853/1000000),(463579/1000000)), ((5107/40000),(47463/100000)), ((820819/1000000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(168853/1000000)⟩, ⟨3,0,false,(23153/50000)⟩, ⟨4,12,true,(5107/40000)⟩, ⟨5,3,true,(573851/1000000)⟩, ⟨5,11,false,(463579/1000000)⟩, ⟨6,10,true,(52731/62500)⟩, ⟨6,13,true,(820819/1000000)⟩, ⟨8,2,false,(867091/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((146393/1000000),(23153/50000)), ((5107/40000),(101761/250000)), ((313231/500000),(867091/1000000)), ((573851/1000000),(868577/1000000)), ((313231/500000),(868577/1000000)), ((624013/1000000),(437239/500000)), ((384997/1000000),(616247/1000000)), ((29921/200000),(18519/50000)), ((243489/500000),(135239/200000)), ((459651/1000000),(155721/200000)), ((52731/62500),1), ((168853/1000000),(463579/1000000)), ((5107/40000),(236203/500000)), ((820819/1000000),1)]
def cutGroup5 : List Cut := [⟨9,5,false,(437239/500000)⟩, ⟨10,12,false,(236203/500000)⟩, ⟨11,6,false,(616247/1000000)⟩, ⟨12,9,false,(155721/200000)⟩, ⟨13,7,true,(29921/200000)⟩, ⟨14,7,false,(18519/50000)⟩, ⟨15,1,false,(101761/250000)⟩, ⟨15,6,true,(384997/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((146393/1000000),(23153/50000)), ((3993/31250),(101761/250000)), ((629151/1000000),(867091/1000000)), ((573851/1000000),(868577/1000000)), ((629151/1000000),(867091/1000000)), ((624013/1000000),(437113/500000)), ((384997/1000000),(616247/1000000)), ((29921/200000),(18519/50000)), ((243489/500000),(168349/250000)), ((463271/1000000),(155721/200000)), ((52731/62500),1), ((168853/1000000),(463579/1000000)), ((3993/31250),(236203/500000)), ((820819/1000000),1)]
def cutGroup6 : List Cut := [⟨16,4,true,(629151/1000000)⟩, ⟨16,8,false,(168349/250000)⟩, ⟨17,9,true,(463271/1000000)⟩, ⟨18,2,true,(629151/1000000)⟩, ⟨18,4,false,(867091/1000000)⟩, ⟨19,5,false,(437113/500000)⟩, ⟨20,12,true,(3993/31250)⟩, ⟨21,1,true,(3993/31250)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((38073/250000),(28861/62500)), ((6441/50000),(101761/250000)), ((629151/1000000),(867091/1000000)), ((576037/1000000),(867091/1000000)), ((629151/1000000),(867091/1000000)), ((625083/1000000),(437113/500000)), ((384997/1000000),(616247/1000000)), ((29921/200000),(18519/50000)), ((243489/500000),(168349/250000)), ((463271/1000000),(155721/200000)), ((52731/62500),1), ((170507/1000000),(463579/1000000)), ((6441/50000),(236203/500000)), ((820819/1000000),1)]
def cutGroup7 : List Cut := [⟨22,5,true,(625083/1000000)⟩, ⟨23,3,false,(867091/1000000)⟩, ⟨0,0,true,(38073/250000)⟩, ⟨1,1,true,(6441/50000)⟩, ⟨2,11,true,(170507/1000000)⟩, ⟨3,0,false,(28861/62500)⟩, ⟨4,12,true,(6441/50000)⟩, ⟨5,3,true,(576037/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((38073/250000),(28861/62500)), ((6441/50000),(101761/250000)), ((629151/1000000),(216623/250000)), ((576037/1000000),(867091/1000000)), ((629151/1000000),(867091/1000000)), ((625083/1000000),(87403/100000)), ((384997/1000000),(305887/500000)), ((29921/200000),(18519/50000)), ((243489/500000),(168349/250000)), ((463271/1000000),(777651/1000000)), ((844841/1000000),1), ((170507/1000000),(461561/1000000)), ((6441/50000),(469113/1000000)), ((821897/1000000),1)]
def cutGroup8 : List Cut := [⟨5,11,false,(461561/1000000)⟩, ⟨6,10,true,(844841/1000000)⟩, ⟨6,13,true,(821897/1000000)⟩, ⟨8,2,false,(216623/250000)⟩, ⟨9,5,false,(87403/100000)⟩, ⟨10,12,false,(469113/1000000)⟩, ⟨11,6,false,(305887/500000)⟩, ⟨12,9,false,(777651/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((38073/250000),(28861/62500)), ((6441/50000),(399179/1000000)), ((78959/125000),(216623/250000)), ((576037/1000000),(867091/1000000)), ((78959/125000),(867091/1000000)), ((625083/1000000),(87403/100000)), ((24301/62500),(305887/500000)), ((19003/125000),(184347/500000)), ((243489/500000),(167513/250000)), ((232169/500000),(777651/1000000)), ((844841/1000000),1), ((170507/1000000),(461561/1000000)), ((6441/50000),(469113/1000000)), ((821897/1000000),1)]
def cutGroup9 : List Cut := [⟨13,7,true,(19003/125000)⟩, ⟨14,7,false,(184347/500000)⟩, ⟨15,1,false,(399179/1000000)⟩, ⟨15,6,true,(24301/62500)⟩, ⟨16,4,true,(78959/125000)⟩, ⟨16,8,false,(167513/250000)⟩, ⟨17,9,true,(232169/500000)⟩, ⟨18,2,true,(78959/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,4,false,(216623/250000)⟩, ⟨19,5,false,(109241/125000)⟩, ⟨20,12,true,(128873/1000000)⟩, ⟨21,1,true,(128873/1000000)⟩, ⟨22,5,true,(125103/200000)⟩, ⟨23,3,false,(216623/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14155818537/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-76008281661/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-35455983/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-27189935463/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((32214952571/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-240273569987/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-81913389003/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-56637911507/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-205524947601/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-59395288413/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-15561972641/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((61389153731/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-4960981557/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (12011652999/15625000000)⟩, ⟨148, false, (174284690581/250000000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨139, false, (123585094963/200000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨134, false, (27163465219/31250000000)⟩, ⟨289, false, (871127/1000000)⟩, ⟨278, false, (308186686721/500000000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨259, false, (737619/1000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨124, false, (218242425093/250000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨235, false, (737619/1000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (5734241909/15625000000)⟩, ⟨156, true, (38479049309/125000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4086534781/31250000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (346831079683/1000000000000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (421161429839/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨245, true, (48974506001/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (5602492001/12500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (10498996291/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (12011652999/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((12011652999/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (174284690581/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((174284690581/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (600400409239/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((600400409239/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (123585094963/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((123585094963/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (189757/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((189757/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (216623/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((216623/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (200999827777/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((200999827777/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (27163465219/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((27163465219/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (871127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((871127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (308186686721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((308186686721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (820785027609/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((820785027609/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (737619/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((737619/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (785396250907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((785396250907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (100947114433/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((100947114433/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (871127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((871127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (121258265019/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((121258265019/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218242425093/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218242425093/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (80578237179/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((80578237179/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (737619/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((737619/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (159785240637/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((159785240637/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (169072115661/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((169072115661/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (20905052363/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((20905052363/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (158619742123/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((158619742123/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (201493589333/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((201493589333/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (11541004763/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((11541004763/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (39080738807/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((39080738807/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216623/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216623/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (50778698517/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50778698517/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (92349658461/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((92349658461/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (38435807993/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((38435807993/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (5734241909/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-5734241909/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (38479049309/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-38479049309/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (4086534781/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-4086534781/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (78959/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-78959/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (72830338603/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-72830338603/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33377/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33377/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (346831079683/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-346831079683/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (240273569987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-240273569987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (421161429839/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-421161429839/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (302882210719/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-302882210719/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (48974506001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-48974506001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (5602492001/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-5602492001/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (10498996291/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-10498996291/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 9 2 4 5 8
def clause : Clause := [[(-1,[245, 789]), (-1,[458, 279]), (1,[258, 479]), (-1,[248, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 60, 81, 62, 10], ⟨24, true, (118761/500000)⟩⟩, ⟨.polynomial 1, [84, 54, 82, 56, 11], ⟨29, true, (55123/500000)⟩⟩, ⟨.polynomial 2, [65, 59, 64, 60, 15], ⟨247, true, (128043/1000000)⟩⟩, ⟨.polynomial 3, [65, 57, 64, 59, 18], ⟨126, true, (3653/25000)⟩⟩, ⟨.polynomial 4, [65, 57, 63, 58, 19], ⟨269, true, (10691/62500)⟩⟩, ⟨.polynomial 5, [84, 55, 80, 57, 32], ⟨358, true, (125287/1000000)⟩⟩, ⟨.polynomial 6, [86, 54, 83, 57, 31], ⟨346, true, (149117/1000000)⟩⟩, ⟨.polynomial 7, [86, 55, 84, 56, 32], ⟨356, true, (197167/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (197167/1000000)⟩, ⟨346, true, (149117/1000000)⟩, ⟨358, true, (125287/1000000)⟩, ⟨269, true, (10691/62500)⟩, ⟨126, true, (3653/25000)⟩, ⟨247, true, (128043/1000000)⟩, ⟨29, true, (55123/500000)⟩, ⟨24, true, (118761/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 2, 83, 57, 34], ⟨138, true, (243731/1000000)⟩⟩, ⟨.polynomial 9, [88, 67, 80, 76, 38], ⟨357, true, (147143/1000000)⟩⟩, ⟨.polynomial 10, [88, 45, 79, 59, 13], ⟨15, true, (137059/1000000)⟩⟩, ⟨.polynomial 11, [87, 69, 82, 76, 15], ⟨27, true, (68369/500000)⟩⟩, ⟨.polynomial 12, [10, 43, 81, 65, 32], ⟨129, true, (112733/1000000)⟩⟩, ⟨.polynomial 13, [77, 43, 66, 58, 15], ⟨279, true, (75357/500000)⟩⟩, ⟨.polynomial 14, [77, 89, 56, 98, 74, 93, 41], ⟨258, true, (158119/500000)⟩⟩, ⟨.polynomial 15, [93, 76, 63, 14, 92, 77, 34], ⟨16, true, (163301/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (163301/1000000)⟩, ⟨258, true, (158119/500000)⟩, ⟨279, true, (75357/500000)⟩, ⟨129, true, (112733/1000000)⟩, ⟨27, true, (68369/500000)⟩, ⟨15, true, (137059/1000000)⟩, ⟨357, true, (147143/1000000)⟩, ⟨138, true, (243731/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 13, 63, 15, 92, 77, 35], ⟨67, true, (93789/1000000)⟩⟩, ⟨.polynomial 17, [47, 84, 61, 75, 62, 2, 28], ⟨378, true, (4409/40000)⟩⟩, ⟨.polynomial 18, [70, 100, 92, 84, 97, 79, 45], ⟨256, true, (63329/500000)⟩⟩, ⟨.polynomial 19, [99, 77, 71, 7, 93, 84, 45], ⟨247, true, (155977/1000000)⟩⟩, ⟨.polynomial 20, [81, 11, 74, 71, 80, 68, 37], ⟨468, true, (159471/1000000)⟩⟩, ⟨.polynomial 21, [2, 12, 75, 70, 6, 69, 38], ⟨568, true, (184643/1000000)⟩⟩, ⟨.polynomial 22, [53, 88, 75, 70, 9, 68, 32], ⟨369, true, (6151/50000)⟩⟩, ⟨.polynomial 23, [17, 7, 93, 71, 98, 60, 49], ⟨168, true, (34167/200000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (34167/200000)⟩, ⟨369, true, (6151/50000)⟩, ⟨568, true, (184643/1000000)⟩, ⟨468, true, (159471/1000000)⟩, ⟨247, true, (155977/1000000)⟩, ⟨256, true, (63329/500000)⟩, ⟨378, true, (4409/40000)⟩, ⟨67, true, (93789/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 56, 13, 69, 102, 58, 29], ⟨79, true, (119141/1000000)⟩⟩, ⟨.polynomial 25, [13, 96, 83], ⟨25, true, (161369/500000)⟩⟩, ⟨.polynomial 26, [103, 10, 74], ⟨13, true, (349301/1000000)⟩⟩, ⟨.polynomial 27, [104, 10, 74], ⟨37, true, (279789/1000000)⟩⟩, ⟨.polynomial 28, [94, 89, 21], ⟨234, true, (335117/1000000)⟩⟩, ⟨.polynomial 29, [95, 10, 21], ⟨235, true, (16673/40000)⟩⟩, ⟨.polynomial 30, [96, 25, 7], ⟨239, true, (96769/250000)⟩⟩, ⟨.polynomial 31, [92, 85, 10], ⟨248, true, (345471/1000000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (345471/1000000)⟩, ⟨239, true, (96769/250000)⟩, ⟨235, true, (16673/40000)⟩, ⟨234, true, (335117/1000000)⟩, ⟨37, true, (279789/1000000)⟩, ⟨13, true, (349301/1000000)⟩, ⟨25, true, (161369/500000)⟩, ⟨79, true, (119141/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 86, 10], ⟨258, true, (404301/1000000)⟩⟩, ⟨.polynomial 33, [91, 19, 67], ⟨259, true, (168357/500000)⟩⟩, ⟨.polynomial 34, [30, 88, 10], ⟨128, true, (81991/200000)⟩⟩, ⟨.polynomial 35, [25, 80, 69], ⟨359, true, (333143/1000000)⟩⟩, ⟨.polynomial 36, [18, 81, 66], ⟨389, true, (11849/40000)⟩⟩, ⟨.polynomial 37, [9, 61], ⟨78, true, (153531/1000000)⟩⟩, ⟨.polynomial 38, [2, 40], ⟨589, true, (6881/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 97, 110, 27, 118, 9], ⟨357, true, (33597/200000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (33597/200000)⟩, ⟨589, true, (6881/50000)⟩, ⟨78, true, (153531/1000000)⟩, ⟨389, true, (11849/40000)⟩, ⟨359, true, (333143/1000000)⟩, ⟨128, true, (81991/200000)⟩, ⟨259, true, (168357/500000)⟩, ⟨258, true, (404301/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 98, 111, 28, 110, 7], ⟨578, true, (3223/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 95, 109, 123, 114, 103, 80], ⟨146, true, (344813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [68, 2, 113, 14, 31, 91], ⟨157, true, (2949/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 91, 27, 120, 113, 37, 79], ⟨568, true, (104631/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [66, 82, 19, 116, 126, 105, 39], ⟨267, true, (12769/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [67, 83, 20, 117, 126, 13, 98], ⟨278, true, (21103/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [68, 84, 21, 118, 121, 96, 9], ⟨378, true, (138641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 6, 9, 118, 116, 82, 78], ⟨179, true, (56843/500000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (56843/500000)⟩, ⟨378, true, (138641/1000000)⟩, ⟨278, true, (21103/62500)⟩, ⟨267, true, (12769/125000)⟩, ⟨568, true, (104631/500000)⟩, ⟨157, true, (2949/31250)⟩, ⟨146, true, (344813/1000000)⟩, ⟨578, true, (3223/25000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨179, true, (56843/500000)⟩, ⟨378, true, (138641/1000000)⟩, ⟨278, true, (21103/62500)⟩, ⟨267, true, (12769/125000)⟩, ⟨568, true, (104631/500000)⟩, ⟨157, true, (2949/31250)⟩, ⟨146, true, (344813/1000000)⟩, ⟨578, true, (3223/25000)⟩, ⟨357, true, (33597/200000)⟩, ⟨589, true, (6881/50000)⟩, ⟨78, true, (153531/1000000)⟩, ⟨128, true, (81991/200000)⟩, ⟨259, true, (168357/500000)⟩, ⟨248, true, (345471/1000000)⟩, ⟨239, true, (96769/250000)⟩, ⟨235, true, (16673/40000)⟩, ⟨234, true, (335117/1000000)⟩, ⟨13, true, (349301/1000000)⟩, ⟨25, true, (161369/500000)⟩, ⟨79, true, (119141/1000000)⟩, ⟨168, true, (34167/200000)⟩, ⟨247, true, (155977/1000000)⟩, ⟨256, true, (63329/500000)⟩, ⟨279, true, (75357/500000)⟩, ⟨129, true, (112733/1000000)⟩, ⟨356, true, (197167/1000000)⟩, ⟨346, true, (149117/1000000)⟩, ⟨126, true, (3653/25000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨148, false, (174284690581/250000000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨139, false, (123585094963/200000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨134, false, (27163465219/31250000000)⟩, ⟨289, false, (871127/1000000)⟩, ⟨278, false, (308186686721/500000000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨259, false, (737619/1000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨124, false, (218242425093/250000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨235, false, (737619/1000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (5734241909/15625000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4086534781/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (421161429839/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨245, true, (48974506001/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (5602492001/12500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (10498996291/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 28, 29, 34, 35, 40, 41, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 102, 105, 106, 107, 109, 110, 111, 114, 116, 117, 118, 119, 120, 122, 123, 125, 127, 128, 129, 130, 131] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [48, 58, 19, 10, 88, 66, 65], ⟨457, true, (56731/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 27, 80, 83, 19, 92, 89], ⟨56, true, (34959/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 28, 81, 84, 79, 10, 1], ⟨567, true, (13361/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [49, 28, 25, 85, 16, 75, 69], ⟨468, true, (32097/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 74, 31, 86, 6, 5, 64], ⟨678, true, (1733/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 75, 32, 87, 28, 73, 5], ⟨679, true, (10431/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 70, 82, 27, 18, 71, 67], ⟨579, true, (118963/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [50, 3, 82, 86, 87, 18], ⟨126, true, (77901/500000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (77901/500000)⟩, ⟨579, true, (118963/1000000)⟩, ⟨679, true, (10431/100000)⟩, ⟨678, true, (1733/12500)⟩, ⟨468, true, (32097/200000)⟩, ⟨567, true, (13361/125000)⟩, ⟨56, true, (34959/100000)⟩, ⟨457, true, (56731/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [51, 4, 83, 87, 52, 37], ⟨146, false, (712093/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 14, 85, 86, 25, 83, 82], ⟨347, true, (52197/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [47, 5, 85, 13, 34, 10, 69], ⟨169, true, (8777/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 74, 79, 1, 81, 17, 0], ⟨167, true, (26889/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 72, 19, 17, 103, 29, 101], ⟨37, true, (170497/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 73, 20, 18, 38, 83, 82], ⟨367, true, (105601/1000000)⟩⟩, ⟨.polynomial 39, [27, 70], ⟨48, true, (32403/125000)⟩⟩, ⟨.polynomial 40, [32, 67], ⟨18, true, (262119/1000000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (262119/1000000)⟩, ⟨48, true, (32403/125000)⟩, ⟨367, true, (105601/1000000)⟩, ⟨37, true, (170497/500000)⟩, ⟨167, true, (26889/200000)⟩, ⟨169, true, (8777/62500)⟩, ⟨347, true, (52197/250000)⟩, ⟨146, false, (712093/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [2, 13], ⟨35, true, (719339/1000000)⟩⟩, ⟨.polynomial 42, [20, 11], ⟨289, true, (22291/31250)⟩⟩, ⟨.polynomial 43, [105, 104, 17], ⟨45, true, (149731/500000)⟩⟩, ⟨.polynomial 44, [101, 22, 5], ⟨237, true, (300753/1000000)⟩⟩, ⟨.polynomial 45, [99, 95, 16], ⟨248, true, (69297/200000)⟩⟩, ⟨.polynomial 46, [43, 96, 25], ⟨258, true, (10723/25000)⟩⟩, ⟨.polynomial 47, [14, 97, 42], ⟨128, true, (419637/1000000)⟩⟩, ⟨.polynomial 48, [24, 91, 81], ⟨389, true, (324641/1000000)⟩⟩]
def state8 : List Endpoint := [⟨389, true, (324641/1000000)⟩, ⟨128, true, (419637/1000000)⟩, ⟨258, true, (10723/25000)⟩, ⟨248, true, (69297/200000)⟩, ⟨237, true, (300753/1000000)⟩, ⟨45, true, (149731/500000)⟩, ⟨289, true, (22291/31250)⟩, ⟨35, true, (719339/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨389, true, (324641/1000000)⟩, ⟨128, true, (419637/1000000)⟩, ⟨258, true, (10723/25000)⟩, ⟨248, true, (69297/200000)⟩, ⟨237, true, (300753/1000000)⟩, ⟨45, true, (149731/500000)⟩, ⟨289, true, (22291/31250)⟩, ⟨35, true, (719339/1000000)⟩, ⟨18, true, (262119/1000000)⟩, ⟨48, true, (32403/125000)⟩, ⟨37, true, (170497/500000)⟩, ⟨167, true, (26889/200000)⟩, ⟨146, false, (712093/1000000)⟩, ⟨579, true, (118963/1000000)⟩, ⟨567, true, (13361/125000)⟩, ⟨56, true, (34959/100000)⟩, ⟨457, true, (56731/500000)⟩, ⟨179, true, (56843/500000)⟩, ⟨157, true, (2949/31250)⟩, ⟨589, true, (6881/50000)⟩, ⟨239, true, (96769/250000)⟩, ⟨235, true, (16673/40000)⟩, ⟨234, true, (335117/1000000)⟩, ⟨13, true, (349301/1000000)⟩, ⟨129, true, (112733/1000000)⟩, ⟨346, true, (149117/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨139, false, (123585094963/200000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨134, false, (27163465219/31250000000)⟩, ⟨289, false, (871127/1000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨259, false, (737619/1000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (5734241909/15625000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4086534781/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (421161429839/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨245, true, (48974506001/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (5602492001/12500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (10498996291/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 21, 22, 23, 24, 29, 33, 38, 39, 40, 41, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [18, 14, 11], ⟨156, true, (335701/1000000)⟩⟩, ⟨.polynomial 50, [54, 18, 53], ⟨189, true, (149843/500000)⟩⟩, ⟨.polynomial 0, [87, 5, 85, 74, 36], ⟨24, true, (245169/1000000)⟩⟩, ⟨.polynomial 1, [88, 9, 86, 27, 37], ⟨29, true, (59571/500000)⟩⟩, ⟨.polynomial 3, [76, 71, 75, 5, 43], ⟨126, true, (157287/1000000)⟩⟩, ⟨.polynomial 4, [76, 11, 75, 72, 44], ⟨269, true, (87009/500000)⟩⟩, ⟨.polynomial 5, [13, 70, 86, 72, 55], ⟨358, true, (128187/1000000)⟩⟩, ⟨.polynomial 7, [14, 69, 88, 70, 54], ⟨356, true, (25117/125000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (25117/125000)⟩, ⟨358, true, (128187/1000000)⟩, ⟨269, true, (87009/500000)⟩, ⟨126, true, (157287/1000000)⟩, ⟨29, true, (59571/500000)⟩, ⟨24, true, (245169/1000000)⟩, ⟨189, true, (149843/500000)⟩, ⟨156, true, (335701/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [31, 1, 88, 71, 56], ⟨138, true, (51013/200000)⟩⟩, ⟨.polynomial 9, [16, 78, 87, 30, 60], ⟨357, true, (171817/1000000)⟩⟩, ⟨.polynomial 10, [33, 64, 86, 73, 38], ⟨15, true, (147639/1000000)⟩⟩, ⟨.polynomial 11, [21, 80, 89, 15, 40], ⟨27, true, (7863/50000)⟩⟩, ⟨.polynomial 51, [15, 31, 18, 70, 48], ⟨489, true, (18147/125000)⟩⟩, ⟨.polynomial 12, [9, 11, 89, 19, 55], ⟨129, true, (120709/1000000)⟩⟩, ⟨.polynomial 13, [34, 66, 20, 74, 41], ⟨279, true, (85223/500000)⟩⟩, ⟨.polynomial 52, [88, 90, 73, 99, 18, 30, 51], ⟨46, true, (188433/1000000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (188433/1000000)⟩, ⟨279, true, (85223/500000)⟩, ⟨129, true, (120709/1000000)⟩, ⟨489, true, (18147/125000)⟩, ⟨27, true, (7863/50000)⟩, ⟨15, true, (147639/1000000)⟩, ⟨357, true, (171817/1000000)⟩, ⟨138, true, (51013/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [39, 87, 78, 13, 97, 88, 57], ⟨16, true, (174643/1000000)⟩⟩, ⟨.polynomial 17, [69, 38, 17, 86, 77, 19, 52], ⟨378, true, (147563/1000000)⟩⟩, ⟨.polynomial 18, [84, 102, 23, 92, 25, 89, 67], ⟨256, true, (131901/1000000)⟩⟩, ⟨.polynomial 19, [101, 88, 85, 7, 24, 23, 67], ⟨247, true, (34649/200000)⟩⟩, ⟨.polynomial 20, [91, 11, 87, 85, 23, 82, 60], ⟨468, true, (170843/1000000)⟩⟩, ⟨.polynomial 22, [19, 95, 27, 83, 7, 82, 55], ⟨369, true, (25691/200000)⟩⟩, ⟨.polynomial 53, [23, 82, 20, 26, 8, 4, 55], ⟨137, true, (21089/125000)⟩⟩, ⟨.polynomial 54, [26, 36, 10, 92, 29, 39, 61], ⟨578, true, (77861/500000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (77861/500000)⟩, ⟨137, true, (21089/125000)⟩, ⟨369, true, (25691/200000)⟩, ⟨468, true, (170843/1000000)⟩, ⟨247, true, (34649/200000)⟩, ⟨256, true, (131901/1000000)⟩, ⟨378, true, (147563/1000000)⟩, ⟨16, true, (174643/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [17, 7, 101, 86, 104, 23, 72], ⟨168, true, (11377/62500)⟩⟩, ⟨.polynomial 24, [32, 42, 14, 85, 48, 38, 55], ⟨79, true, (158181/1000000)⟩⟩, ⟨.polynomial 55, [99, 78, 84, 11, 29, 39, 62], ⟨479, true, (95861/1000000)⟩⟩, ⟨.polynomial 25, [15, 105, 96], ⟨25, true, (17163/50000)⟩⟩, ⟨.polynomial 56, [109, 12, 53], ⟨34, true, (8611/20000)⟩⟩, ⟨.polynomial 26, [110, 12, 91], ⟨13, true, (360643/1000000)⟩⟩, ⟨.polynomial 29, [104, 11, 22], ⟨235, true, (425837/1000000)⟩⟩, ⟨.polynomial 30, [105, 25, 9], ⟨239, true, (395473/1000000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (395473/1000000)⟩, ⟨235, true, (425837/1000000)⟩, ⟨13, true, (360643/1000000)⟩, ⟨34, true, (8611/20000)⟩, ⟨25, true, (17163/50000)⟩, ⟨479, true, (95861/1000000)⟩, ⟨79, true, (158181/1000000)⟩, ⟨168, true, (11377/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [103, 99, 11], ⟨248, true, (356843/1000000)⟩⟩, ⟨.polynomial 57, [13, 18, 6], ⟨249, true, (6868/15625)⟩⟩, ⟨.polynomial 33, [103, 19, 47], ⟨259, true, (382409/1000000)⟩⟩, ⟨.polynomial 34, [30, 102, 10], ⟨128, true, (432319/1000000)⟩⟩, ⟨.polynomial 35, [26, 96, 49], ⟨359, true, (19189/50000)⟩⟩, ⟨.polynomial 36, [19, 97, 89], ⟨389, true, (333563/1000000)⟩⟩, ⟨.polynomial 58, [3, 89], ⟨59, true, (6101/40000)⟩⟩, ⟨.polynomial 37, [49, 85], ⟨78, true, (46779/250000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (46779/250000)⟩, ⟨59, true, (6101/40000)⟩, ⟨389, true, (333563/1000000)⟩, ⟨359, true, (19189/50000)⟩, ⟨128, true, (432319/1000000)⟩, ⟨259, true, (382409/1000000)⟩, ⟨249, true, (6868/15625)⟩, ⟨248, true, (356843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [3, 67], ⟨589, true, (79269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [92, 110, 119, 29, 48, 10], ⟨357, true, (8659/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [93, 111, 120, 30, 51, 9, 100], ⟨478, true, (158037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [91, 1, 121, 53, 32, 106], ⟨157, true, (12163/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [91, 106, 27, 125, 15, 109], ⟨346, true, (37673/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [92, 107, 28, 126, 122, 38, 100], ⟨568, true, (2113/10000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [90, 19, 20, 125, 130, 117, 40], ⟨267, true, (41/400)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 23, 7, 125, 123, 101, 45], ⟨179, true, (115987/1000000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (115987/1000000)⟩, ⟨267, true, (41/400)⟩, ⟨568, true, (2113/10000)⟩, ⟨346, true, (37673/250000)⟩, ⟨157, true, (12163/125000)⟩, ⟨478, true, (158037/1000000)⟩, ⟨357, true, (8659/50000)⟩, ⟨589, true, (79269/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨179, true, (115987/1000000)⟩, ⟨267, true, (41/400)⟩, ⟨568, true, (2113/10000)⟩, ⟨346, true, (37673/250000)⟩, ⟨157, true, (12163/125000)⟩, ⟨478, true, (158037/1000000)⟩, ⟨357, true, (8659/50000)⟩, ⟨589, true, (79269/500000)⟩, ⟨78, true, (46779/250000)⟩, ⟨59, true, (6101/40000)⟩, ⟨389, true, (333563/1000000)⟩, ⟨359, true, (19189/50000)⟩, ⟨128, true, (432319/1000000)⟩, ⟨249, true, (6868/15625)⟩, ⟨248, true, (356843/1000000)⟩, ⟨239, true, (395473/1000000)⟩, ⟨235, true, (425837/1000000)⟩, ⟨13, true, (360643/1000000)⟩, ⟨25, true, (17163/50000)⟩, ⟨479, true, (95861/1000000)⟩, ⟨79, true, (158181/1000000)⟩, ⟨168, true, (11377/62500)⟩, ⟨578, true, (77861/500000)⟩, ⟨137, true, (21089/125000)⟩, ⟨369, true, (25691/200000)⟩, ⟨468, true, (170843/1000000)⟩, ⟨247, true, (34649/200000)⟩, ⟨256, true, (131901/1000000)⟩, ⟨378, true, (147563/1000000)⟩, ⟨46, true, (188433/1000000)⟩, ⟨279, true, (85223/500000)⟩, ⟨129, true, (120709/1000000)⟩, ⟨356, true, (25117/125000)⟩, ⟨126, true, (157287/1000000)⟩, ⟨189, true, (149843/500000)⟩, ⟨45, true, (149731/500000)⟩, ⟨289, true, (22291/31250)⟩, ⟨35, true, (719339/1000000)⟩, ⟨18, true, (262119/1000000)⟩, ⟨146, false, (712093/1000000)⟩, ⟨234, true, (335117/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨134, false, (27163465219/31250000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨259, false, (737619/1000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4086534781/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 40, 43, 46, 53, 54, 55, 56, 60, 70, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 122, 123, 124, 126, 127, 128, 129, 131, 132, 133] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 65, 20, 8, 35, 70, 69], ⟨457, true, (115713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 4, 83, 85, 19, 38, 36], ⟨56, true, (370883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 5, 84, 86, 83, 8, 1], ⟨567, true, (107971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 77, 36, 87, 33, 75, 3], ⟨679, true, (107489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [57, 78, 37, 88, 40, 14, 38], ⟨689, true, (2941/8000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [57, 30, 84, 87, 88, 17], ⟨126, true, (159233/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [58, 31, 85, 88, 19, 42], ⟨269, true, (176839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 11, 87, 88, 47, 85, 84], ⟨347, true, (209521/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (209521/1000000)⟩, ⟨269, true, (176839/1000000)⟩, ⟨126, true, (159233/1000000)⟩, ⟨689, true, (2941/8000)⟩, ⟨679, true, (107489/1000000)⟩, ⟨567, true, (107971/1000000)⟩, ⟨56, true, (370883/1000000)⟩, ⟨457, true, (115713/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 76, 31, 0, 19, 77, 75], ⟨579, true, (12411/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [51, 74, 81, 37, 26, 47, 95], ⟨17, true, (40163/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 75, 82, 38, 25, 46], ⟨279, true, (171747/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 77, 33, 15, 48, 28, 100], ⟨37, true, (43601/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 78, 34, 16, 44, 86, 85], ⟨367, true, (106057/1000000)⟩⟩, ⟨.polynomial 39, [27, 76], ⟨48, true, (267757/1000000)⟩⟩, ⟨.polynomial 40, [31, 73], ⟨18, true, (27063/100000)⟩⟩, ⟨.polynomial 59, [49, 57], ⟨139, true, (50601/250000)⟩⟩]
def state16 : List Endpoint := [⟨139, true, (50601/250000)⟩, ⟨18, true, (27063/100000)⟩, ⟨48, true, (267757/1000000)⟩, ⟨367, true, (106057/1000000)⟩, ⟨37, true, (43601/125000)⟩, ⟨279, true, (171747/1000000)⟩, ⟨17, true, (40163/250000)⟩, ⟨579, true, (12411/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [3, 13], ⟨35, true, (360439/500000)⟩⟩, ⟨.polynomial 42, [18, 13], ⟨289, true, (716839/1000000)⟩⟩, ⟨.polynomial 60, [108, 47, 21], ⟨34, true, (3457/8000)⟩⟩, ⟨.polynomial 43, [107, 106, 18], ⟨45, true, (301713/1000000)⟩⟩, ⟨.polynomial 61, [108, 10, 88], ⟨14, true, (86663/250000)⟩⟩, ⟨.polynomial 44, [105, 22, 8], ⟨237, true, (301557/1000000)⟩⟩, ⟨.polynomial 62, [106, 15, 46], ⟨239, true, (199147/500000)⟩⟩, ⟨.polynomial 63, [49, 12, 42], ⟨249, true, (440853/1000000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (440853/1000000)⟩, ⟨239, true, (199147/500000)⟩, ⟨237, true, (301557/1000000)⟩, ⟨14, true, (86663/250000)⟩, ⟨45, true, (301713/1000000)⟩, ⟨34, true, (3457/8000)⟩, ⟨289, true, (716839/1000000)⟩, ⟨35, true, (360439/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨249, true, (440853/1000000)⟩, ⟨239, true, (199147/500000)⟩, ⟨237, true, (301557/1000000)⟩, ⟨14, true, (86663/250000)⟩, ⟨45, true, (301713/1000000)⟩, ⟨34, true, (3457/8000)⟩, ⟨289, true, (716839/1000000)⟩, ⟨35, true, (360439/500000)⟩, ⟨139, true, (50601/250000)⟩, ⟨18, true, (27063/100000)⟩, ⟨48, true, (267757/1000000)⟩, ⟨37, true, (43601/125000)⟩, ⟨579, true, (12411/100000)⟩, ⟨126, true, (159233/1000000)⟩, ⟨689, true, (2941/8000)⟩, ⟨679, true, (107489/1000000)⟩, ⟨567, true, (107971/1000000)⟩, ⟨56, true, (370883/1000000)⟩, ⟨457, true, (115713/1000000)⟩, ⟨179, true, (115987/1000000)⟩, ⟨568, true, (2113/10000)⟩, ⟨478, true, (158037/1000000)⟩, ⟨589, true, (79269/500000)⟩, ⟨59, true, (6101/40000)⟩, ⟨389, true, (333563/1000000)⟩, ⟨248, true, (356843/1000000)⟩, ⟨235, true, (425837/1000000)⟩, ⟨13, true, (360643/1000000)⟩, ⟨25, true, (17163/50000)⟩, ⟨168, true, (11377/62500)⟩, ⟨256, true, (131901/1000000)⟩, ⟨129, true, (120709/1000000)⟩, ⟨146, false, (712093/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨259, false, (737619/1000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4086534781/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 19, 20, 21, 22, 23, 24, 26, 29, 31, 33, 34, 38, 40, 41, 42, 45, 51, 55, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [30, 70, 20], ⟨258, true, (436201/1000000)⟩⟩, ⟨.polynomial 47, [14, 71, 30], ⟨128, true, (86853/200000)⟩⟩, ⟨.polynomial 64, [61, 23, 59], ⟨148, true, (344037/1000000)⟩⟩, ⟨.polynomial 65, [19, 15, 18], ⟨569, true, (33957/100000)⟩⟩, ⟨.polynomial 50, [61, 23, 60], ⟨189, true, (301987/1000000)⟩⟩, ⟨.polynomial 66, [12, 82, 32, 28, 54], ⟨15, true, (15143/100000)⟩⟩, ⟨.polynomial 0, [90, 31, 88, 80, 44], ⟨24, true, (246343/1000000)⟩⟩, ⟨.polynomial 1, [91, 13, 89, 38, 45], ⟨29, true, (122253/1000000)⟩⟩]
def state18 : List Endpoint := [⟨29, true, (122253/1000000)⟩, ⟨24, true, (246343/1000000)⟩, ⟨15, true, (15143/100000)⟩, ⟨189, true, (301987/1000000)⟩, ⟨569, true, (33957/100000)⟩, ⟨148, true, (344037/1000000)⟩, ⟨128, true, (86853/200000)⟩, ⟨258, true, (436201/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 3, [82, 78, 81, 6, 51], ⟨126, true, (159531/1000000)⟩⟩, ⟨.polynomial 4, [82, 15, 9, 79, 52], ⟨269, true, (8879/50000)⟩⟩, ⟨.polynomial 5, [17, 77, 90, 79, 63], ⟨358, true, (128363/1000000)⟩⟩, ⟨.polynomial 6, [16, 76, 92, 79, 62], ⟨346, true, (75463/500000)⟩⟩, ⟨.polynomial 7, [19, 77, 93, 78, 63], ⟨356, true, (40233/200000)⟩⟩, ⟨.polynomial 8, [40, 2, 93, 79, 65], ⟨138, true, (16051/62500)⟩⟩, ⟨.polynomial 67, [42, 83, 18, 40, 66], ⟨245, true, (40233/200000)⟩⟩, ⟨.polynomial 9, [22, 87, 93, 41, 70], ⟨357, true, (173413/1000000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (173413/1000000)⟩, ⟨245, true, (40233/200000)⟩, ⟨138, true, (16051/62500)⟩, ⟨356, true, (40233/200000)⟩, ⟨346, true, (75463/500000)⟩, ⟨358, true, (128363/1000000)⟩, ⟨269, true, (8879/50000)⟩, ⟨126, true, (159531/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [27, 88, 94, 18, 51], ⟨27, true, (39843/250000)⟩⟩, ⟨.polynomial 51, [42, 39, 23, 78, 57], ⟨489, true, (156913/1000000)⟩⟩, ⟨.polynomial 12, [10, 13, 95, 24, 64], ⟨129, true, (122533/1000000)⟩⟩, ⟨.polynomial 13, [20, 75, 25, 82, 53], ⟨279, true, (17273/100000)⟩⟩, ⟨.polynomial 52, [5, 96, 81, 103, 45, 37, 60], ⟨46, true, (101671/500000)⟩⟩, ⟨.polynomial 15, [48, 94, 86, 14, 102, 95, 66], ⟨16, true, (11029/62500)⟩⟩, ⟨.polynomial 17, [78, 48, 46, 94, 85, 21, 61], ⟨378, true, (75371/500000)⟩⟩, ⟨.polynomial 18, [92, 106, 27, 98, 30, 96, 76], ⟨256, true, (26467/200000)⟩⟩]
def state20 : List Endpoint := [⟨256, true, (26467/200000)⟩, ⟨378, true, (75371/500000)⟩, ⟨16, true, (11029/62500)⟩, ⟨46, true, (101671/500000)⟩, ⟨279, true, (17273/100000)⟩, ⟨129, true, (122533/1000000)⟩, ⟨489, true, (156913/1000000)⟩, ⟨27, true, (39843/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [29, 96, 93, 7, 28, 26, 76], ⟨247, true, (175937/1000000)⟩⟩, ⟨.polynomial 20, [98, 11, 95, 93, 50, 90, 69], ⟨468, true, (17259/100000)⟩⟩, ⟨.polynomial 22, [21, 101, 32, 91, 7, 90, 64], ⟨369, true, (129323/1000000)⟩⟩, ⟨.polynomial 68, [54, 39, 35, 105, 104, 11, 76], ⟨157, true, (98899/1000000)⟩⟩, ⟨.polynomial 54, [53, 40, 10, 100, 34, 46, 70], ⟨578, true, (16281/100000)⟩⟩, ⟨.polynomial 69, [56, 43, 37, 105, 106, 93, 78], ⟨168, true, (24823/125000)⟩⟩, ⟨.polynomial 24, [37, 49, 24, 93, 57, 42, 66], ⟨79, true, (41101/250000)⟩⟩, ⟨.polynomial 55, [16, 87, 92, 11, 56, 43, 71], ⟨479, true, (50331/500000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (50331/500000)⟩, ⟨79, true, (41101/250000)⟩, ⟨168, true, (24823/125000)⟩, ⟨578, true, (16281/100000)⟩, ⟨157, true, (98899/1000000)⟩, ⟨369, true, (129323/1000000)⟩, ⟨468, true, (17259/100000)⟩, ⟨247, true, (175937/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (50331/500000)⟩, ⟨79, true, (41101/250000)⟩, ⟨168, true, (24823/125000)⟩, ⟨578, true, (16281/100000)⟩, ⟨157, true, (98899/1000000)⟩, ⟨369, true, (129323/1000000)⟩, ⟨468, true, (17259/100000)⟩, ⟨247, true, (175937/1000000)⟩, ⟨256, true, (26467/200000)⟩, ⟨378, true, (75371/500000)⟩, ⟨16, true, (11029/62500)⟩, ⟨46, true, (101671/500000)⟩, ⟨279, true, (17273/100000)⟩, ⟨27, true, (39843/250000)⟩, ⟨357, true, (173413/1000000)⟩, ⟨356, true, (40233/200000)⟩, ⟨346, true, (75463/500000)⟩, ⟨269, true, (8879/50000)⟩, ⟨126, true, (159531/1000000)⟩, ⟨189, true, (301987/1000000)⟩, ⟨569, true, (33957/100000)⟩, ⟨148, true, (344037/1000000)⟩, ⟨14, true, (86663/250000)⟩, ⟨45, true, (301713/1000000)⟩, ⟨289, true, (716839/1000000)⟩, ⟨35, true, (360439/500000)⟩, ⟨139, true, (50601/250000)⟩, ⟨18, true, (27063/100000)⟩, ⟨48, true, (267757/1000000)⟩, ⟨37, true, (43601/125000)⟩, ⟨579, true, (12411/100000)⟩, ⟨146, false, (712093/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4086534781/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 22, 23, 27, 28, 29, 35, 36, 38, 39, 40, 41, 42, 43, 44, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [13, 76, 70], ⟨25, true, (86343/250000)⟩⟩, ⟨.polynomial 56, [80, 12, 17], ⟨34, true, (111817/250000)⟩⟩, ⟨.polynomial 26, [81, 12, 65], ⟨13, true, (11327/31250)⟩⟩, ⟨.polynomial 28, [76, 74, 19], ⟨234, true, (168463/500000)⟩⟩, ⟨.polynomial 29, [77, 12, 19], ⟨235, true, (853/2000)⟩⟩, ⟨.polynomial 30, [78, 22, 10], ⟨239, true, (399903/1000000)⟩⟩, ⟨.polynomial 31, [77, 74, 12], ⟨248, true, (35859/100000)⟩⟩, ⟨.polynomial 57, [14, 19, 7], ⟨249, true, (449329/1000000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (449329/1000000)⟩, ⟨248, true, (35859/100000)⟩, ⟨239, true, (399903/1000000)⟩, ⟨235, true, (853/2000)⟩, ⟨234, true, (168463/500000)⟩, ⟨13, true, (11327/31250)⟩, ⟨34, true, (111817/250000)⟩, ⟨25, true, (86343/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [78, 20, 38], ⟨259, true, (4873/12500)⟩⟩, ⟨.polynomial 34, [27, 77, 11], ⟨128, true, (90223/200000)⟩⟩, ⟨.polynomial 35, [24, 71, 40], ⟨359, true, (390523/1000000)⟩⟩, ⟨.polynomial 58, [2, 64], ⟨59, true, (155489/1000000)⟩⟩, ⟨.polynomial 37, [41, 60], ⟨78, true, (47851/250000)⟩⟩, ⟨.polynomial 38, [2, 46], ⟨589, true, (40331/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [67, 84, 90, 27, 12, 10, 81], ⟨347, true, (105859/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 91, 28, 40, 10], ⟨357, true, (173513/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (173513/1000000)⟩, ⟨347, true, (105859/500000)⟩, ⟨589, true, (40331/250000)⟩, ⟨78, true, (47851/250000)⟩, ⟨59, true, (155489/1000000)⟩, ⟨359, true, (390523/1000000)⟩, ⟨128, true, (90223/200000)⟩, ⟨259, true, (4873/12500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 86, 92, 29, 44, 9, 75], ⟨478, true, (159591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 85, 91, 98, 39, 89, 38], ⟨146, true, (397277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [67, 81, 28, 97, 16, 84], ⟨346, true, (153179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [68, 82, 29, 98, 42, 86, 79], ⟨456, true, (78483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [68, 82, 94, 99, 95, 46, 39], ⟨169, true, (157141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [67, 21, 22, 98, 102, 92, 38], ⟨267, true, (102917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 25, 9, 98, 97, 78, 41], ⟨179, true, (58121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 77, 24, 10, 46, 82, 81], ⟨457, true, (2899/25000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (2899/25000)⟩, ⟨179, true, (58121/500000)⟩, ⟨267, true, (102917/1000000)⟩, ⟨169, true, (157141/1000000)⟩, ⟨456, true, (78483/500000)⟩, ⟨346, true, (153179/1000000)⟩, ⟨146, true, (397277/1000000)⟩, ⟨478, true, (159591/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 5, 95, 97, 23, 49, 47], ⟨56, true, (23323/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 6, 96, 98, 95, 9, 1], ⟨567, true, (13507/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 89, 44, 99, 38, 87, 3], ⟨679, true, (21571/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [68, 33, 95, 98, 99, 17], ⟨126, true, (40529/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [69, 34, 96, 99, 20, 52], ⟨269, true, (559/3125)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 33, 98, 99, 100, 9, 11], ⟨467, true, (147071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 30, 91, 15, 93, 12, 9], ⟨167, true, (72543/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [64, 85, 92, 40, 28, 58, 106], ⟨17, true, (162253/1000000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (162253/1000000)⟩, ⟨167, true, (72543/500000)⟩, ⟨467, true, (147071/1000000)⟩, ⟨269, true, (559/3125)⟩, ⟨126, true, (40529/250000)⟩, ⟨679, true, (21571/200000)⟩, ⟨567, true, (13507/125000)⟩, ⟨56, true, (23323/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 86, 93, 41, 26, 56], ⟨279, true, (172979/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [64, 2, 3, 90, 91, 89, 53], ⟨579, true, (62601/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [66, 89, 37, 38, 59, 31, 112], ⟨37, true, (350133/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 90, 38, 39, 50, 98, 97], ⟨367, true, (21217/200000)⟩⟩, ⟨.polynomial 59, [55, 69], ⟨139, true, (101979/500000)⟩⟩, ⟨.polynomial 41, [1, 11], ⟨35, true, (720991/1000000)⟩⟩, ⟨.polynomial 42, [16, 11], ⟨289, true, (358811/500000)⟩⟩, ⟨.polynomial 60, [118, 50, 20], ⟨34, true, (449521/1000000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (449521/1000000)⟩, ⟨289, true, (358811/500000)⟩, ⟨35, true, (720991/1000000)⟩, ⟨139, true, (101979/500000)⟩, ⟨367, true, (21217/200000)⟩, ⟨37, true, (350133/1000000)⟩, ⟨579, true, (62601/500000)⟩, ⟨279, true, (172979/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (449521/1000000)⟩, ⟨289, true, (358811/500000)⟩, ⟨35, true, (720991/1000000)⟩, ⟨139, true, (101979/500000)⟩, ⟨367, true, (21217/200000)⟩, ⟨37, true, (350133/1000000)⟩, ⟨579, true, (62601/500000)⟩, ⟨279, true, (172979/1000000)⟩, ⟨17, true, (162253/1000000)⟩, ⟨269, true, (559/3125)⟩, ⟨126, true, (40529/250000)⟩, ⟨679, true, (21571/200000)⟩, ⟨567, true, (13507/125000)⟩, ⟨56, true, (23323/62500)⟩, ⟨457, true, (2899/25000)⟩, ⟨179, true, (58121/500000)⟩, ⟨267, true, (102917/1000000)⟩, ⟨478, true, (159591/1000000)⟩, ⟨589, true, (40331/250000)⟩, ⟨59, true, (155489/1000000)⟩, ⟨248, true, (35859/100000)⟩, ⟨235, true, (853/2000)⟩, ⟨13, true, (11327/31250)⟩, ⟨25, true, (86343/250000)⟩, ⟨479, true, (50331/500000)⟩, ⟨168, true, (24823/125000)⟩, ⟨369, true, (129323/1000000)⟩, ⟨247, true, (175937/1000000)⟩, ⟨146, false, (712093/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨357, false, (189757/500000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨128, false, (820785027609/1000000000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨248, false, (121258265019/200000000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨35, false, (216623/250000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (78959/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 28, 33, 35, 37, 39, 40, 42, 45, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [73, 72, 14], ⟨45, true, (7549/25000)⟩⟩, ⟨.polynomial 61, [74, 9, 55], ⟨14, true, (348253/1000000)⟩⟩, ⟨.polynomial 44, [71, 18, 6], ⟨237, true, (151001/500000)⟩⟩, ⟨.polynomial 62, [72, 12, 29], ⟨239, true, (401203/1000000)⟩⟩, ⟨.polynomial 63, [31, 11, 28], ⟨249, true, (224789/500000)⟩⟩, ⟨.polynomial 47, [15, 69, 30], ⟨128, true, (4537/10000)⟩⟩, ⟨.polynomial 64, [60, 23, 58], ⟨148, true, (345591/1000000)⟩⟩, ⟨.polynomial 65, [19, 13, 18], ⟨569, true, (341113/1000000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (341113/1000000)⟩, ⟨148, true, (345591/1000000)⟩, ⟨128, true, (4537/10000)⟩, ⟨249, true, (224789/500000)⟩, ⟨239, true, (401203/1000000)⟩, ⟨237, true, (151001/500000)⟩, ⟨14, true, (348253/1000000)⟩, ⟨45, true, (7549/25000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [60, 23, 59], ⟨189, true, (151121/500000)⟩⟩, ⟨.polynomial 66, [11, 80, 31, 28, 53], ⟨15, true, (957/6250)⟩⟩, ⟨.polynomial 0, [88, 30, 86, 78, 44], ⟨24, true, (12327/50000)⟩⟩, ⟨.polynomial 3, [79, 75, 78, 5, 49], ⟨126, true, (10157/62500)⟩⟩, ⟨.polynomial 4, [79, 13, 7, 76, 50], ⟨269, true, (89519/500000)⟩⟩, ⟨.polynomial 5, [15, 74, 87, 76, 61], ⟨358, true, (16047/125000)⟩⟩, ⟨.polynomial 6, [14, 73, 89, 76, 60], ⟨346, true, (76757/500000)⟩⟩, ⟨.polynomial 7, [17, 74, 90, 75, 61], ⟨356, true, (100591/500000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (100591/500000)⟩, ⟨346, true, (76757/500000)⟩, ⟨358, true, (16047/125000)⟩, ⟨269, true, (89519/500000)⟩, ⟨126, true, (10157/62500)⟩, ⟨24, true, (12327/50000)⟩, ⟨15, true, (957/6250)⟩, ⟨189, true, (151121/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [38, 2, 90, 76, 63], ⟨138, true, (64273/250000)⟩⟩, ⟨.polynomial 67, [40, 80, 16, 38, 64], ⟨245, true, (201843/1000000)⟩⟩, ⟨.polynomial 9, [20, 84, 90, 39, 68], ⟨357, true, (17353/100000)⟩⟩, ⟨.polynomial 11, [24, 85, 91, 16, 50], ⟨27, true, (31961/200000)⟩⟩, ⟨.polynomial 51, [40, 38, 21, 76, 55], ⟨489, true, (15863/100000)⟩⟩, ⟨.polynomial 13, [17, 72, 22, 78, 51], ⟨279, true, (86651/500000)⟩⟩, ⟨.polynomial 52, [4, 92, 78, 99, 42, 35, 57], ⟨46, true, (20529/100000)⟩⟩, ⟨.polynomial 15, [45, 90, 82, 12, 98, 91, 63], ⟨16, true, (88379/500000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (88379/500000)⟩, ⟨46, true, (20529/100000)⟩, ⟨279, true, (86651/500000)⟩, ⟨489, true, (15863/100000)⟩, ⟨27, true, (31961/200000)⟩, ⟨357, true, (17353/100000)⟩, ⟨245, true, (201843/1000000)⟩, ⟨138, true, (64273/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨16, true, (88379/500000)⟩, ⟨46, true, (20529/100000)⟩, ⟨279, true, (86651/500000)⟩, ⟨489, true, (15863/100000)⟩, ⟨27, true, (31961/200000)⟩, ⟨357, true, (17353/100000)⟩, ⟨245, true, (201843/1000000)⟩, ⟨138, true, (64273/250000)⟩, ⟨356, true, (100591/500000)⟩, ⟨346, true, (76757/500000)⟩, ⟨269, true, (89519/500000)⟩, ⟨126, true, (10157/62500)⟩, ⟨15, true, (957/6250)⟩, ⟨189, true, (151121/500000)⟩, ⟨569, true, (341113/1000000)⟩, ⟨148, true, (345591/1000000)⟩, ⟨14, true, (348253/1000000)⟩, ⟨45, true, (7549/25000)⟩, ⟨289, true, (358811/500000)⟩, ⟨35, true, (720991/1000000)⟩, ⟨139, true, (101979/500000)⟩, ⟨37, true, (350133/1000000)⟩, ⟨579, true, (62601/500000)⟩, ⟨457, true, (2899/25000)⟩, ⟨179, true, (58121/500000)⟩, ⟨248, true, (35859/100000)⟩, ⟨13, true, (11327/31250)⟩, ⟨146, false, (712093/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨389, false, (600400409239/1000000000000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨49, false, (158619742123/200000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨13, false, (39080738807/62500000000)⟩, ⟨34, false, (50778698517/62500000000)⟩, ⟨28, false, (92349658461/200000000000)⟩, ⟨25, false, (38435807993/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (72830338603/125000000000)⟩, ⟨345, true, (33377/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (302882210719/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 22, 23, 25, 26, 27, 29, 30, 38, 39, 44, 46, 52, 53, 54, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [56, 69, 17, 62, 19, 60, 43], ⟨256, true, (16547/125000)⟩⟩, ⟨.polynomial 20, [61, 8, 58, 56, 26, 55, 36], ⟨468, true, (172881/1000000)⟩⟩, ⟨.polynomial 68, [28, 24, 22, 67, 66, 7, 42], ⟨157, true, (99863/1000000)⟩⟩, ⟨.polynomial 54, [28, 25, 6, 62, 21, 26, 37], ⟨578, true, (163999/1000000)⟩⟩, ⟨.polynomial 24, [23, 28, 16, 56, 30, 26, 34], ⟨79, true, (16553/100000)⟩⟩, ⟨.polynomial 55, [11, 51, 56, 7, 30, 27, 37], ⟨479, true, (20317/200000)⟩⟩, ⟨.polynomial 56, [74, 7, 15], ⟨34, true, (112951/250000)⟩⟩, ⟨.polynomial 26, [75, 7, 61], ⟨13, true, (181379/500000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (181379/500000)⟩, ⟨34, true, (112951/250000)⟩, ⟨479, true, (20317/200000)⟩, ⟨79, true, (16553/100000)⟩, ⟨578, true, (163999/1000000)⟩, ⟨157, true, (99863/1000000)⟩, ⟨468, true, (172881/1000000)⟩, ⟨256, true, (16547/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [70, 68, 17], ⟨234, true, (169757/500000)⟩⟩, ⟨.polynomial 29, [71, 8, 17], ⟨235, true, (213279/500000)⟩⟩, ⟨.polynomial 31, [70, 67, 8], ⟨248, true, (358881/1000000)⟩⟩, ⟨.polynomial 33, [70, 13, 33], ⟨259, true, (24469/62500)⟩⟩, ⟨.polynomial 35, [17, 64, 34], ⟨359, true, (97933/250000)⟩⟩, ⟨.polynomial 58, [1, 58], ⟨59, true, (19519/125000)⟩⟩, ⟨.polynomial 37, [35, 55], ⟨78, true, (192131/1000000)⟩⟩, ⟨.polynomial 38, [2, 44], ⟨589, true, (161823/1000000)⟩⟩]
def state31 : List Endpoint := [⟨589, true, (161823/1000000)⟩, ⟨78, true, (192131/1000000)⟩, ⟨59, true, (19519/125000)⟩, ⟨359, true, (97933/250000)⟩, ⟨259, true, (24469/62500)⟩, ⟨248, true, (358881/1000000)⟩, ⟨235, true, (213279/500000)⟩, ⟨234, true, (169757/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [61, 75, 81, 20, 9, 7, 72], ⟨347, true, (53199/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 76, 82, 21, 36, 7], ⟨357, true, (173539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 75, 81, 87, 35, 24, 69], ⟨456, true, (9813/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 76, 82, 88, 35, 80, 34], ⟨146, true, (6227/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [62, 74, 20, 88, 13, 75], ⟨346, true, (153853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [62, 74, 84, 89, 85, 41, 34], ⟨169, true, (78753/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [61, 16, 17, 88, 91, 82, 32], ⟨267, true, (6443/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 19, 8, 88, 87, 71, 36], ⟨179, true, (116271/1000000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (116271/1000000)⟩, ⟨267, true, (6443/62500)⟩, ⟨169, true, (78753/500000)⟩, ⟨346, true, (153853/1000000)⟩, ⟨146, true, (6227/15625)⟩, ⟨456, true, (9813/62500)⟩, ⟨357, true, (173539/1000000)⟩, ⟨347, true, (53199/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨179, true, (116271/1000000)⟩, ⟨267, true, (6443/62500)⟩, ⟨169, true, (78753/500000)⟩, ⟨346, true, (153853/1000000)⟩, ⟨146, true, (6227/15625)⟩, ⟨456, true, (9813/62500)⟩, ⟨357, true, (173539/1000000)⟩, ⟨347, true, (53199/250000)⟩, ⟨589, true, (161823/1000000)⟩, ⟨78, true, (192131/1000000)⟩, ⟨59, true, (19519/125000)⟩, ⟨248, true, (358881/1000000)⟩, ⟨13, true, (181379/500000)⟩, ⟨479, true, (20317/200000)⟩, ⟨79, true, (16553/100000)⟩, ⟨578, true, (163999/1000000)⟩, ⟨157, true, (99863/1000000)⟩, ⟨279, true, (86651/500000)⟩, ⟨356, true, (100591/500000)⟩, ⟨126, true, (10157/62500)⟩, ⟨569, true, (341113/1000000)⟩, ⟨45, true, (7549/25000)⟩, ⟨35, true, (720991/1000000)⟩, ⟨146, false, (712093/1000000)⟩, ⟨158, false, (12011652999/15625000000)⟩, ⟨135, false, (216623/250000)⟩, ⟨349, false, (200999827777/250000000000)⟩, ⟨258, false, (785396250907/1000000000000)⟩, ⟨125, false, (100947114433/125000000000)⟩, ⟨249, false, (871127/1000000)⟩, ⟨123, false, (80578237179/125000000000)⟩, ⟨234, false, (159785240637/250000000000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨39, false, (201493589333/250000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (240273569987/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 26, 32, 35, 38, 41, 43, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [32, 36, 14, 9, 21, 41, 40], ⟨457, true, (28997/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [32, 4, 49, 50, 48, 7, 0], ⟨567, true, (108063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [32, 46, 21, 51, 19, 44, 2], ⟨679, true, (53971/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [31, 19, 49, 50, 51, 8, 7], ⟨467, true, (36807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [30, 17, 46, 11, 48, 8, 6], ⟨167, true, (145413/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 0, 1, 44, 45, 43, 25], ⟨579, true, (125403/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [30, 43, 21, 22, 28, 18, 60], ⟨37, true, (175169/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 44, 22, 23, 25, 51, 50], ⟨367, true, (106087/1000000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (106087/1000000)⟩, ⟨37, true, (175169/500000)⟩, ⟨579, true, (125403/1000000)⟩, ⟨167, true, (145413/1000000)⟩, ⟨467, true, (36807/250000)⟩, ⟨679, true, (53971/500000)⟩, ⟨567, true, (108063/1000000)⟩, ⟨457, true, (28997/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 41, [0, 6], ⟨35, true, (721/1000)⟩⟩, ⟨.polynomial 42, [10, 6], ⟨289, true, (17947/25000)⟩⟩, ⟨.polynomial 43, [63, 62, 9], ⟨45, true, (75497/250000)⟩⟩, ⟨.polynomial 50, [48, 11, 47], ⟨189, true, (302271/1000000)⟩⟩, ⟨.polynomial 66, [3, 63, 24, 22, 46], ⟨15, true, (38369/250000)⟩⟩, ⟨.polynomial 51, [24, 21, 3, 54, 40], ⟨489, true, (158949/1000000)⟩⟩, ⟨.polynomial 54, [25, 8, 0, 61, 4, 13, 43], ⟨578, true, (32843/200000)⟩⟩, ⟨.polynomial 24, [6, 15, 2, 57, 27, 9, 40], ⟨79, true, (4143/25000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (4143/25000)⟩, ⟨578, true, (32843/200000)⟩, ⟨489, true, (158949/1000000)⟩, ⟨15, true, (38369/250000)⟩, ⟨189, true, (302271/1000000)⟩, ⟨45, true, (75497/250000)⟩, ⟨289, true, (17947/25000)⟩, ⟨35, true, (721/1000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨79, true, (4143/25000)⟩, ⟨578, true, (32843/200000)⟩, ⟨189, true, (302271/1000000)⟩, ⟨45, true, (75497/250000)⟩, ⟨37, true, (175169/500000)⟩, ⟨89, false, (169072115661/200000000000)⟩, ⟨58, false, (20905052363/25000000000)⟩, ⟨38, false, (11541004763/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 4, 5, 9, 48, 49, 51, 52, 53, 54, 56, 57, 58, 60, 61, 63, 64, 66, 67, 68, 69, 71] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [4, 7], ⟨78, true, (48061/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [7, 2, 0, 21, 20, 11, 3], ⟨179, true, (58137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [7, 10, 2, 1, 5, 14, 13], ⟨457, true, (115991/1000000)⟩⟩, ⟨.polynomial 43, [24, 23, 0], ⟨45, true, (301991/1000000)⟩⟩, ⟨.polynomial 50, [13, 2, 12], ⟨189, true, (151137/500000)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (151137/500000)⟩, ⟨45, true, (301991/1000000)⟩, ⟨457, true, (115991/1000000)⟩, ⟨179, true, (58137/500000)⟩, ⟨78, true, (48061/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [((698009/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor6 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-151137/500000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[0]), ((28861/62500),[])]
def factor17 : Polynomial := [(-1,[2]), ((216623/250000),[])]
def factor18 : Polynomial := [(1,[1]), ((-128873/1000000),[])]
def factor19 : Polynomial := [(1,[3]), ((-576037/1000000),[])]
def factor20 : Polynomial := [(-1,[1]), ((399179/1000000),[])]
def factor21 : Polynomial := [(-1,[3]), ((216623/250000),[])]
def factor22 : Polynomial := [(1,[0]), ((-38073/250000),[])]
def factor23 : Polynomial := [(-1,[4]), ((216623/250000),[])]
def factor24 : Polynomial := [(1,[7]), ((-19003/125000),[])]
def factor25 : Polynomial := [(1,[9]), ((-232169/500000),[])]
def factor26 : Polynomial := [(-1,[11]), ((461561/1000000),[])]
def factor27 : Polynomial := [(-1,[10]), (1,[])]
def factor28 : Polynomial := [(-1,[13]), (1,[])]
def factor29 : Polynomial := [(1,[6]), ((-24301/62500),[])]
def factor30 : Polynomial := [(-1,[8]), ((167513/250000),[])]
def factor31 : Polynomial := [(-1,[5]), ((109241/125000),[])]
def factor32 : Polynomial := [(1,[12]), ((-128873/1000000),[])]
def factor33 : Polynomial := [(1,[8]), ((-243489/500000),[])]
def factor34 : Polynomial := [(-1,[9]), ((777651/1000000),[])]
def factor35 : Polynomial := [(1,[13]), ((-821897/1000000),[])]
def factor36 : Polynomial := [(1,[11]), ((-170507/1000000),[])]
def factor37 : Polynomial := [(1,[4]), ((-78959/125000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37], [(667,[16, 17]), (310,[18, 19]), (170,[20, 21]), (138,[22, 23]), (298,[18, 24]), (60,[18, 25]), (896,[18, 26]), (667,[22, 27]), (229,[17, 21]), (470,[17, 24]), (155,[17, 25]), (155,[17, 28]), (78,[21, 23]), (598,[21, 29]), (60,[21, 30]), (120,[23, 31]), (28,[31, 27]), (147,[31, 32]), (229,[24, 27]), (191,[33, 26]), (191,[34, 27]), (36,[30, 28]), (36,[34, 32]), (159,[27, 35]), (219,[36, 32]), (229,[0]), (120,[1]), (118,[37, 18]), (333,[2, 22]), (530,[2, 31]), (229,[2, 26]), (118,[3, 20]), (1000,[4]), (78,[5]), (60,[6]), (60,[7]), (667,[8]), (598,[9]), (60,[10]), (896,[11]), (530,[12]), (155,[13]), (28,[14]), (191,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (301991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((301991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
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
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (151137/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((151137/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (28861/62500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (216623/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (128873/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (576037/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (399179/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (216623/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (38073/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (216623/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (19003/125000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (232169/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (461561/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (24301/62500) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (167513/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (109241/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (128873/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (243489/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (777651/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (821897/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (170507/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (78959/125000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact weighted_false p hbox hs hstate35


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(243489/500000),false⟩)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmppmpmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmph
