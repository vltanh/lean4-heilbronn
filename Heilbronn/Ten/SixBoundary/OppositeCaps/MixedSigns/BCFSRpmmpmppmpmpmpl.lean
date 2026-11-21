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

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpmpmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmpl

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

def splitBox : Box := [((127733/1000000),(9519/20000)), ((124257/1000000),(434711/1000000)), ((284699/500000),(218811/250000)), ((106241/200000),(218811/250000)), ((531141/1000000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(645397/1000000)), ((123837/1000000),(382751/1000000)), ((143647/500000),(243489/500000)), ((10459/25000),(782929/1000000)), ((209283/250000),1), ((129847/1000000),(475387/1000000)), ((124257/1000000),(246643/500000)), ((814023/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4316613867/50000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((28714126739/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-12226615639/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-52704372989/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-125805536973/1000000000000))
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
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((9419209367/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-17437679991/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2239756407/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1227711341/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (102510147669/125000000000)⟩, ⟨148, false, (186386668923/250000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨139, false, (67234600061/100000000000)⟩, ⟨359, false, (750987/1000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨134, false, (437819861619/500000000000)⟩, ⟨289, false, (875743/1000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨124, false, (876048807817/1000000000000)⟩, ⟨237, false, (587969500923/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨235, false, (750987/1000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨18, false, (74843/100000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124325118579/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (389884526013/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨245, true, (44928783737/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (58713899151/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (106480135167/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (11170910933/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,9) true (750987/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750987/1000000))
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
    cap_seed hs (3,4,1) true (437819861619/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((437819861619/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (362721/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((362721/1000000))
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
    cap_seed hs (2,3,7) true (587969500923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((587969500923/1000000000000))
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
    cap_seed hs (0,2,7) true (365224327169/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((365224327169/1000000000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,7) true (11196428441/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11196428441/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,6,9) true (58713899151/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-58713899151/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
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
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 72, 49], ⟨39, true, (303427/1000000)⟩⟩, ⟨.polynomial 1, [89, 65, 87, 67, 11], ⟨24, true, (105373/500000)⟩⟩, ⟨.polynomial 2, [90, 59, 88, 63, 12], ⟨29, true, (54751/500000)⟩⟩, ⟨.polynomial 3, [68, 60, 66, 62, 17], ⟨269, true, (154419/1000000)⟩⟩, ⟨.polynomial 4, [88, 57, 84, 60, 32], ⟨358, true, (3009/25000)⟩⟩, ⟨.polynomial 5, [90, 56, 87, 60, 31], ⟨346, true, (63083/500000)⟩⟩, ⟨.polynomial 6, [89, 59, 86, 61, 34], ⟨138, true, (26373/125000)⟩⟩, ⟨.polynomial 7, [91, 58, 89, 59, 33], ⟨356, true, (10913/62500)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (10913/62500)⟩, ⟨138, true, (26373/125000)⟩, ⟨346, true, (63083/500000)⟩, ⟨358, true, (3009/25000)⟩, ⟨269, true, (154419/1000000)⟩, ⟨29, true, (54751/500000)⟩, ⟨24, true, (105373/500000)⟩, ⟨39, true, (303427/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 46, 82, 60, 11], ⟨15, true, (22543/200000)⟩⟩, ⟨.polynomial 9, [92, 43, 83, 2, 30], ⟨139, true, (65111/500000)⟩⟩, ⟨.polynomial 10, [91, 72, 86, 80, 40], ⟨357, true, (17761/125000)⟩⟩, ⟨.polynomial 11, [81, 43, 69, 59, 20], ⟨378, true, (35767/250000)⟩⟩, ⟨.polynomial 12, [72, 44, 70, 45, 21], ⟨678, true, (95379/1000000)⟩⟩, ⟨.polynomial 13, [10, 47, 87, 70, 33], ⟨129, true, (109051/1000000)⟩⟩, ⟨.polynomial 14, [82, 46, 71, 62, 16], ⟨279, true, (140901/1000000)⟩⟩, ⟨.polynomial 15, [81, 97, 59, 105, 80, 98, 43], ⟨126, true, (122719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (122719/1000000)⟩, ⟨279, true, (140901/1000000)⟩, ⟨129, true, (109051/1000000)⟩, ⟨678, true, (95379/1000000)⟩, ⟨378, true, (35767/250000)⟩, ⟨357, true, (17761/125000)⟩, ⟨139, true, (65111/500000)⟩, ⟨15, true, (22543/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 96, 58, 106, 80, 99, 44], ⟨128, true, (38161/125000)⟩⟩, ⟨.polynomial 17, [100, 82, 68, 15, 99, 83, 36], ⟨16, true, (36113/250000)⟩⟩, ⟨.polynomial 18, [74, 105, 97, 89, 102, 83, 46], ⟨256, true, (61841/500000)⟩⟩, ⟨.polynomial 19, [17, 11, 84, 103, 106, 75, 37], ⟨46, true, (150391/1000000)⟩⟩, ⟨.polynomial 20, [85, 13, 79, 75, 84, 71, 37], ⟨468, true, (28867/200000)⟩⟩, ⟨.polynomial 21, [55, 92, 78, 72, 7, 71, 31], ⟨369, true, (4871/40000)⟩⟩, ⟨.polynomial 22, [5, 70, 56, 92, 8, 10, 30], ⟨137, true, (139121/1000000)⟩⟩, ⟨.polynomial 23, [112, 71, 85, 22, 99, 91, 27], ⟨27, true, (26669/250000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (26669/250000)⟩, ⟨137, true, (139121/1000000)⟩, ⟨369, true, (4871/40000)⟩, ⟨468, true, (28867/200000)⟩, ⟨46, true, (150391/1000000)⟩, ⟨256, true, (61841/500000)⟩, ⟨16, true, (36113/250000)⟩, ⟨128, true, (38161/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [19, 6, 99, 75, 104, 64, 51], ⟨168, true, (154057/1000000)⟩⟩, ⟨.polynomial 25, [81, 98, 104, 75, 109, 4, 53], ⟨568, true, (166843/1000000)⟩⟩, ⟨.polynomial 26, [110, 61, 17, 74, 109, 63, 31], ⟨79, true, (115363/1000000)⟩⟩, ⟨.polynomial 27, [3, 103, 89], ⟨25, true, (73169/250000)⟩⟩, ⟨.polynomial 28, [110, 8, 22], ⟨34, true, (369557/1000000)⟩⟩, ⟨.polynomial 29, [111, 11, 80], ⟨13, true, (82613/250000)⟩⟩, ⟨.polynomial 30, [101, 95, 24], ⟨234, true, (156083/500000)⟩⟩, ⟨.polynomial 31, [102, 12, 23], ⟨235, true, (39129/100000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (39129/100000)⟩, ⟨234, true, (156083/500000)⟩, ⟨13, true, (82613/250000)⟩, ⟨34, true, (369557/1000000)⟩, ⟨25, true, (73169/250000)⟩, ⟨79, true, (115363/1000000)⟩, ⟨568, true, (166843/1000000)⟩, ⟨168, true, (154057/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [103, 16, 83], ⟨123, true, (308719/1000000)⟩⟩, ⟨.polynomial 33, [104, 29, 11], ⟨239, true, (184597/500000)⟩⟩, ⟨.polynomial 34, [99, 93, 13], ⟨248, true, (66067/200000)⟩⟩, ⟨.polynomial 35, [16, 94, 9], ⟨258, true, (15341/40000)⟩⟩, ⟨.polynomial 36, [98, 21, 73], ⟨259, true, (326901/1000000)⟩⟩, ⟨.polynomial 37, [21, 96, 12], ⟨128, true, (23111/62500)⟩⟩, ⟨.polynomial 38, [98, 97, 25], ⟨278, true, (281379/1000000)⟩⟩, ⟨.polynomial 39, [28, 87, 76], ⟨359, true, (41011/125000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (41011/125000)⟩, ⟨278, true, (281379/1000000)⟩, ⟨128, true, (23111/62500)⟩, ⟨259, true, (326901/1000000)⟩, ⟨258, true, (15341/40000)⟩, ⟨248, true, (66067/200000)⟩, ⟨239, true, (184597/500000)⟩, ⟨123, true, (308719/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨359, true, (41011/125000)⟩, ⟨278, true, (281379/1000000)⟩, ⟨128, true, (23111/62500)⟩, ⟨259, true, (326901/1000000)⟩, ⟨258, true, (15341/40000)⟩, ⟨248, true, (66067/200000)⟩, ⟨239, true, (184597/500000)⟩, ⟨123, true, (308719/1000000)⟩, ⟨235, true, (39129/100000)⟩, ⟨234, true, (156083/500000)⟩, ⟨13, true, (82613/250000)⟩, ⟨34, true, (369557/1000000)⟩, ⟨25, true, (73169/250000)⟩, ⟨79, true, (115363/1000000)⟩, ⟨168, true, (154057/1000000)⟩, ⟨27, true, (26669/250000)⟩, ⟨137, true, (139121/1000000)⟩, ⟨46, true, (150391/1000000)⟩, ⟨16, true, (36113/250000)⟩, ⟨126, true, (122719/1000000)⟩, ⟨279, true, (140901/1000000)⟩, ⟨129, true, (109051/1000000)⟩, ⟨378, true, (35767/250000)⟩, ⟨139, true, (65111/500000)⟩, ⟨356, true, (10913/62500)⟩, ⟨269, true, (154419/1000000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨148, false, (186386668923/250000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨134, false, (437819861619/500000000000)⟩, ⟨289, false, (875743/1000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨124, false, (876048807817/1000000000000)⟩, ⟨237, false, (587969500923/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124325118579/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (389884526013/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨245, true, (44928783737/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (106480135167/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 24, 25, 26, 28, 30, 32, 36, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 102, 103, 105, 106, 107, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 127, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 65, 54], ⟨389, true, (82267/250000)⟩⟩, ⟨.polynomial 41, [4, 54], ⟨59, true, (120987/1000000)⟩⟩, ⟨.polynomial 42, [3, 53], ⟨78, true, (75243/500000)⟩⟩, ⟨.polynomial 43, [10, 43], ⟨127, true, (65641/500000)⟩⟩, ⟨.polynomial 44, [4, 32], ⟨589, true, (122121/1000000)⟩⟩, ⟨.polynomial 45, [14], ⟨123, true, (156083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 81, 91, 21, 97, 14], ⟨357, true, (156633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 82, 92, 22, 91, 11], ⟨578, true, (58411/500000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (58411/500000)⟩, ⟨357, true, (156633/1000000)⟩, ⟨123, true, (156083/500000)⟩, ⟨589, true, (122121/1000000)⟩, ⟨127, true, (65641/500000)⟩, ⟨78, true, (75243/500000)⟩, ⟨59, true, (120987/1000000)⟩, ⟨389, true, (82267/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [56, 75, 26, 98, 19, 79], ⟨346, true, (63941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 76, 27, 99, 97, 81, 73], ⟨456, true, (146379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 76, 92, 100, 97, 81, 70], ⟨146, true, (328313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [58, 77, 93, 101, 94, 34, 66], ⟨169, true, (68323/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [57, 71, 25, 98, 105, 89, 37], ⟨267, true, (99947/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [58, 72, 26, 99, 105, 18, 86], ⟨278, true, (83287/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 6, 11, 99, 97, 71, 69], ⟨179, true, (14107/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 69, 28, 12, 103, 78, 77], ⟨457, true, (112837/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (112837/1000000)⟩, ⟨179, true, (14107/125000)⟩, ⟨278, true, (83287/250000)⟩, ⟨267, true, (99947/1000000)⟩, ⟨169, true, (68323/500000)⟩, ⟨146, true, (328313/1000000)⟩, ⟨456, true, (146379/1000000)⟩, ⟨346, true, (63941/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 7, 93, 97, 28, 107, 104], ⟨56, true, (170189/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 8, 94, 98, 111, 27, 104], ⟨16, true, (152913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 9, 95, 99, 93, 11, 2], ⟨567, true, (10481/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 86, 38, 100, 24, 88, 79], ⟨468, true, (76417/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 87, 39, 101, 40, 85, 5], ⟨679, true, (6411/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 88, 40, 102, 94, 20, 76], ⟨689, true, (173497/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [60, 2, 96, 99, 100, 24], ⟨126, true, (128361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [61, 3, 97, 100, 62, 50], ⟨146, false, (91581/125000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (91581/125000)⟩, ⟨126, true, (128361/1000000)⟩, ⟨689, true, (173497/500000)⟩, ⟨679, true, (6411/62500)⟩, ⟨468, true, (76417/500000)⟩, ⟨567, true, (10481/100000)⟩, ⟨16, true, (152913/1000000)⟩, ⟨56, true, (170189/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 82, 20, 99, 101, 14, 13], ⟨467, true, (32051/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [61, 83, 21, 100, 30, 88, 85], ⟨478, true, (35243/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 87, 42, 96, 26, 88, 83], ⟨579, true, (7373/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 86, 92, 97, 37, 114, 110], ⟨17, true, (141013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 87, 93, 98, 22, 106, 49], ⟨127, true, (179947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 88, 94, 99, 96, 18, 17], ⟨167, true, (131597/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [56, 86, 22, 88, 42, 124, 122], ⟨27, true, (4273/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 87, 23, 89, 122, 41, 120], ⟨37, true, (333391/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (333391/1000000)⟩, ⟨27, true, (4273/31250)⟩, ⟨167, true, (131597/1000000)⟩, ⟨127, true, (179947/1000000)⟩, ⟨17, true, (141013/1000000)⟩, ⟨579, true, (7373/62500)⟩, ⟨478, true, (35243/250000)⟩, ⟨467, true, (32051/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (333391/1000000)⟩, ⟨27, true, (4273/31250)⟩, ⟨167, true, (131597/1000000)⟩, ⟨127, true, (179947/1000000)⟩, ⟨17, true, (141013/1000000)⟩, ⟨579, true, (7373/62500)⟩, ⟨478, true, (35243/250000)⟩, ⟨467, true, (32051/250000)⟩, ⟨146, false, (91581/125000)⟩, ⟨126, true, (128361/1000000)⟩, ⟨689, true, (173497/500000)⟩, ⟨679, true, (6411/62500)⟩, ⟨468, true, (76417/500000)⟩, ⟨567, true, (10481/100000)⟩, ⟨16, true, (152913/1000000)⟩, ⟨56, true, (170189/500000)⟩, ⟨457, true, (112837/1000000)⟩, ⟨179, true, (14107/125000)⟩, ⟨278, true, (83287/250000)⟩, ⟨267, true, (99947/1000000)⟩, ⟨346, true, (63941/500000)⟩, ⟨578, true, (58411/500000)⟩, ⟨589, true, (122121/1000000)⟩, ⟨59, true, (120987/1000000)⟩, ⟨248, true, (66067/200000)⟩, ⟨239, true, (184597/500000)⟩, ⟨13, true, (82613/250000)⟩, ⟨168, true, (154057/1000000)⟩, ⟨46, true, (150391/1000000)⟩, ⟨129, true, (109051/1000000)⟩, ⟨356, true, (10913/62500)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨134, false, (437819861619/500000000000)⟩, ⟨289, false, (875743/1000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (389884526013/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨245, true, (44928783737/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 27, 30, 37, 38, 42, 46, 49, 53, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 121, 122, 124, 125, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 58, 21, 60, 30, 67, 66], ⟨367, true, (51127/500000)⟩⟩, ⟨.polynomial 46, [25, 54], ⟨48, true, (245343/1000000)⟩⟩, ⟨.polynomial 47, [28, 51], ⟨18, true, (9819/40000)⟩⟩, ⟨.polynomial 48, [60, 35], ⟨139, true, (1457/8000)⟩⟩, ⟨.polynomial 49, [3, 17], ⟨35, true, (356957/500000)⟩⟩, ⟨.polynomial 50, [24, 16], ⟨289, true, (709373/1000000)⟩⟩, ⟨.polynomial 51, [7, 89, 80], ⟨25, true, (20171/62500)⟩⟩, ⟨.polynomial 52, [93, 35, 27], ⟨34, true, (371273/1000000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (371273/1000000)⟩, ⟨25, true, (20171/62500)⟩, ⟨289, true, (709373/1000000)⟩, ⟨35, true, (356957/500000)⟩, ⟨139, true, (1457/8000)⟩, ⟨18, true, (9819/40000)⟩, ⟨48, true, (245343/1000000)⟩, ⟨367, true, (51127/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [94, 22, 75], ⟨13, true, (338913/1000000)⟩⟩, ⟨.polynomial 54, [93, 92, 25], ⟨45, true, (298837/1000000)⟩⟩, ⟨.polynomial 55, [94, 14, 72], ⟨14, true, (327013/1000000)⟩⟩, ⟨.polynomial 56, [91, 30, 10], ⟨237, true, (295201/1000000)⟩⟩, ⟨.polynomial 57, [88, 85, 24], ⟨248, true, (169417/500000)⟩⟩, ⟨.polynomial 58, [22, 86, 40], ⟨128, true, (187709/500000)⟩⟩, ⟨.polynomial 59, [76, 21, 16], ⟨146, true, (352801/1000000)⟩⟩, ⟨.polynomial 60, [77, 21, 73], ⟨148, true, (81743/250000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (81743/250000)⟩, ⟨146, true, (352801/1000000)⟩, ⟨128, true, (187709/500000)⟩, ⟨248, true, (169417/500000)⟩, ⟨237, true, (295201/1000000)⟩, ⟨14, true, (327013/1000000)⟩, ⟨45, true, (298837/1000000)⟩, ⟨13, true, (338913/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [74, 33, 72], ⟨189, true, (37357/125000)⟩⟩, ⟨.polynomial 62, [12, 99, 8, 40, 65], ⟨15, true, (2599/20000)⟩⟩, ⟨.polynomial 1, [107, 5, 105, 95, 56], ⟨24, true, (5437/25000)⟩⟩, ⟨.polynomial 2, [108, 13, 106, 48, 57], ⟨29, true, (116651/1000000)⟩⟩, ⟨.polynomial 3, [96, 14, 95, 93, 62], ⟨269, true, (156609/1000000)⟩⟩, ⟨.polynomial 4, [16, 90, 106, 93, 73], ⟨358, true, (122603/1000000)⟩⟩, ⟨.polynomial 7, [17, 89, 108, 90, 72], ⟨356, true, (35487/200000)⟩⟩, ⟨.polynomial 63, [14, 1, 108, 91, 74], ⟨138, true, (43659/200000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (43659/200000)⟩, ⟨356, true, (35487/200000)⟩, ⟨358, true, (122603/1000000)⟩, ⟨269, true, (156609/1000000)⟩, ⟨29, true, (116651/1000000)⟩, ⟨24, true, (5437/25000)⟩, ⟨15, true, (2599/20000)⟩, ⟨189, true, (37357/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 10, [24, 98, 107, 12, 78], ⟨357, true, (160063/1000000)⟩⟩, ⟨.polynomial 11, [13, 81, 43, 90, 62], ⟨378, true, (32221/200000)⟩⟩, ⟨.polynomial 64, [13, 48, 20, 90, 65], ⟨489, true, (32613/250000)⟩⟩, ⟨.polynomial 13, [7, 10, 109, 21, 72], ⟨129, true, (57817/500000)⟩⟩, ⟨.polynomial 14, [53, 84, 22, 93, 60], ⟨279, true, (39047/250000)⟩⟩, ⟨.polynomial 15, [106, 115, 14, 119, 105, 20, 81], ⟨126, true, (17223/125000)⟩⟩, ⟨.polynomial 65, [108, 111, 94, 118, 17, 45, 69], ⟨46, true, (170971/1000000)⟩⟩, ⟨.polynomial 17, [22, 107, 98, 12, 117, 108, 75], ⟨16, true, (76941/500000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (76941/500000)⟩, ⟨46, true, (170971/1000000)⟩, ⟨126, true, (17223/125000)⟩, ⟨279, true, (39047/250000)⟩, ⟨129, true, (57817/500000)⟩, ⟨489, true, (32613/250000)⟩, ⟨378, true, (32221/200000)⟩, ⟨357, true, (160063/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 18, [104, 120, 22, 112, 27, 108, 84], ⟨256, true, (128161/1000000)⟩⟩, ⟨.polynomial 66, [25, 107, 105, 34, 23, 21, 84], ⟨247, true, (159731/1000000)⟩⟩, ⟨.polynomial 67, [105, 107, 19, 113, 101, 21, 72], ⟨346, true, (137619/1000000)⟩⟩, ⟨.polynomial 20, [111, 11, 108, 106, 22, 102, 78], ⟨468, true, (6153/40000)⟩⟩, ⟨.polynomial 21, [19, 116, 30, 103, 8, 102, 74], ⟨369, true, (1581/12500)⟩⟩, ⟨.polynomial 22, [23, 102, 20, 25, 9, 11, 73], ⟨137, true, (4047/25000)⟩⟩, ⟨.polynomial 68, [25, 43, 11, 112, 32, 54, 79], ⟨578, true, (150897/1000000)⟩⟩, ⟨.polynomial 69, [30, 49, 35, 120, 121, 105, 87], ⟨168, true, (86627/500000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (86627/500000)⟩, ⟨578, true, (150897/1000000)⟩, ⟨137, true, (4047/25000)⟩, ⟨369, true, (1581/12500)⟩, ⟨468, true, (6153/40000)⟩, ⟨346, true, (137619/1000000)⟩, ⟨247, true, (159731/1000000)⟩, ⟨256, true, (128161/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨168, true, (86627/500000)⟩, ⟨578, true, (150897/1000000)⟩, ⟨137, true, (4047/25000)⟩, ⟨369, true, (1581/12500)⟩, ⟨468, true, (6153/40000)⟩, ⟨346, true, (137619/1000000)⟩, ⟨247, true, (159731/1000000)⟩, ⟨256, true, (128161/1000000)⟩, ⟨16, true, (76941/500000)⟩, ⟨46, true, (170971/1000000)⟩, ⟨126, true, (17223/125000)⟩, ⟨279, true, (39047/250000)⟩, ⟨129, true, (57817/500000)⟩, ⟨378, true, (32221/200000)⟩, ⟨357, true, (160063/1000000)⟩, ⟨356, true, (35487/200000)⟩, ⟨269, true, (156609/1000000)⟩, ⟨15, true, (2599/20000)⟩, ⟨189, true, (37357/125000)⟩, ⟨148, true, (81743/250000)⟩, ⟨14, true, (327013/1000000)⟩, ⟨45, true, (298837/1000000)⟩, ⟨13, true, (338913/1000000)⟩, ⟨25, true, (20171/62500)⟩, ⟨289, true, (709373/1000000)⟩, ⟨35, true, (356957/500000)⟩, ⟨139, true, (1457/8000)⟩, ⟨18, true, (9819/40000)⟩, ⟨48, true, (245343/1000000)⟩, ⟨37, true, (333391/1000000)⟩, ⟨27, true, (4273/31250)⟩, ⟨127, true, (179947/1000000)⟩, ⟨579, true, (7373/62500)⟩, ⟨146, false, (91581/125000)⟩, ⟨179, true, (14107/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨134, false, (437819861619/500000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨245, true, (44928783737/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 22, 23, 24, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 48, 57, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [25, 34, 17, 67, 22, 32, 37], ⟨79, true, (151541/1000000)⟩⟩, ⟨.polynomial 28, [88, 10, 6], ⟨34, true, (40159/100000)⟩⟩, ⟨.polynomial 29, [89, 10, 71], ⟨13, true, (169941/500000)⟩⟩, ⟨.polynomial 31, [84, 10, 18], ⟨235, true, (99649/250000)⟩⟩, ⟨.polynomial 32, [85, 14, 73], ⟨123, true, (40473/125000)⟩⟩, ⟨.polynomial 33, [86, 21, 8], ⟨239, true, (376089/1000000)⟩⟩, ⟨.polynomial 34, [83, 81, 10], ⟨248, true, (13593/40000)⟩⟩, ⟨.polynomial 70, [13, 18, 70], ⟨249, true, (408919/1000000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (408919/1000000)⟩, ⟨248, true, (13593/40000)⟩, ⟨239, true, (376089/1000000)⟩, ⟨123, true, (40473/125000)⟩, ⟨235, true, (99649/250000)⟩, ⟨13, true, (169941/500000)⟩, ⟨34, true, (40159/100000)⟩, ⟨79, true, (151541/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [84, 19, 40], ⟨259, true, (91789/250000)⟩⟩, ⟨.polynomial 37, [19, 84, 9], ⟨128, true, (202019/500000)⟩⟩, ⟨.polynomial 39, [24, 77, 42], ⟨359, true, (371031/1000000)⟩⟩, ⟨.polynomial 40, [24, 78, 70], ⟨389, true, (69421/200000)⟩⟩, ⟨.polynomial 41, [3, 70], ⟨59, true, (67943/500000)⟩⟩, ⟨.polynomial 71, [42, 65], ⟨78, true, (35677/200000)⟩⟩, ⟨.polynomial 44, [3, 50], ⟨589, true, (69053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 91, 99, 45, 40, 11], ⟨357, true, (80281/500000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (80281/500000)⟩, ⟨589, true, (69053/500000)⟩, ⟨78, true, (35677/200000)⟩, ⟨59, true, (67943/500000)⟩, ⟨389, true, (69421/200000)⟩, ⟨359, true, (371031/1000000)⟩, ⟨128, true, (202019/500000)⟩, ⟨259, true, (91789/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 92, 100, 46, 44, 9, 82], ⟨478, true, (150609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 92, 99, 106, 38, 96, 83], ⟨456, true, (37543/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 86, 100, 105, 38, 91, 37], ⟨146, true, (366913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 87, 101, 106, 102, 45, 37], ⟨169, true, (150677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [70, 83, 19, 105, 109, 97, 36], ⟨267, true, (20039/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [71, 84, 20, 106, 109, 14, 45], ⟨278, true, (67779/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 23, 8, 106, 105, 83, 40], ⟨179, true, (3593/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 82, 22, 9, 44, 89, 88], ⟨457, true, (14369/125000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (14369/125000)⟩, ⟨179, true, (3593/31250)⟩, ⟨278, true, (67779/200000)⟩, ⟨267, true, (20039/200000)⟩, ⟨169, true, (150677/1000000)⟩, ⟨146, true, (366913/1000000)⟩, ⟨456, true, (37543/250000)⟩, ⟨478, true, (150609/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 29, 101, 105, 47, 49, 45], ⟨56, true, (362569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [72, 30, 102, 106, 115, 22, 45], ⟨16, true, (161041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 31, 103, 107, 102, 10, 2], ⟨567, true, (21133/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [73, 96, 37, 108, 20, 98, 46], ⟨468, true, (32191/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 97, 38, 109, 39, 95, 5], ⟨679, true, (105037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 98, 39, 110, 53, 17, 47], ⟨689, true, (366981/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [75, 2, 105, 107, 22, 54], ⟨269, true, (159321/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [74, 93, 62, 107, 108, 13, 12], ⟨467, true, (5463/40000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (5463/40000)⟩, ⟨269, true, (159321/1000000)⟩, ⟨689, true, (366981/1000000)⟩, ⟨679, true, (105037/1000000)⟩, ⟨468, true, (32191/200000)⟩, ⟨567, true, (21133/200000)⟩, ⟨16, true, (161041/1000000)⟩, ⟨56, true, (362569/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [71, 96, 34, 104, 21, 97, 93], ⟨579, true, (122529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 96, 100, 105, 102, 14, 13], ⟨167, true, (34951/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [70, 93, 101, 47, 31, 61, 117], ⟨17, true, (150831/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [71, 94, 102, 48, 30, 25, 47], ⟨127, true, (9377/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [72, 95, 103, 49, 30, 60], ⟨279, true, (78593/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [72, 97, 38, 99, 60, 127, 125], ⟨27, true, (28029/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [73, 98, 39, 100, 63, 35, 124], ⟨37, true, (339523/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [74, 99, 40, 101, 54, 108, 107], ⟨367, true, (4103/40000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (4103/40000)⟩, ⟨37, true, (339523/1000000)⟩, ⟨27, true, (28029/200000)⟩, ⟨279, true, (78593/500000)⟩, ⟨127, true, (9377/50000)⟩, ⟨17, true, (150831/1000000)⟩, ⟨167, true, (34951/250000)⟩, ⟨579, true, (122529/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨367, true, (4103/40000)⟩, ⟨37, true, (339523/1000000)⟩, ⟨27, true, (28029/200000)⟩, ⟨279, true, (78593/500000)⟩, ⟨127, true, (9377/50000)⟩, ⟨17, true, (150831/1000000)⟩, ⟨167, true, (34951/250000)⟩, ⟨579, true, (122529/1000000)⟩, ⟨467, true, (5463/40000)⟩, ⟨269, true, (159321/1000000)⟩, ⟨689, true, (366981/1000000)⟩, ⟨679, true, (105037/1000000)⟩, ⟨468, true, (32191/200000)⟩, ⟨567, true, (21133/200000)⟩, ⟨16, true, (161041/1000000)⟩, ⟨56, true, (362569/1000000)⟩, ⟨457, true, (14369/125000)⟩, ⟨179, true, (3593/31250)⟩, ⟨278, true, (67779/200000)⟩, ⟨267, true, (20039/200000)⟩, ⟨478, true, (150609/1000000)⟩, ⟨589, true, (69053/500000)⟩, ⟨59, true, (67943/500000)⟩, ⟨248, true, (13593/40000)⟩, ⟨235, true, (99649/250000)⟩, ⟨13, true, (169941/500000)⟩, ⟨34, true, (40159/100000)⟩, ⟨369, true, (1581/12500)⟩, ⟨247, true, (159731/1000000)⟩, ⟨129, true, (57817/500000)⟩, ⟨189, true, (37357/125000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 27, 33, 36, 37, 38, 43, 46, 52, 58, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [23, 52], ⟨48, true, (31549/125000)⟩⟩, ⟨.polynomial 47, [26, 49], ⟨18, true, (789/3125)⟩⟩, ⟨.polynomial 48, [32, 35], ⟨139, true, (195087/1000000)⟩⟩, ⟨.polynomial 49, [3, 16], ⟨35, true, (71509/100000)⟩⟩, ⟨.polynomial 50, [23, 15], ⟨289, true, (356041/500000)⟩⟩, ⟨.polynomial 51, [7, 84, 77], ⟨25, true, (65229/200000)⟩⟩, ⟨.polynomial 53, [88, 20, 71], ⟨13, true, (347041/1000000)⟩⟩, ⟨.polynomial 54, [87, 86, 23], ⟨45, true, (37619/125000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (37619/125000)⟩, ⟨13, true, (347041/1000000)⟩, ⟨25, true, (65229/200000)⟩, ⟨289, true, (356041/500000)⟩, ⟨35, true, (71509/100000)⟩, ⟨139, true, (195087/1000000)⟩, ⟨18, true, (789/3125)⟩, ⟨48, true, (31549/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [88, 13, 68], ⟨14, true, (336831/1000000)⟩⟩, ⟨.polynomial 56, [85, 28, 9], ⟨237, true, (29577/100000)⟩⟩, ⟨.polynomial 72, [86, 19, 37], ⟨239, true, (378801/1000000)⟩⟩, ⟨.polynomial 57, [84, 82, 23], ⟨248, true, (69391/200000)⟩⟩, ⟨.polynomial 73, [40, 15, 71], ⟨249, true, (409917/1000000)⟩⟩, ⟨.polynomial 59, [73, 21, 19], ⟨146, true, (369379/1000000)⟩⟩, ⟨.polynomial 60, [74, 34, 70], ⟨148, true, (336609/1000000)⟩⟩, ⟨.polynomial 74, [28, 22, 26], ⟨569, true, (333231/1000000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (333231/1000000)⟩, ⟨148, true, (336609/1000000)⟩, ⟨146, true, (369379/1000000)⟩, ⟨249, true, (409917/1000000)⟩, ⟨248, true, (69391/200000)⟩, ⟨239, true, (378801/1000000)⟩, ⟨237, true, (29577/100000)⟩, ⟨14, true, (336831/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [72, 33, 71], ⟨189, true, (18811/62500)⟩⟩, ⟨.polynomial 62, [13, 95, 10, 39, 64], ⟨15, true, (17191/125000)⟩⟩, ⟨.polynomial 2, [103, 13, 101, 47, 55], ⟨29, true, (119179/1000000)⟩⟩, ⟨.polynomial 3, [92, 14, 6, 90, 60], ⟨269, true, (159849/1000000)⟩⟩, ⟨.polynomial 7, [16, 85, 102, 86, 69], ⟨356, true, (88801/500000)⟩⟩, ⟨.polynomial 75, [15, 91, 13, 45, 71], ⟨245, true, (36709/200000)⟩⟩, ⟨.polynomial 10, [23, 94, 101, 12, 75], ⟨357, true, (161769/1000000)⟩⟩, ⟨.polynomial 11, [13, 78, 41, 86, 59], ⟨378, true, (6509/40000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (6509/40000)⟩, ⟨357, true, (161769/1000000)⟩, ⟨245, true, (36709/200000)⟩, ⟨356, true, (88801/500000)⟩, ⟨269, true, (159849/1000000)⟩, ⟨29, true, (119179/1000000)⟩, ⟨15, true, (17191/125000)⟩, ⟨189, true, (18811/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [12, 45, 19, 86, 62], ⟨489, true, (138703/1000000)⟩⟩, ⟨.polynomial 13, [6, 8, 103, 20, 69], ⟨129, true, (117079/1000000)⟩⟩, ⟨.polynomial 14, [15, 81, 21, 89, 59], ⟨279, true, (157971/1000000)⟩⟩, ⟨.polynomial 15, [101, 109, 13, 113, 100, 20, 78], ⟨126, true, (17571/125000)⟩⟩, ⟨.polynomial 65, [6, 105, 90, 112, 16, 43, 66], ⟨46, true, (184119/1000000)⟩⟩, ⟨.polynomial 18, [99, 113, 21, 105, 25, 102, 80], ⟨256, true, (32133/250000)⟩⟩, ⟨.polynomial 66, [56, 102, 100, 32, 22, 20, 80], ⟨247, true, (164347/1000000)⟩⟩, ⟨.polynomial 67, [100, 102, 17, 106, 96, 19, 68], ⟨346, true, (140399/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (140399/1000000)⟩, ⟨247, true, (164347/1000000)⟩, ⟨256, true, (32133/250000)⟩, ⟨46, true, (184119/1000000)⟩, ⟨126, true, (17571/125000)⟩, ⟨279, true, (157971/1000000)⟩, ⟨129, true, (117079/1000000)⟩, ⟨489, true, (138703/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [15, 108, 27, 97, 6, 96, 69], ⟨369, true, (127187/1000000)⟩⟩, ⟨.polynomial 68, [21, 40, 8, 105, 28, 49, 73], ⟨578, true, (156743/1000000)⟩⟩, ⟨.polynomial 69, [27, 44, 31, 111, 112, 98, 81], ⟨168, true, (93259/500000)⟩⟩, ⟨.polynomial 26, [31, 52, 17, 98, 28, 42, 69], ⟨79, true, (78567/500000)⟩⟩, ⟨.polynomial 28, [118, 7, 4], ⟨34, true, (208759/500000)⟩⟩, ⟨.polynomial 31, [113, 7, 16], ⟨235, true, (199567/500000)⟩⟩, ⟨.polynomial 32, [114, 10, 103], ⟨123, true, (40821/125000)⟩⟩, ⟨.polynomial 33, [115, 19, 6], ⟨239, true, (95009/250000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (95009/250000)⟩, ⟨123, true, (40821/125000)⟩, ⟨235, true, (199567/500000)⟩, ⟨34, true, (208759/500000)⟩, ⟨79, true, (78567/500000)⟩, ⟨168, true, (93259/500000)⟩, ⟨578, true, (156743/1000000)⟩, ⟨369, true, (127187/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨239, true, (95009/250000)⟩, ⟨123, true, (40821/125000)⟩, ⟨235, true, (199567/500000)⟩, ⟨34, true, (208759/500000)⟩, ⟨79, true, (78567/500000)⟩, ⟨168, true, (93259/500000)⟩, ⟨578, true, (156743/1000000)⟩, ⟨369, true, (127187/1000000)⟩, ⟨346, true, (140399/1000000)⟩, ⟨247, true, (164347/1000000)⟩, ⟨126, true, (17571/125000)⟩, ⟨279, true, (157971/1000000)⟩, ⟨129, true, (117079/1000000)⟩, ⟨378, true, (6509/40000)⟩, ⟨357, true, (161769/1000000)⟩, ⟨245, true, (36709/200000)⟩, ⟨356, true, (88801/500000)⟩, ⟨269, true, (159849/1000000)⟩, ⟨189, true, (18811/62500)⟩, ⟨569, true, (333231/1000000)⟩, ⟨148, true, (336609/1000000)⟩, ⟨248, true, (69391/200000)⟩, ⟨14, true, (336831/1000000)⟩, ⟨45, true, (37619/125000)⟩, ⟨13, true, (347041/1000000)⟩, ⟨25, true, (65229/200000)⟩, ⟨289, true, (356041/500000)⟩, ⟨35, true, (71509/100000)⟩, ⟨139, true, (195087/1000000)⟩, ⟨18, true, (789/3125)⟩, ⟨48, true, (31549/125000)⟩, ⟨37, true, (339523/1000000)⟩, ⟨27, true, (28029/200000)⟩, ⟨127, true, (9377/50000)⟩, ⟨579, true, (122529/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [9, 11, 63], ⟨249, true, (207659/500000)⟩⟩, ⟨.polynomial 36, [77, 12, 35], ⟨259, true, (747/2000)⟩⟩, ⟨.polynomial 37, [12, 77, 7], ⟨128, true, (210043/500000)⟩⟩, ⟨.polynomial 39, [17, 70, 37], ⟨359, true, (188649/500000)⟩⟩, ⟨.polynomial 40, [17, 71, 63], ⟨389, true, (13949/40000)⟩⟩, ⟨.polynomial 41, [3, 63], ⟨59, true, (69117/500000)⟩⟩, ⟨.polynomial 71, [37, 58], ⟨78, true, (90833/500000)⟩⟩, ⟨.polynomial 44, [3, 44], ⟨589, true, (70219/500000)⟩⟩]
def state24 : List Endpoint := [⟨589, true, (70219/500000)⟩, ⟨78, true, (90833/500000)⟩, ⟨59, true, (69117/500000)⟩, ⟨389, true, (13949/40000)⟩, ⟨359, true, (188649/500000)⟩, ⟨128, true, (210043/500000)⟩, ⟨259, true, (747/2000)⟩, ⟨249, true, (207659/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 84, 91, 40, 38, 29, 74], ⟨478, true, (30531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 84, 90, 97, 32, 24, 75], ⟨456, true, (75667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 78, 91, 96, 32, 83, 30], ⟨146, true, (374701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [63, 79, 92, 97, 93, 39, 29], ⟨169, true, (76813/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [62, 75, 16, 96, 100, 89, 29], ⟨267, true, (100561/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [63, 76, 17, 97, 100, 34, 39], ⟨278, true, (170489/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 20, 7, 97, 96, 75, 32], ⟨179, true, (57601/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [63, 74, 19, 8, 38, 81, 80], ⟨457, true, (57589/500000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (57589/500000)⟩, ⟨179, true, (57601/500000)⟩, ⟨278, true, (170489/500000)⟩, ⟨267, true, (100561/1000000)⟩, ⟨169, true, (76813/500000)⟩, ⟨146, true, (374701/1000000)⟩, ⟨456, true, (75667/500000)⟩, ⟨478, true, (30531/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 24, 93, 96, 41, 43, 39], ⟨56, true, (364929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [64, 25, 94, 97, 106, 41, 39], ⟨16, true, (163443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 26, 95, 98, 94, 32, 2], ⟨567, true, (105867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 88, 29, 99, 40, 90, 39], ⟨468, true, (6533/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 89, 30, 100, 31, 87, 5], ⟨679, true, (105321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 90, 31, 101, 47, 16, 39], ⟨689, true, (184641/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [67, 2, 97, 99, 21, 48], ⟨269, true, (80309/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 85, 56, 99, 100, 13, 12], ⟨467, true, (34563/250000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (34563/250000)⟩, ⟨269, true, (80309/500000)⟩, ⟨689, true, (184641/500000)⟩, ⟨679, true, (105321/1000000)⟩, ⟨468, true, (6533/40000)⟩, ⟨567, true, (105867/1000000)⟩, ⟨16, true, (163443/1000000)⟩, ⟨56, true, (364929/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 87, 91, 96, 93, 13, 12], ⟨167, true, (35373/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [62, 84, 92, 38, 49, 54, 107], ⟨17, true, (76441/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [63, 85, 93, 39, 27, 23, 38], ⟨127, true, (95647/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [64, 86, 94, 40, 27, 53], ⟨279, true, (3163/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [63, 3, 4, 92, 93, 89, 47], ⟨579, true, (61747/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [65, 89, 35, 91, 54, 118, 116], ⟨27, true, (35133/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [66, 90, 36, 92, 57, 54, 115], ⟨37, true, (170729/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 91, 37, 93, 47, 100, 99], ⟨367, true, (51297/500000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (51297/500000)⟩, ⟨37, true, (170729/500000)⟩, ⟨27, true, (35133/250000)⟩, ⟨579, true, (61747/500000)⟩, ⟨279, true, (3163/20000)⟩, ⟨127, true, (95647/500000)⟩, ⟨17, true, (76441/500000)⟩, ⟨167, true, (35373/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨367, true, (51297/500000)⟩, ⟨37, true, (170729/500000)⟩, ⟨27, true, (35133/250000)⟩, ⟨579, true, (61747/500000)⟩, ⟨279, true, (3163/20000)⟩, ⟨127, true, (95647/500000)⟩, ⟨17, true, (76441/500000)⟩, ⟨269, true, (80309/500000)⟩, ⟨689, true, (184641/500000)⟩, ⟨679, true, (105321/1000000)⟩, ⟨468, true, (6533/40000)⟩, ⟨567, true, (105867/1000000)⟩, ⟨16, true, (163443/1000000)⟩, ⟨56, true, (364929/1000000)⟩, ⟨457, true, (57589/500000)⟩, ⟨179, true, (57601/500000)⟩, ⟨278, true, (170489/500000)⟩, ⟨267, true, (100561/1000000)⟩, ⟨146, true, (374701/1000000)⟩, ⟨478, true, (30531/200000)⟩, ⟨589, true, (70219/500000)⟩, ⟨59, true, (69117/500000)⟩, ⟨235, true, (199567/500000)⟩, ⟨34, true, (208759/500000)⟩, ⟨369, true, (127187/1000000)⟩, ⟨247, true, (164347/1000000)⟩, ⟨129, true, (117079/1000000)⟩, ⟨189, true, (18811/62500)⟩, ⟨248, true, (69391/200000)⟩, ⟨13, true, (347041/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 34, 35, 39, 41, 44, 50, 53, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [28, 51], ⟨48, true, (257687/1000000)⟩⟩, ⟨.polynomial 47, [30, 48], ⟨18, true, (128899/500000)⟩⟩, ⟨.polynomial 48, [29, 34], ⟨139, true, (196471/1000000)⟩⟩, ⟨.polynomial 49, [3, 14], ⟨35, true, (715311/1000000)⟩⟩, ⟨.polynomial 50, [21, 13], ⟨289, true, (178183/250000)⟩⟩, ⟨.polynomial 51, [7, 83, 76], ⟨25, true, (81633/250000)⟩⟩, ⟨.polynomial 53, [87, 18, 70], ⟨13, true, (349443/1000000)⟩⟩, ⟨.polynomial 54, [86, 85, 21], ⟨45, true, (150589/500000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (150589/500000)⟩, ⟨13, true, (349443/1000000)⟩, ⟨25, true, (81633/250000)⟩, ⟨289, true, (178183/250000)⟩, ⟨35, true, (715311/1000000)⟩, ⟨139, true, (196471/1000000)⟩, ⟨18, true, (128899/500000)⟩, ⟨48, true, (257687/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [87, 14, 67], ⟨14, true, (169441/500000)⟩⟩, ⟨.polynomial 56, [84, 26, 9], ⟨237, true, (59231/200000)⟩⟩, ⟨.polynomial 72, [85, 17, 34], ⟨239, true, (76161/200000)⟩⟩, ⟨.polynomial 57, [83, 81, 21], ⟨248, true, (13973/40000)⟩⟩, ⟨.polynomial 73, [37, 16, 70], ⟨249, true, (415497/1000000)⟩⟩, ⟨.polynomial 60, [72, 32, 68], ⟨148, true, (67731/200000)⟩⟩, ⟨.polynomial 74, [25, 17, 23], ⟨569, true, (167341/500000)⟩⟩, ⟨.polynomial 61, [70, 30, 69], ⟨189, true, (150601/500000)⟩⟩]
def state29 : List Endpoint := [⟨189, true, (150601/500000)⟩, ⟨569, true, (167341/500000)⟩, ⟨148, true, (67731/200000)⟩, ⟨249, true, (415497/1000000)⟩, ⟨248, true, (13973/40000)⟩, ⟨239, true, (76161/200000)⟩, ⟨237, true, (59231/200000)⟩, ⟨14, true, (169441/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [12, 93, 9, 37, 62], ⟨15, true, (138941/1000000)⟩⟩, ⟨.polynomial 2, [101, 12, 99, 43, 53], ⟨29, true, (5987/50000)⟩⟩, ⟨.polynomial 3, [90, 13, 5, 88, 58], ⟨269, true, (160737/1000000)⟩⟩, ⟨.polynomial 7, [15, 83, 100, 84, 67], ⟨356, true, (177633/1000000)⟩⟩, ⟨.polynomial 75, [14, 89, 12, 42, 69], ⟨245, true, (11493/62500)⟩⟩, ⟨.polynomial 10, [22, 92, 99, 11, 73], ⟨357, true, (4059/25000)⟩⟩, ⟨.polynomial 11, [12, 76, 38, 84, 57], ⟨378, true, (163357/1000000)⟩⟩, ⟨.polynomial 64, [11, 43, 18, 84, 60], ⟨489, true, (35041/250000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (35041/250000)⟩, ⟨378, true, (163357/1000000)⟩, ⟨357, true, (4059/25000)⟩, ⟨245, true, (11493/62500)⟩, ⟨356, true, (177633/1000000)⟩, ⟨269, true, (160737/1000000)⟩, ⟨29, true, (5987/50000)⟩, ⟨15, true, (138941/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 13, [6, 8, 101, 19, 67], ⟨129, true, (117373/1000000)⟩⟩, ⟨.polynomial 14, [14, 79, 20, 87, 57], ⟨279, true, (39589/250000)⟩⟩, ⟨.polynomial 15, [99, 107, 44, 111, 98, 19, 76], ⟨126, true, (70719/500000)⟩⟩, ⟨.polynomial 65, [6, 103, 88, 110, 15, 40, 64], ⟨46, true, (46551/250000)⟩⟩, ⟨.polynomial 18, [97, 111, 20, 103, 24, 100, 78], ⟨256, true, (64291/500000)⟩⟩, ⟨.polynomial 66, [52, 100, 98, 31, 21, 19, 78], ⟨247, true, (5197/31250)⟩⟩, ⟨.polynomial 67, [98, 100, 48, 104, 94, 18, 66], ⟨346, true, (28253/200000)⟩⟩, ⟨.polynomial 21, [15, 106, 26, 95, 6, 94, 67], ⟨369, true, (63659/500000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (63659/500000)⟩, ⟨346, true, (28253/200000)⟩, ⟨247, true, (5197/31250)⟩, ⟨256, true, (64291/500000)⟩, ⟨46, true, (46551/250000)⟩, ⟨126, true, (70719/500000)⟩, ⟨279, true, (39589/250000)⟩, ⟨129, true, (117373/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [20, 35, 8, 103, 27, 46, 71], ⟨578, true, (39471/250000)⟩⟩, ⟨.polynomial 69, [26, 41, 30, 109, 110, 96, 79], ⟨168, true, (94357/500000)⟩⟩, ⟨.polynomial 26, [30, 49, 17, 96, 27, 37, 67], ⟨79, true, (158219/1000000)⟩⟩, ⟨.polynomial 28, [116, 7, 4], ⟨34, true, (420469/1000000)⟩⟩, ⟨.polynomial 31, [111, 7, 16], ⟨235, true, (79843/200000)⟩⟩, ⟨.polynomial 32, [112, 10, 101], ⟨123, true, (163719/500000)⟩⟩, ⟨.polynomial 33, [113, 19, 6], ⟨239, true, (76211/200000)⟩⟩, ⟨.polynomial 70, [9, 13, 97], ⟨249, true, (20883/50000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (20883/50000)⟩, ⟨239, true, (76211/200000)⟩, ⟨123, true, (163719/500000)⟩, ⟨235, true, (79843/200000)⟩, ⟨34, true, (420469/1000000)⟩, ⟨79, true, (158219/1000000)⟩, ⟨168, true, (94357/500000)⟩, ⟨578, true, (39471/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨249, true, (20883/50000)⟩, ⟨239, true, (76211/200000)⟩, ⟨123, true, (163719/500000)⟩, ⟨235, true, (79843/200000)⟩, ⟨34, true, (420469/1000000)⟩, ⟨79, true, (158219/1000000)⟩, ⟨168, true, (94357/500000)⟩, ⟨578, true, (39471/250000)⟩, ⟨369, true, (63659/500000)⟩, ⟨346, true, (28253/200000)⟩, ⟨247, true, (5197/31250)⟩, ⟨126, true, (70719/500000)⟩, ⟨279, true, (39589/250000)⟩, ⟨129, true, (117373/1000000)⟩, ⟨378, true, (163357/1000000)⟩, ⟨357, true, (4059/25000)⟩, ⟨245, true, (11493/62500)⟩, ⟨356, true, (177633/1000000)⟩, ⟨269, true, (160737/1000000)⟩, ⟨189, true, (150601/500000)⟩, ⟨569, true, (167341/500000)⟩, ⟨148, true, (67731/200000)⟩, ⟨248, true, (13973/40000)⟩, ⟨14, true, (169441/500000)⟩, ⟨45, true, (150589/500000)⟩, ⟨13, true, (349443/1000000)⟩, ⟨25, true, (81633/250000)⟩, ⟨289, true, (178183/250000)⟩, ⟨35, true, (715311/1000000)⟩, ⟨139, true, (196471/1000000)⟩, ⟨18, true, (128899/500000)⟩, ⟨48, true, (257687/1000000)⟩, ⟨37, true, (170729/500000)⟩, ⟨27, true, (35133/250000)⟩, ⟨579, true, (61747/500000)⟩, ⟨127, true, (95647/500000)⟩, ⟨16, true, (163443/1000000)⟩, ⟨179, true, (57601/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 52, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [79, 12, 34], ⟨259, true, (7497/20000)⟩⟩, ⟨.polynomial 37, [12, 79, 7], ⟨128, true, (26447/62500)⟩⟩, ⟨.polynomial 39, [17, 72, 36], ⟨359, true, (189427/500000)⟩⟩, ⟨.polynomial 40, [17, 73, 65], ⟨389, true, (349357/1000000)⟩⟩, ⟨.polynomial 41, [3, 65], ⟨59, true, (138733/1000000)⟩⟩, ⟨.polynomial 71, [37, 60], ⟨78, true, (182701/1000000)⟩⟩, ⟨.polynomial 44, [3, 46], ⟨589, true, (70509/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 86, 93, 40, 38, 29, 76], ⟨478, true, (76881/500000)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (76881/500000)⟩, ⟨589, true, (70509/500000)⟩, ⟨78, true, (182701/1000000)⟩, ⟨59, true, (138733/1000000)⟩, ⟨389, true, (349357/1000000)⟩, ⟨359, true, (189427/500000)⟩, ⟨128, true, (26447/62500)⟩, ⟨259, true, (7497/20000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 86, 92, 99, 32, 24, 77], ⟨456, true, (30289/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 81, 45, 98, 14, 79, 46], ⟨679, true, (105411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 81, 94, 99, 33, 86, 31], ⟨146, true, (94087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 82, 95, 100, 96, 40, 30], ⟨169, true, (153941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 78, 17, 99, 103, 92, 30], ⟨267, true, (50331/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [66, 79, 18, 100, 103, 35, 40], ⟨278, true, (341597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 21, 8, 100, 99, 78, 33], ⟨179, true, (57613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 77, 20, 9, 39, 84, 83], ⟨457, true, (57601/500000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (57601/500000)⟩, ⟨179, true, (57613/500000)⟩, ⟨278, true, (341597/1000000)⟩, ⟨267, true, (50331/500000)⟩, ⟨169, true, (153941/1000000)⟩, ⟨146, true, (94087/250000)⟩, ⟨679, true, (105411/1000000)⟩, ⟨456, true, (30289/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 25, 96, 99, 42, 44, 40], ⟨56, true, (182611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [67, 26, 97, 100, 109, 42, 40], ⟨16, true, (164073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 27, 98, 101, 97, 33, 2], ⟨567, true, (52977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [68, 91, 30, 102, 41, 93, 40], ⟨468, true, (163949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 92, 31, 103, 47, 16, 39], ⟨689, true, (184859/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [69, 1, 99, 101, 21, 48], ⟨269, true, (32209/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 87, 57, 101, 102, 13, 11], ⟨467, true, (138731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 89, 93, 98, 95, 12, 11], ⟨167, true, (28353/200000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (28353/200000)⟩, ⟨467, true, (138731/1000000)⟩, ⟨269, true, (32209/200000)⟩, ⟨689, true, (184859/500000)⟩, ⟨468, true, (163949/1000000)⟩, ⟨567, true, (52977/500000)⟩, ⟨16, true, (164073/1000000)⟩, ⟨56, true, (182611/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [64, 86, 94, 38, 49, 54, 109], ⟨17, true, (77/500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [65, 87, 95, 39, 27, 23, 38], ⟨127, true, (24009/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [66, 88, 96, 40, 27, 53], ⟨279, true, (19799/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [65, 3, 4, 94, 95, 91, 47], ⟨579, true, (61839/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [67, 91, 35, 93, 54, 120, 118], ⟨27, true, (4393/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [68, 92, 36, 94, 57, 54, 117], ⟨37, true, (342041/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 93, 37, 95, 47, 102, 101], ⟨367, true, (102597/1000000)⟩⟩, ⟨.polynomial 46, [53, 90], ⟨48, true, (259447/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (259447/1000000)⟩, ⟨367, true, (102597/1000000)⟩, ⟨37, true, (342041/1000000)⟩, ⟨27, true, (4393/31250)⟩, ⟨579, true, (61839/500000)⟩, ⟨279, true, (19799/125000)⟩, ⟨127, true, (24009/125000)⟩, ⟨17, true, (77/500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨48, true, (259447/1000000)⟩, ⟨367, true, (102597/1000000)⟩, ⟨37, true, (342041/1000000)⟩, ⟨27, true, (4393/31250)⟩, ⟨579, true, (61839/500000)⟩, ⟨279, true, (19799/125000)⟩, ⟨127, true, (24009/125000)⟩, ⟨17, true, (77/500)⟩, ⟨269, true, (32209/200000)⟩, ⟨689, true, (184859/500000)⟩, ⟨468, true, (163949/1000000)⟩, ⟨567, true, (52977/500000)⟩, ⟨16, true, (164073/1000000)⟩, ⟨56, true, (182611/500000)⟩, ⟨457, true, (57601/500000)⟩, ⟨179, true, (57613/500000)⟩, ⟨278, true, (341597/1000000)⟩, ⟨267, true, (50331/500000)⟩, ⟨146, true, (94087/250000)⟩, ⟨679, true, (105411/1000000)⟩, ⟨478, true, (76881/500000)⟩, ⟨589, true, (70509/500000)⟩, ⟨59, true, (138733/1000000)⟩, ⟨235, true, (79843/200000)⟩, ⟨34, true, (420469/1000000)⟩, ⟨369, true, (63659/500000)⟩, ⟨247, true, (5197/31250)⟩, ⟨129, true, (117373/1000000)⟩, ⟨189, true, (150601/500000)⟩, ⟨13, true, (349443/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 35, 36, 40, 42, 45, 51, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [29, 47], ⟨18, true, (129791/500000)⟩⟩, ⟨.polynomial 48, [29, 33], ⟨139, true, (98309/500000)⟩⟩, ⟨.polynomial 49, [3, 13], ⟨35, true, (715401/1000000)⟩⟩, ⟨.polynomial 50, [20, 22], ⟨289, true, (712923/1000000)⟩⟩, ⟨.polynomial 51, [7, 82, 75], ⟨25, true, (20411/62500)⟩⟩, ⟨.polynomial 53, [86, 17, 69], ⟨13, true, (350073/1000000)⟩⟩, ⟨.polynomial 54, [85, 84, 20], ⟨45, true, (150601/500000)⟩⟩, ⟨.polynomial 55, [86, 14, 66], ⟨14, true, (17/50)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (17/50)⟩, ⟨45, true, (150601/500000)⟩, ⟨13, true, (350073/1000000)⟩, ⟨25, true, (20411/62500)⟩, ⟨289, true, (712923/1000000)⟩, ⟨35, true, (715401/1000000)⟩, ⟨139, true, (98309/500000)⟩, ⟨18, true, (129791/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [83, 25, 9], ⟨237, true, (296259/1000000)⟩⟩, ⟨.polynomial 72, [84, 17, 34], ⟨239, true, (381363/1000000)⟩⟩, ⟨.polynomial 57, [82, 80, 20], ⟨248, true, (349949/1000000)⟩⟩, ⟨.polynomial 73, [37, 16, 69], ⟨249, true, (13053/31250)⟩⟩, ⟨.polynomial 60, [71, 32, 67], ⟨148, true, (169881/500000)⟩⟩, ⟨.polynomial 74, [24, 17, 32], ⟨569, true, (335043/1000000)⟩⟩, ⟨.polynomial 61, [69, 29, 68], ⟨189, true, (150613/500000)⟩⟩, ⟨.polynomial 62, [12, 92, 9, 37, 61], ⟨15, true, (34817/250000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (34817/250000)⟩, ⟨189, true, (150613/500000)⟩, ⟨569, true, (335043/1000000)⟩, ⟨148, true, (169881/500000)⟩, ⟨249, true, (13053/31250)⟩, ⟨248, true, (349949/1000000)⟩, ⟨239, true, (381363/1000000)⟩, ⟨237, true, (296259/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 2, [100, 12, 98, 43, 52], ⟨29, true, (119861/1000000)⟩⟩, ⟨.polynomial 3, [89, 13, 5, 87, 57], ⟨269, true, (161077/1000000)⟩⟩, ⟨.polynomial 7, [15, 82, 99, 83, 66], ⟨356, true, (88823/500000)⟩⟩, ⟨.polynomial 75, [14, 88, 12, 42, 68], ⟨245, true, (183933/1000000)⟩⟩, ⟨.polynomial 10, [22, 91, 98, 11, 72], ⟨357, true, (32507/200000)⟩⟩, ⟨.polynomial 11, [12, 75, 37, 83, 56], ⟨378, true, (163543/1000000)⟩⟩, ⟨.polynomial 64, [11, 43, 18, 83, 59], ⟨489, true, (70269/500000)⟩⟩, ⟨.polynomial 13, [6, 8, 100, 19, 66], ⟨129, true, (58719/500000)⟩⟩]
def state39 : List Endpoint := [⟨129, true, (58719/500000)⟩, ⟨489, true, (70269/500000)⟩, ⟨378, true, (163543/1000000)⟩, ⟨357, true, (32507/200000)⟩, ⟨245, true, (183933/1000000)⟩, ⟨356, true, (88823/500000)⟩, ⟨269, true, (161077/1000000)⟩, ⟨29, true, (119861/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 14, [14, 78, 20, 86, 56], ⟨279, true, (2476/15625)⟩⟩, ⟨.polynomial 15, [98, 106, 43, 110, 97, 19, 75], ⟨126, true, (70847/500000)⟩⟩, ⟨.polynomial 65, [6, 102, 87, 109, 15, 39, 63], ⟨46, true, (18661/100000)⟩⟩, ⟨.polynomial 18, [96, 110, 20, 102, 24, 99, 77], ⟨256, true, (25719/200000)⟩⟩, ⟨.polynomial 66, [52, 99, 97, 31, 21, 19, 77], ⟨247, true, (166667/1000000)⟩⟩, ⟨.polynomial 67, [97, 99, 47, 103, 93, 18, 65], ⟨346, true, (1769/12500)⟩⟩, ⟨.polynomial 21, [15, 105, 26, 94, 6, 93, 66], ⟨369, true, (2547/20000)⟩⟩, ⟨.polynomial 68, [20, 35, 8, 102, 27, 45, 70], ⟨578, true, (158129/1000000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (158129/1000000)⟩, ⟨369, true, (2547/20000)⟩, ⟨346, true, (1769/12500)⟩, ⟨247, true, (166667/1000000)⟩, ⟨256, true, (25719/200000)⟩, ⟨46, true, (18661/100000)⟩, ⟨126, true, (70847/500000)⟩, ⟨279, true, (2476/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [26, 41, 30, 108, 109, 95, 78], ⟨168, true, (47299/250000)⟩⟩, ⟨.polynomial 26, [30, 48, 17, 95, 27, 37, 66], ⟨79, true, (9903/62500)⟩⟩, ⟨.polynomial 28, [115, 7, 4], ⟨34, true, (42113/100000)⟩⟩, ⟨.polynomial 31, [110, 7, 16], ⟨235, true, (399241/1000000)⟩⟩, ⟨.polynomial 32, [111, 10, 100], ⟨123, true, (163847/500000)⟩⟩, ⟨.polynomial 33, [112, 19, 6], ⟨239, true, (381427/1000000)⟩⟩, ⟨.polynomial 70, [9, 13, 96], ⟨249, true, (418131/1000000)⟩⟩, ⟨.polynomial 36, [110, 14, 43], ⟨259, true, (187571/500000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (187571/500000)⟩, ⟨249, true, (418131/1000000)⟩, ⟨239, true, (381427/1000000)⟩, ⟨123, true, (163847/500000)⟩, ⟨235, true, (399241/1000000)⟩, ⟨34, true, (42113/100000)⟩, ⟨79, true, (9903/62500)⟩, ⟨168, true, (47299/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨259, true, (187571/500000)⟩, ⟨249, true, (418131/1000000)⟩, ⟨239, true, (381427/1000000)⟩, ⟨123, true, (163847/500000)⟩, ⟨235, true, (399241/1000000)⟩, ⟨34, true, (42113/100000)⟩, ⟨79, true, (9903/62500)⟩, ⟨168, true, (47299/250000)⟩, ⟨578, true, (158129/1000000)⟩, ⟨369, true, (2547/20000)⟩, ⟨346, true, (1769/12500)⟩, ⟨247, true, (166667/1000000)⟩, ⟨126, true, (70847/500000)⟩, ⟨129, true, (58719/500000)⟩, ⟨378, true, (163543/1000000)⟩, ⟨357, true, (32507/200000)⟩, ⟨245, true, (183933/1000000)⟩, ⟨356, true, (88823/500000)⟩, ⟨269, true, (161077/1000000)⟩, ⟨189, true, (150613/500000)⟩, ⟨569, true, (335043/1000000)⟩, ⟨148, true, (169881/500000)⟩, ⟨248, true, (349949/1000000)⟩, ⟨14, true, (17/50)⟩, ⟨45, true, (150601/500000)⟩, ⟨13, true, (350073/1000000)⟩, ⟨25, true, (20411/62500)⟩, ⟨289, true, (712923/1000000)⟩, ⟨35, true, (715401/1000000)⟩, ⟨139, true, (98309/500000)⟩, ⟨18, true, (129791/500000)⟩, ⟨48, true, (259447/1000000)⟩, ⟨37, true, (342041/1000000)⟩, ⟨27, true, (4393/31250)⟩, ⟨579, true, (61839/500000)⟩, ⟨127, true, (24009/125000)⟩, ⟨16, true, (164073/1000000)⟩, ⟨179, true, (57613/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨58, false, (435572083963/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 21, 22, 25, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 52, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [12, 78, 7], ⟨128, true, (42389/100000)⟩⟩, ⟨.polynomial 39, [16, 71, 35], ⟨359, true, (379213/1000000)⟩⟩, ⟨.polynomial 40, [16, 72, 64], ⟨389, true, (349543/1000000)⟩⟩, ⟨.polynomial 41, [3, 64], ⟨59, true, (138841/1000000)⟩⟩, ⟨.polynomial 71, [36, 59], ⟨78, true, (183013/1000000)⟩⟩, ⟨.polynomial 44, [3, 45], ⟨589, true, (141151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 85, 92, 39, 37, 28, 75], ⟨478, true, (77053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 85, 91, 98, 31, 23, 76], ⟨456, true, (151459/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (151459/1000000)⟩, ⟨478, true, (77053/500000)⟩, ⟨589, true, (141151/1000000)⟩, ⟨78, true, (183013/1000000)⟩, ⟨59, true, (138841/1000000)⟩, ⟨389, true, (349543/1000000)⟩, ⟨359, true, (379213/1000000)⟩, ⟨128, true, (42389/100000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 80, 44, 97, 14, 78, 45], ⟨679, true, (105447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 80, 93, 98, 32, 85, 30], ⟨146, true, (377241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [65, 81, 94, 99, 95, 39, 29], ⟨169, true, (76987/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [64, 77, 17, 98, 102, 91, 29], ⟨267, true, (1007/10000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [65, 78, 18, 99, 102, 34, 39], ⟨278, true, (341759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 21, 8, 99, 98, 77, 32], ⟨179, true, (115229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 76, 20, 9, 38, 83, 82], ⟨457, true, (28801/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 25, 95, 98, 41, 43, 39], ⟨56, true, (365269/1000000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (365269/1000000)⟩, ⟨457, true, (28801/250000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨278, true, (341759/1000000)⟩, ⟨267, true, (1007/10000)⟩, ⟨169, true, (76987/500000)⟩, ⟨146, true, (377241/1000000)⟩, ⟨679, true, (105447/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 26, 96, 99, 108, 41, 39], ⟨16, true, (1027/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 27, 97, 100, 96, 32, 2], ⟨567, true, (5299/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 90, 30, 101, 40, 92, 39], ⟨468, true, (82097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 91, 31, 102, 46, 16, 38], ⟨689, true, (18491/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [68, 1, 98, 100, 21, 47], ⟨269, true, (161139/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [67, 86, 56, 100, 101, 13, 11], ⟨467, true, (138891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 88, 92, 97, 94, 12, 11], ⟨167, true, (227/1600)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [63, 85, 93, 37, 48, 53, 108], ⟨17, true, (154349/1000000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (154349/1000000)⟩, ⟨167, true, (227/1600)⟩, ⟨467, true, (138891/1000000)⟩, ⟨269, true, (161139/1000000)⟩, ⟨689, true, (18491/50000)⟩, ⟨468, true, (82097/500000)⟩, ⟨567, true, (5299/50000)⟩, ⟨16, true, (1027/6250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [64, 86, 94, 38, 27, 23, 37], ⟨127, true, (192263/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 87, 95, 39, 27, 52], ⟨279, true, (158473/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [64, 3, 4, 93, 94, 90, 46], ⟨579, true, (30931/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [66, 90, 35, 92, 53, 119, 117], ⟨27, true, (140581/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [67, 91, 36, 93, 56, 53, 116], ⟨37, true, (342193/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 92, 37, 94, 46, 101, 100], ⟨367, true, (102599/1000000)⟩⟩, ⟨.polynomial 46, [52, 89], ⟨48, true, (259911/1000000)⟩⟩, ⟨.polynomial 47, [56, 86], ⟨18, true, (5201/20000)⟩⟩]
def state45 : List Endpoint := [⟨18, true, (5201/20000)⟩, ⟨48, true, (259911/1000000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨37, true, (342193/1000000)⟩, ⟨27, true, (140581/1000000)⟩, ⟨579, true, (30931/250000)⟩, ⟨279, true, (158473/1000000)⟩, ⟨127, true, (192263/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨18, true, (5201/20000)⟩, ⟨48, true, (259911/1000000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨37, true, (342193/1000000)⟩, ⟨27, true, (140581/1000000)⟩, ⟨579, true, (30931/250000)⟩, ⟨279, true, (158473/1000000)⟩, ⟨127, true, (192263/1000000)⟩, ⟨17, true, (154349/1000000)⟩, ⟨269, true, (161139/1000000)⟩, ⟨689, true, (18491/50000)⟩, ⟨468, true, (82097/500000)⟩, ⟨567, true, (5299/50000)⟩, ⟨16, true, (1027/6250)⟩, ⟨56, true, (365269/1000000)⟩, ⟨457, true, (28801/250000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨278, true, (341759/1000000)⟩, ⟨267, true, (1007/10000)⟩, ⟨146, true, (377241/1000000)⟩, ⟨679, true, (105447/1000000)⟩, ⟨478, true, (77053/500000)⟩, ⟨589, true, (141151/1000000)⟩, ⟨59, true, (138841/1000000)⟩, ⟨235, true, (399241/1000000)⟩, ⟨34, true, (42113/100000)⟩, ⟨369, true, (2547/20000)⟩, ⟨247, true, (166667/1000000)⟩, ⟨129, true, (58719/500000)⟩, ⟨189, true, (150613/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535878632109/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 36, 37, 41, 43, 45, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [29, 32], ⟨139, true, (98317/500000)⟩⟩, ⟨.polynomial 49, [3, 13], ⟨35, true, (715429/1000000)⟩⟩, ⟨.polynomial 50, [20, 22], ⟨289, true, (712997/1000000)⟩⟩, ⟨.polynomial 51, [7, 80, 73], ⟨25, true, (326581/1000000)⟩⟩, ⟨.polynomial 53, [84, 17, 67], ⟨13, true, (4379/12500)⟩⟩, ⟨.polynomial 54, [83, 82, 20], ⟨45, true, (75301/250000)⟩⟩, ⟨.polynomial 55, [84, 14, 64], ⟨14, true, (340349/1000000)⟩⟩, ⟨.polynomial 56, [81, 25, 9], ⟨237, true, (296299/1000000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (296299/1000000)⟩, ⟨14, true, (340349/1000000)⟩, ⟨45, true, (75301/250000)⟩, ⟨13, true, (4379/12500)⟩, ⟨25, true, (326581/1000000)⟩, ⟨289, true, (712997/1000000)⟩, ⟨35, true, (715429/1000000)⟩, ⟨139, true, (98317/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [82, 17, 34], ⟨239, true, (381489/1000000)⟩⟩, ⟨.polynomial 57, [80, 78, 20], ⟨248, true, (175097/500000)⟩⟩, ⟨.polynomial 73, [37, 16, 67], ⟨249, true, (20907/50000)⟩⟩, ⟨.polynomial 60, [69, 32, 65], ⟨148, true, (170053/500000)⟩⟩, ⟨.polynomial 74, [24, 17, 32], ⟨569, true, (335151/1000000)⟩⟩, ⟨.polynomial 61, [67, 29, 66], ⟨189, true, (301229/1000000)⟩⟩, ⟨.polynomial 62, [12, 90, 9, 37, 59], ⟨15, true, (69679/500000)⟩⟩, ⟨.polynomial 2, [98, 12, 96, 43, 51], ⟨29, true, (119891/1000000)⟩⟩]
def state47 : List Endpoint := [⟨29, true, (119891/1000000)⟩, ⟨15, true, (69679/500000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨569, true, (335151/1000000)⟩, ⟨148, true, (170053/500000)⟩, ⟨249, true, (20907/50000)⟩, ⟨248, true, (175097/500000)⟩, ⟨239, true, (381489/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 3, [87, 13, 5, 85, 56], ⟨269, true, (161151/1000000)⟩⟩, ⟨.polynomial 7, [15, 80, 97, 81, 64], ⟨356, true, (3553/20000)⟩⟩, ⟨.polynomial 75, [14, 86, 12, 42, 66], ⟨245, true, (22993/125000)⟩⟩, ⟨.polynomial 10, [22, 89, 96, 11, 70], ⟨357, true, (20323/125000)⟩⟩, ⟨.polynomial 11, [12, 73, 37, 81, 55], ⟨378, true, (32719/200000)⟩⟩, ⟨.polynomial 64, [11, 43, 18, 81, 58], ⟨489, true, (28129/200000)⟩⟩, ⟨.polynomial 13, [6, 8, 98, 19, 65], ⟨129, true, (117457/1000000)⟩⟩, ⟨.polynomial 14, [14, 76, 20, 84, 55], ⟨279, true, (158493/1000000)⟩⟩]
def state48 : List Endpoint := [⟨279, true, (158493/1000000)⟩, ⟨129, true, (117457/1000000)⟩, ⟨489, true, (28129/200000)⟩, ⟨378, true, (32719/200000)⟩, ⟨357, true, (20323/125000)⟩, ⟨245, true, (22993/125000)⟩, ⟨356, true, (3553/20000)⟩, ⟨269, true, (161151/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 15, [96, 104, 43, 108, 95, 19, 73], ⟨126, true, (141823/1000000)⟩⟩, ⟨.polynomial 65, [6, 100, 85, 107, 15, 39, 62], ⟨46, true, (9337/50000)⟩⟩, ⟨.polynomial 18, [94, 108, 20, 100, 24, 97, 75], ⟨256, true, (64299/500000)⟩⟩, ⟨.polynomial 66, [52, 97, 95, 31, 21, 19, 75], ⟨247, true, (166753/1000000)⟩⟩, ⟨.polynomial 67, [95, 97, 47, 101, 91, 18, 64], ⟨346, true, (8853/62500)⟩⟩, ⟨.polynomial 21, [15, 103, 26, 92, 6, 91, 65], ⟨369, true, (127361/1000000)⟩⟩, ⟨.polynomial 68, [20, 35, 8, 100, 27, 45, 69], ⟨578, true, (31641/200000)⟩⟩, ⟨.polynomial 69, [26, 41, 30, 106, 107, 93, 76], ⟨168, true, (23669/125000)⟩⟩]
def state49 : List Endpoint := [⟨168, true, (23669/125000)⟩, ⟨578, true, (31641/200000)⟩, ⟨369, true, (127361/1000000)⟩, ⟨346, true, (8853/62500)⟩, ⟨247, true, (166753/1000000)⟩, ⟨256, true, (64299/500000)⟩, ⟨46, true, (9337/50000)⟩, ⟨126, true, (141823/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 26, [30, 48, 17, 93, 27, 37, 65], ⟨79, true, (158517/1000000)⟩⟩, ⟨.polynomial 28, [113, 7, 4], ⟨34, true, (105347/250000)⟩⟩, ⟨.polynomial 31, [108, 7, 16], ⟨235, true, (24953/62500)⟩⟩, ⟨.polynomial 32, [109, 10, 98], ⟨123, true, (327823/1000000)⟩⟩, ⟨.polynomial 33, [110, 19, 6], ⟨239, true, (47689/125000)⟩⟩, ⟨.polynomial 70, [9, 13, 94], ⟨249, true, (209123/500000)⟩⟩, ⟨.polynomial 36, [108, 14, 43], ⟨259, true, (375217/1000000)⟩⟩, ⟨.polynomial 37, [14, 108, 7], ⟨128, true, (16967/40000)⟩⟩]
def state50 : List Endpoint := [⟨128, true, (16967/40000)⟩, ⟨259, true, (375217/1000000)⟩, ⟨249, true, (209123/500000)⟩, ⟨239, true, (47689/125000)⟩, ⟨123, true, (327823/1000000)⟩, ⟨235, true, (24953/62500)⟩, ⟨34, true, (105347/250000)⟩, ⟨79, true, (158517/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨128, true, (16967/40000)⟩, ⟨259, true, (375217/1000000)⟩, ⟨249, true, (209123/500000)⟩, ⟨239, true, (47689/125000)⟩, ⟨123, true, (327823/1000000)⟩, ⟨235, true, (24953/62500)⟩, ⟨34, true, (105347/250000)⟩, ⟨79, true, (158517/1000000)⟩, ⟨578, true, (31641/200000)⟩, ⟨369, true, (127361/1000000)⟩, ⟨346, true, (8853/62500)⟩, ⟨247, true, (166753/1000000)⟩, ⟨126, true, (141823/1000000)⟩, ⟨129, true, (117457/1000000)⟩, ⟨378, true, (32719/200000)⟩, ⟨357, true, (20323/125000)⟩, ⟨245, true, (22993/125000)⟩, ⟨269, true, (161151/1000000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨569, true, (335151/1000000)⟩, ⟨148, true, (170053/500000)⟩, ⟨248, true, (175097/500000)⟩, ⟨14, true, (340349/1000000)⟩, ⟨45, true, (75301/250000)⟩, ⟨13, true, (4379/12500)⟩, ⟨25, true, (326581/1000000)⟩, ⟨289, true, (712997/1000000)⟩, ⟨35, true, (715429/1000000)⟩, ⟨139, true, (98317/500000)⟩, ⟨18, true, (5201/20000)⟩, ⟨48, true, (259911/1000000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨37, true, (342193/1000000)⟩, ⟨27, true, (140581/1000000)⟩, ⟨579, true, (30931/250000)⟩, ⟨127, true, (192263/1000000)⟩, ⟨16, true, (1027/6250)⟩, ⟨179, true, (115229/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 19, 20, 21, 23, 26, 27, 28, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 53, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 39, [15, 69, 34], ⟨359, true, (94827/250000)⟩⟩, ⟨.polynomial 40, [15, 70, 62], ⟨389, true, (69919/200000)⟩⟩, ⟨.polynomial 41, [3, 62], ⟨59, true, (138869/1000000)⟩⟩, ⟨.polynomial 71, [35, 57], ⟨78, true, (36619/200000)⟩⟩, ⟨.polynomial 44, [3, 44], ⟨589, true, (141187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 82, 89, 38, 35, 26, 73], ⟨478, true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 82, 88, 95, 29, 22, 74], ⟨456, true, (151461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 78, 43, 94, 14, 76, 44], ⟨679, true, (105457/1000000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (105457/1000000)⟩, ⟨456, true, (151461/1000000)⟩, ⟨478, true, (4819/31250)⟩, ⟨589, true, (141187/1000000)⟩, ⟨78, true, (36619/200000)⟩, ⟨59, true, (138869/1000000)⟩, ⟨389, true, (69919/200000)⟩, ⟨359, true, (94827/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 78, 90, 95, 30, 82, 28], ⟨146, true, (377519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [63, 79, 91, 96, 92, 37, 27], ⟨169, true, (76989/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [62, 75, 17, 95, 99, 88, 27], ⟨267, true, (100709/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [63, 76, 18, 96, 99, 32, 37], ⟨278, true, (17091/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [63, 73, 19, 8, 35, 80, 79], ⟨457, true, (23041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 23, 91, 94, 38, 40, 36], ⟨56, true, (2283/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [64, 24, 92, 95, 104, 38, 36], ⟨16, true, (41101/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 25, 93, 96, 92, 30, 2], ⟨567, true, (105987/1000000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (105987/1000000)⟩, ⟨16, true, (41101/250000)⟩, ⟨56, true, (2283/6250)⟩, ⟨457, true, (23041/200000)⟩, ⟨278, true, (17091/50000)⟩, ⟨267, true, (100709/1000000)⟩, ⟨169, true, (76989/500000)⟩, ⟨146, true, (377519/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 87, 28, 97, 37, 88, 36], ⟨468, true, (164277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [66, 88, 29, 98, 43, 15, 35], ⟨689, true, (369853/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [66, 1, 94, 96, 20, 44], ⟨269, true, (80583/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [65, 83, 54, 96, 97, 12, 10], ⟨467, true, (138937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 85, 89, 93, 91, 11, 10], ⟨167, true, (35477/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 82, 90, 35, 45, 50, 104], ⟨17, true, (154453/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [62, 83, 91, 36, 26, 22, 35], ⟨127, true, (12021/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 84, 92, 37, 26, 49], ⟨279, true, (4953/31250)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (4953/31250)⟩, ⟨127, true, (12021/62500)⟩, ⟨17, true, (154453/1000000)⟩, ⟨167, true, (35477/250000)⟩, ⟨467, true, (138937/1000000)⟩, ⟨269, true, (80583/500000)⟩, ⟨689, true, (369853/1000000)⟩, ⟨468, true, (164277/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [62, 3, 4, 90, 91, 87, 43], ⟨579, true, (123737/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 87, 33, 89, 52, 49, 111], ⟨37, true, (342251/1000000)⟩⟩, ⟨.polynomial 46, [47, 84], ⟨48, true, (260093/1000000)⟩⟩, ⟨.polynomial 47, [51, 81], ⟨18, true, (130117/500000)⟩⟩, ⟨.polynomial 48, [46, 68], ⟨139, true, (49159/250000)⟩⟩, ⟨.polynomial 49, [60, 13], ⟨35, true, (178859/250000)⟩⟩, ⟨.polynomial 50, [19, 22], ⟨289, true, (89127/125000)⟩⟩, ⟨.polynomial 53, [118, 16, 102], ⟨13, true, (87601/250000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (87601/250000)⟩, ⟨289, true, (89127/125000)⟩, ⟨35, true, (178859/250000)⟩, ⟨139, true, (49159/250000)⟩, ⟨18, true, (130117/500000)⟩, ⟨48, true, (260093/1000000)⟩, ⟨37, true, (342251/1000000)⟩, ⟨579, true, (123737/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨13, true, (87601/250000)⟩, ⟨289, true, (89127/125000)⟩, ⟨35, true, (178859/250000)⟩, ⟨139, true, (49159/250000)⟩, ⟨18, true, (130117/500000)⟩, ⟨48, true, (260093/1000000)⟩, ⟨37, true, (342251/1000000)⟩, ⟨579, true, (123737/1000000)⟩, ⟨279, true, (4953/31250)⟩, ⟨127, true, (12021/62500)⟩, ⟨17, true, (154453/1000000)⟩, ⟨269, true, (80583/500000)⟩, ⟨689, true, (369853/1000000)⟩, ⟨468, true, (164277/1000000)⟩, ⟨567, true, (105987/1000000)⟩, ⟨16, true, (41101/250000)⟩, ⟨56, true, (2283/6250)⟩, ⟨457, true, (23041/200000)⟩, ⟨278, true, (17091/50000)⟩, ⟨267, true, (100709/1000000)⟩, ⟨146, true, (377519/1000000)⟩, ⟨679, true, (105457/1000000)⟩, ⟨478, true, (4819/31250)⟩, ⟨589, true, (141187/1000000)⟩, ⟨59, true, (138869/1000000)⟩, ⟨235, true, (24953/62500)⟩, ⟨34, true, (105347/250000)⟩, ⟨369, true, (127361/1000000)⟩, ⟨247, true, (166753/1000000)⟩, ⟨129, true, (117457/1000000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨25, true, (326581/1000000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨27, true, (140581/1000000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 37, 38, 41, 43, 45, 50, 57, 63, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 54, [82, 81, 17], ⟨45, true, (60241/200000)⟩⟩, ⟨.polynomial 55, [83, 11, 64], ⟨14, true, (340453/1000000)⟩⟩, ⟨.polynomial 56, [80, 21, 34], ⟨237, true, (74077/250000)⟩⟩, ⟨.polynomial 72, [81, 14, 30], ⟨239, true, (381527/1000000)⟩⟩, ⟨.polynomial 57, [79, 77, 17], ⟨248, true, (350277/1000000)⟩⟩, ⟨.polynomial 73, [33, 13, 67], ⟨249, true, (418249/1000000)⟩⟩, ⟨.polynomial 60, [69, 28, 65], ⟨148, true, (21263/62500)⟩⟩, ⟨.polynomial 74, [21, 14, 28], ⟨569, true, (335181/1000000)⟩⟩]
def state55 : List Endpoint := [⟨569, true, (335181/1000000)⟩, ⟨148, true, (21263/62500)⟩, ⟨249, true, (418249/1000000)⟩, ⟨248, true, (350277/1000000)⟩, ⟨239, true, (381527/1000000)⟩, ⟨237, true, (74077/250000)⟩, ⟨14, true, (340453/1000000)⟩, ⟨45, true, (60241/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [10, 88, 8, 32, 58], ⟨15, true, (27877/200000)⟩⟩, ⟨.polynomial 2, [96, 10, 94, 38, 50], ⟨29, true, (119899/1000000)⟩⟩, ⟨.polynomial 3, [85, 11, 4, 83, 55], ⟨269, true, (161169/1000000)⟩⟩, ⟨.polynomial 75, [42, 83, 10, 36, 64], ⟨245, true, (91973/500000)⟩⟩, ⟨.polynomial 10, [18, 86, 93, 9, 68], ⟨357, true, (162601/1000000)⟩⟩, ⟨.polynomial 11, [10, 71, 31, 79, 53], ⟨378, true, (163613/1000000)⟩⟩, ⟨.polynomial 64, [9, 37, 15, 79, 56], ⟨489, true, (140677/1000000)⟩⟩, ⟨.polynomial 13, [5, 45, 95, 16, 63], ⟨129, true, (58731/500000)⟩⟩]
def state56 : List Endpoint := [⟨129, true, (58731/500000)⟩, ⟨489, true, (140677/1000000)⟩, ⟨378, true, (163613/1000000)⟩, ⟨357, true, (162601/1000000)⟩, ⟨245, true, (91973/500000)⟩, ⟨269, true, (161169/1000000)⟩, ⟨29, true, (119899/1000000)⟩, ⟨15, true, (27877/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [12, 74, 17, 82, 53], ⟨279, true, (158501/1000000)⟩⟩, ⟨.polynomial 15, [93, 101, 37, 105, 92, 17, 71], ⟨126, true, (17733/125000)⟩⟩, ⟨.polynomial 65, [6, 97, 83, 104, 13, 34, 60], ⟨46, true, (93391/500000)⟩⟩, ⟨.polynomial 66, [45, 93, 91, 52, 18, 16, 72], ⟨247, true, (2606/15625)⟩⟩, ⟨.polynomial 67, [91, 93, 40, 97, 88, 15, 61], ⟨346, true, (141689/1000000)⟩⟩, ⟨.polynomial 21, [51, 99, 22, 89, 5, 88, 62], ⟨369, true, (127363/1000000)⟩⟩, ⟨.polynomial 68, [17, 29, 7, 96, 23, 39, 66], ⟨578, true, (158229/1000000)⟩⟩, ⟨.polynomial 69, [23, 35, 26, 102, 103, 90, 73], ⟨168, true, (47351/250000)⟩⟩]
def state57 : List Endpoint := [⟨168, true, (47351/250000)⟩, ⟨578, true, (158229/1000000)⟩, ⟨369, true, (127363/1000000)⟩, ⟨346, true, (141689/1000000)⟩, ⟨247, true, (2606/15625)⟩, ⟨46, true, (93391/500000)⟩, ⟨126, true, (17733/125000)⟩, ⟨279, true, (158501/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 26, [26, 58, 15, 90, 24, 31, 62], ⟨79, true, (79269/500000)⟩⟩, ⟨.polynomial 28, [109, 6, 4], ⟨34, true, (421471/1000000)⟩⟩, ⟨.polynomial 32, [104, 8, 94], ⟨123, true, (40983/125000)⟩⟩, ⟨.polynomial 70, [7, 10, 89], ⟨249, true, (83657/200000)⟩⟩, ⟨.polynomial 36, [102, 11, 35], ⟨259, true, (187619/500000)⟩⟩, ⟨.polynomial 37, [11, 102, 5], ⟨128, true, (106067/250000)⟩⟩, ⟨.polynomial 40, [16, 96, 88], ⟨389, true, (349613/1000000)⟩⟩, ⟨.polynomial 41, [2, 88], ⟨59, true, (138877/1000000)⟩⟩]
def state58 : List Endpoint := [⟨59, true, (138877/1000000)⟩, ⟨389, true, (349613/1000000)⟩, ⟨128, true, (106067/250000)⟩, ⟨259, true, (187619/500000)⟩, ⟨249, true, (83657/200000)⟩, ⟨123, true, (40983/125000)⟩, ⟨34, true, (421471/1000000)⟩, ⟨79, true, (79269/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨59, true, (138877/1000000)⟩, ⟨389, true, (349613/1000000)⟩, ⟨128, true, (106067/250000)⟩, ⟨249, true, (83657/200000)⟩, ⟨123, true, (40983/125000)⟩, ⟨34, true, (421471/1000000)⟩, ⟨79, true, (79269/500000)⟩, ⟨578, true, (158229/1000000)⟩, ⟨369, true, (127363/1000000)⟩, ⟨346, true, (141689/1000000)⟩, ⟨126, true, (17733/125000)⟩, ⟨129, true, (58731/500000)⟩, ⟨378, true, (163613/1000000)⟩, ⟨357, true, (162601/1000000)⟩, ⟨245, true, (91973/500000)⟩, ⟨269, true, (161169/1000000)⟩, ⟨569, true, (335181/1000000)⟩, ⟨148, true, (21263/62500)⟩, ⟨248, true, (350277/1000000)⟩, ⟨14, true, (340453/1000000)⟩, ⟨45, true, (60241/200000)⟩, ⟨13, true, (87601/250000)⟩, ⟨289, true, (89127/125000)⟩, ⟨35, true, (178859/250000)⟩, ⟨139, true, (49159/250000)⟩, ⟨18, true, (130117/500000)⟩, ⟨48, true, (260093/1000000)⟩, ⟨127, true, (12021/62500)⟩, ⟨16, true, (41101/250000)⟩, ⟨457, true, (23041/200000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨27, true, (140581/1000000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨28, false, (475880043309/1000000000000)⟩, ⟨27, false, (365224327169/1000000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 14, 16, 18, 19, 20, 21, 24, 25, 27, 30, 31, 32, 33, 34, 35, 36, 37, 41, 47, 49, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 73, 80, 32, 26, 18, 64], ⟨478, true, (77123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 73, 79, 86, 21, 15, 65], ⟨456, true, (75731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 69, 30, 85, 8, 67, 35], ⟨679, true, (5273/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 69, 81, 86, 22, 73, 20], ⟨146, true, (377601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [54, 70, 82, 87, 83, 28, 34], ⟨169, true, (153979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [53, 66, 11, 86, 90, 79, 20], ⟨267, true, (100711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [54, 67, 12, 87, 90, 24, 28], ⟨278, true, (4273/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [53, 16, 81, 84, 93, 28, 26], ⟨16, true, (164431/1000000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (164431/1000000)⟩, ⟨278, true, (4273/12500)⟩, ⟨267, true, (100711/1000000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨146, true, (377601/1000000)⟩, ⟨679, true, (5273/50000)⟩, ⟨456, true, (75731/500000)⟩, ⟨478, true, (77123/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 17, 82, 85, 81, 21, 37], ⟨567, true, (105989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 76, 19, 86, 27, 77, 26], ⟨468, true, (164303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [55, 77, 20, 87, 32, 11, 40], ⟨689, true, (184931/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [55, 1, 83, 85, 14, 33], ⟨269, true, (80587/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [54, 72, 39, 85, 86, 10, 8], ⟨467, true, (138951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 74, 78, 82, 80, 9, 8], ⟨167, true, (141917/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [50, 71, 79, 26, 35, 39, 93], ⟨17, true, (38623/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [51, 72, 80, 27, 19, 17, 26], ⟨127, true, (192359/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (192359/1000000)⟩, ⟨17, true, (38623/250000)⟩, ⟨167, true, (141917/1000000)⟩, ⟨467, true, (138951/1000000)⟩, ⟨269, true, (80587/500000)⟩, ⟨689, true, (184931/500000)⟩, ⟨468, true, (164303/1000000)⟩, ⟨567, true, (105989/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [50, 2, 3, 78, 79, 75, 32], ⟨579, true, (123741/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 75, 24, 77, 40, 38, 99], ⟨37, true, (34227/100000)⟩⟩, ⟨.polynomial 46, [36, 72], ⟨48, true, (130077/500000)⟩⟩, ⟨.polynomial 47, [40, 69], ⟨18, true, (32537/125000)⟩⟩, ⟨.polynomial 49, [51, 11], ⟨35, true, (357719/500000)⟩⟩, ⟨.polynomial 50, [15, 18], ⟨289, true, (713021/1000000)⟩⟩, ⟨.polynomial 53, [105, 14, 89], ⟨13, true, (350431/1000000)⟩⟩, ⟨.polynomial 55, [104, 8, 85], ⟨14, true, (85123/250000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (85123/250000)⟩, ⟨13, true, (350431/1000000)⟩, ⟨289, true, (713021/1000000)⟩, ⟨35, true, (357719/500000)⟩, ⟨18, true, (32537/125000)⟩, ⟨48, true, (130077/500000)⟩, ⟨37, true, (34227/100000)⟩, ⟨579, true, (123741/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [101, 18, 55], ⟨237, true, (29631/100000)⟩⟩, ⟨.polynomial 72, [102, 13, 33], ⟨239, true, (381537/1000000)⟩⟩, ⟨.polynomial 57, [100, 98, 16], ⟨248, true, (350303/1000000)⟩⟩, ⟨.polynomial 60, [89, 26, 85], ⟨148, true, (170123/500000)⟩⟩, ⟨.polynomial 74, [19, 11, 25], ⟨569, true, (33519/100000)⟩⟩, ⟨.polynomial 62, [8, 108, 6, 29, 78], ⟨15, true, (139393/1000000)⟩⟩, ⟨.polynomial 2, [116, 8, 114, 41, 70], ⟨29, true, (59951/500000)⟩⟩, ⟨.polynomial 10, [13, 104, 111, 6, 86], ⟨357, true, (81303/500000)⟩⟩]
def state62 : List Endpoint := [⟨357, true, (81303/500000)⟩, ⟨29, true, (59951/500000)⟩, ⟨15, true, (139393/1000000)⟩, ⟨569, true, (33519/100000)⟩, ⟨148, true, (170123/500000)⟩, ⟨248, true, (350303/1000000)⟩, ⟨239, true, (381537/1000000)⟩, ⟨237, true, (29631/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨357, true, (81303/500000)⟩, ⟨29, true, (59951/500000)⟩, ⟨15, true, (139393/1000000)⟩, ⟨569, true, (33519/100000)⟩, ⟨148, true, (170123/500000)⟩, ⟨248, true, (350303/1000000)⟩, ⟨239, true, (381537/1000000)⟩, ⟨237, true, (29631/100000)⟩, ⟨14, true, (85123/250000)⟩, ⟨13, true, (350431/1000000)⟩, ⟨289, true, (713021/1000000)⟩, ⟨35, true, (357719/500000)⟩, ⟨18, true, (32537/125000)⟩, ⟨48, true, (130077/500000)⟩, ⟨579, true, (123741/1000000)⟩, ⟨127, true, (192359/1000000)⟩, ⟨689, true, (184931/500000)⟩, ⟨16, true, (164431/1000000)⟩, ⟨278, true, (4273/12500)⟩, ⟨267, true, (100711/1000000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨146, true, (377601/1000000)⟩, ⟨456, true, (75731/500000)⟩, ⟨34, true, (421471/1000000)⟩, ⟨45, true, (60241/200000)⟩, ⟨139, true, (49159/250000)⟩, ⟨457, true, (23041/200000)⟩, ⟨189, true, (301229/1000000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨27, true, (140581/1000000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨279, false, (362721/1000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨248, false, (652776204971/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨89, false, (436002160351/500000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨13, false, (16376471673/25000000000)⟩, ⟨35, false, (218811/250000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨25, false, (12887653627/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨345, true, (31189/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 24, 25, 26, 27, 28, 30, 37, 52, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 11, [7, 52, 18, 60, 36], ⟨378, true, (81809/500000)⟩⟩, ⟨.polynomial 13, [2, 28, 75, 11, 45], ⟨129, true, (117463/1000000)⟩⟩, ⟨.polynomial 14, [8, 54, 12, 62, 35], ⟨279, true, (19813/125000)⟩⟩, ⟨.polynomial 15, [73, 81, 24, 85, 72, 12, 53], ⟨126, true, (35469/250000)⟩⟩, ⟨.polynomial 66, [27, 72, 70, 33, 28, 11, 53], ⟨247, true, (166793/1000000)⟩⟩, ⟨.polynomial 67, [70, 72, 26, 76, 67, 10, 42], ⟨346, true, (141701/1000000)⟩⟩, ⟨.polynomial 69, [15, 22, 31, 79, 80, 67, 52], ⟨168, true, (9471/50000)⟩⟩, ⟨.polynomial 26, [18, 37, 9, 67, 16, 21, 41], ⟨79, true, (9909/62500)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (9909/62500)⟩, ⟨168, true, (9471/50000)⟩, ⟨346, true, (141701/1000000)⟩, ⟨247, true, (166793/1000000)⟩, ⟨126, true, (35469/250000)⟩, ⟨279, true, (19813/125000)⟩, ⟨129, true, (117463/1000000)⟩, ⟨378, true, (81809/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 32, [80, 4, 70], ⟨123, true, (81969/250000)⟩⟩, ⟨.polynomial 70, [4, 6, 65], ⟨249, true, (418297/1000000)⟩⟩, ⟨.polynomial 36, [78, 7, 24], ⟨259, true, (75049/200000)⟩⟩, ⟨.polynomial 37, [7, 78, 4], ⟨128, true, (53037/125000)⟩⟩, ⟨.polynomial 39, [12, 72, 26], ⟨359, true, (379347/1000000)⟩⟩, ⟨.polynomial 41, [2, 64], ⟨59, true, (434/3125)⟩⟩, ⟨.polynomial 44, [1, 47], ⟨589, true, (141201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 83, 90, 44, 28, 20, 74], ⟨478, true, (154259/1000000)⟩⟩]
def state64 : List Endpoint := [⟨478, true, (154259/1000000)⟩, ⟨589, true, (141201/1000000)⟩, ⟨59, true, (434/3125)⟩, ⟨359, true, (379347/1000000)⟩, ⟨128, true, (53037/125000)⟩, ⟨259, true, (75049/200000)⟩, ⟨249, true, (418297/1000000)⟩, ⟨123, true, (81969/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 78, 33, 94, 8, 76, 46], ⟨679, true, (105461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 78, 90, 95, 25, 82, 21], ⟨146, true, (11801/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 12, 87, 90, 99, 27, 26], ⟨16, true, (4111/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 13, 88, 91, 87, 19, 45], ⟨567, true, (10599/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 82, 16, 92, 25, 83, 24], ⟨468, true, (164313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [62, 0, 88, 90, 11, 31], ⟨269, true, (161177/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 77, 37, 90, 91, 44, 4], ⟨467, true, (138957/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 79, 83, 87, 85, 5, 43], ⟨167, true, (141921/1000000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (141921/1000000)⟩, ⟨467, true, (138957/1000000)⟩, ⟨269, true, (161177/1000000)⟩, ⟨468, true, (164313/1000000)⟩, ⟨567, true, (10599/100000)⟩, ⟨16, true, (4111/25000)⟩, ⟨146, true, (11801/31250)⟩, ⟨679, true, (105461/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨167, true, (141921/1000000)⟩, ⟨467, true, (138957/1000000)⟩, ⟨269, true, (161177/1000000)⟩, ⟨468, true, (164313/1000000)⟩, ⟨567, true, (10599/100000)⟩, ⟨16, true, (4111/25000)⟩, ⟨146, true, (11801/31250)⟩, ⟨679, true, (105461/1000000)⟩, ⟨478, true, (154259/1000000)⟩, ⟨589, true, (141201/1000000)⟩, ⟨59, true, (434/3125)⟩, ⟨128, true, (53037/125000)⟩, ⟨123, true, (81969/250000)⟩, ⟨129, true, (117463/1000000)⟩, ⟨378, true, (81809/500000)⟩, ⟨569, true, (33519/100000)⟩, ⟨13, true, (350431/1000000)⟩, ⟨18, true, (32537/125000)⟩, ⟨267, true, (100711/1000000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨456, true, (75731/500000)⟩, ⟨457, true, (23041/200000)⟩, ⟨367, true, (102599/1000000)⟩, ⟨179, true, (115229/1000000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨389, false, (642216244567/1000000000000)⟩, ⟨135, false, (218811/250000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨128, false, (103295472071/125000000000)⟩, ⟨258, false, (205727583313/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨249, false, (875743/1000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨39, false, (413227679393/500000000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨34, false, (103178709717/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106241/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 22, 23, 27, 33, 36, 43, 44, 46, 50, 52, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 69, 70, 71, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [26, 39, 47, 14, 16, 17, 60], ⟨17, true, (30901/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [27, 40, 48, 15, 13, 12, 14], ⟨127, true, (38473/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 2, 3, 46, 47, 43, 17], ⟨579, true, (61871/500000)⟩⟩, ⟨.polynomial 49, [25, 7], ⟨35, true, (715439/1000000)⟩⟩, ⟨.polynomial 50, [22, 11], ⟨289, true, (356511/500000)⟩⟩, ⟨.polynomial 53, [69, 10, 54], ⟨13, true, (8761/25000)⟩⟩, ⟨.polynomial 55, [68, 5, 50], ⟨14, true, (68101/200000)⟩⟩, ⟨.polynomial 57, [62, 60, 10], ⟨248, true, (350313/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (350313/1000000)⟩, ⟨14, true, (68101/200000)⟩, ⟨13, true, (8761/25000)⟩, ⟨289, true, (356511/500000)⟩, ⟨35, true, (715439/1000000)⟩, ⟨579, true, (61871/500000)⟩, ⟨127, true, (38473/200000)⟩, ⟨17, true, (30901/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 60, [52, 16, 48], ⟨148, true, (340259/1000000)⟩⟩, ⟨.polynomial 74, [13, 6, 16], ⟨569, true, (335193/1000000)⟩⟩, ⟨.polynomial 62, [6, 70, 4, 20, 46], ⟨15, true, (34849/250000)⟩⟩, ⟨.polynomial 64, [3, 20, 6, 57, 41], ⟨489, true, (14069/100000)⟩⟩, ⟨.polynomial 15, [68, 76, 18, 80, 67, 6, 50], ⟨126, true, (3547/25000)⟩⟩, ⟨.polynomial 67, [65, 66, 19, 70, 62, 5, 42], ⟨346, true, (70853/500000)⟩⟩, ⟨.polynomial 68, [6, 11, 2, 68, 9, 35, 46], ⟨578, true, (79119/500000)⟩⟩, ⟨.polynomial 26, [11, 38, 4, 62, 9, 12, 42], ⟨79, true, (79273/500000)⟩⟩]
def state67 : List Endpoint := [⟨79, true, (79273/500000)⟩, ⟨578, true, (79119/500000)⟩, ⟨346, true, (70853/500000)⟩, ⟨126, true, (3547/25000)⟩, ⟨489, true, (14069/100000)⟩, ⟨15, true, (34849/250000)⟩, ⟨569, true, (335193/1000000)⟩, ⟨148, true, (340259/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨79, true, (79273/500000)⟩, ⟨578, true, (79119/500000)⟩, ⟨346, true, (70853/500000)⟩, ⟨126, true, (3547/25000)⟩, ⟨569, true, (335193/1000000)⟩, ⟨148, true, (340259/1000000)⟩, ⟨248, true, (350313/1000000)⟩, ⟨14, true, (68101/200000)⟩, ⟨13, true, (8761/25000)⟩, ⟨35, true, (715439/1000000)⟩, ⟨127, true, (38473/200000)⟩, ⟨269, true, (161177/1000000)⟩, ⟨567, true, (10599/100000)⟩, ⟨679, true, (105461/1000000)⟩, ⟨169, true, (153979/1000000)⟩, ⟨456, true, (75731/500000)⟩, ⟨146, false, (91581/125000)⟩, ⟨158, false, (102510147669/125000000000)⟩, ⟨349, false, (205052247351/250000000000)⟩, ⟨125, false, (820689714879/1000000000000)⟩, ⟨123, false, (657987022881/1000000000000)⟩, ⟨234, false, (164324216457/250000000000)⟩, ⟨49, false, (51383298731/62500000000)⟩, ⟨38, false, (237814714463/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11196428441/50000000000)⟩, ⟨134, true, (106241/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 14, 18, 20, 23, 35, 36, 40, 41, 44, 47, 49, 50, 51, 53, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [23, 31, 40, 45, 7, 35, 5], ⟨146, true, (188821/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [23, 28, 1, 44, 48, 39, 12], ⟨267, true, (12589/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [23, 4, 40, 41, 50, 10, 9], ⟨16, true, (164443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [23, 35, 6, 42, 9, 36, 8], ⟨468, true, (41079/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [23, 30, 14, 41, 42, 19, 3], ⟨467, true, (69479/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [23, 32, 35, 39, 37, 4, 19], ⟨167, true, (70961/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 0, 1, 34, 35, 31, 10], ⟨579, true, (123743/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [24, 31, 8, 33, 16, 15, 51], ⟨37, true, (171139/500000)⟩⟩]
def state68 : List Endpoint := [⟨37, true, (171139/500000)⟩, ⟨579, true, (123743/1000000)⟩, ⟨167, true, (70961/500000)⟩, ⟨467, true, (69479/500000)⟩, ⟨468, true, (41079/250000)⟩, ⟨16, true, (164443/1000000)⟩, ⟨267, true, (12589/125000)⟩, ⟨146, true, (188821/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨37, true, (171139/500000)⟩, ⟨579, true, (123743/1000000)⟩, ⟨468, true, (41079/250000)⟩, ⟨16, true, (164443/1000000)⟩, ⟨267, true, (12589/125000)⟩, ⟨35, true, (715439/1000000)⟩, ⟨567, true, (10599/100000)⟩, ⟨679, true, (105461/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 4, 5, 6, 17, 20, 21, 32, 33, 36, 38, 40, 41, 44, 46, 47, 48, 49, 50, 52, 53, 54, 56] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 50, [4, 7], ⟨289, true, (713023/1000000)⟩⟩, ⟨.polynomial 53, [22, 4, 13], ⟨13, true, (350443/1000000)⟩⟩, ⟨.polynomial 57, [17, 16, 4], ⟨248, true, (87579/250000)⟩⟩, ⟨.polynomial 74, [9, 4, 10], ⟨569, true, (167597/500000)⟩⟩]
def state69 : List Endpoint := [⟨569, true, (167597/500000)⟩, ⟨248, true, (87579/250000)⟩, ⟨13, true, (350443/1000000)⟩, ⟨289, true, (713023/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-715439/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-350443/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-87579/250000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-713023/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-167597/500000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-105461/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-171139/500000),[])]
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
def factor26 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [((674661602569/876163000000),[]), (-1,[6]), (-1,[7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨35, true, (715439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((715439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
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
  · have he := hb (⟨289, true, (713023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((713023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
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
  · have he := hb (⟨569, true, (167597/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((167597/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨679, true, (105461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((105461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (171139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((171139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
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
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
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
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]

def terminalBox : Box := [((32127/250000),(472709/1000000)), ((31139/250000),(215573/500000)), ((309661/500000),(217363/250000)), ((558151/1000000),(217363/250000)), ((558151/1000000),(217363/250000)), ((124677/200000),(218789/250000)), ((373757/1000000),(39279/62500)), ((28311/200000),(37881/100000)), ((291099/1000000),(243489/500000)), ((463557/1000000),(153269/200000)), ((837549/1000000),1), ((158007/1000000),(470241/1000000)), ((31139/250000),(14293/40000)), ((407221/500000),1)]

def box0 : Box := [((127977/1000000),(475769/1000000)), ((1243/10000),(434281/1000000)), ((570301/1000000),(218811/250000)), ((106241/200000),(218811/250000)), ((531141/1000000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(645397/1000000)), ((123837/1000000),(382751/1000000)), ((143647/500000),(243489/500000)), ((10459/25000),(782929/1000000)), ((209283/250000),1), ((65029/500000),(475203/1000000)), ((1243/10000),(246643/500000)), ((814023/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127977/1000000)⟩, ⟨1,1,true,(1243/10000)⟩, ⟨2,11,true,(65029/500000)⟩, ⟨3,2,true,(570301/1000000)⟩, ⟨4,0,false,(475769/1000000)⟩, ⟨5,12,true,(1243/10000)⟩, ⟨6,11,false,(475203/1000000)⟩, ⟨7,1,false,(434281/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127977/1000000),(475769/1000000)), ((1243/10000),(434281/1000000)), ((570301/1000000),(875199/1000000)), ((106241/200000),(218811/250000)), ((531141/1000000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(32267/50000)), ((123851/1000000),(382751/1000000)), ((287491/1000000),(243489/500000)), ((10459/25000),(782929/1000000)), ((837323/1000000),1), ((65029/500000),(475203/1000000)), ((1243/10000),(48839/125000)), ((101779/125000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(837323/1000000)⟩, ⟨7,13,true,(101779/125000)⟩, ⟨8,2,false,(875199/1000000)⟩, ⟨9,7,true,(123851/1000000)⟩, ⟨10,12,false,(123167/250000)⟩, ⟨11,6,false,(32267/50000)⟩, ⟨12,8,true,(287491/1000000)⟩, ⟨12,12,false,(48839/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127977/1000000),(475769/1000000)), ((1243/10000),(434281/1000000)), ((570301/1000000),(875199/1000000)), ((106241/200000),(218811/250000)), ((531141/1000000),(875199/1000000)), ((106241/200000),(876149/1000000)), ((354471/1000000),(32267/50000)), ((123851/1000000),(382569/1000000)), ((287491/1000000),(243489/500000)), ((447853/1000000),(781317/1000000)), ((837323/1000000),1), ((65029/500000),(475203/1000000)), ((1243/10000),(364439/1000000)), ((101779/125000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(782899/1000000)⟩, ⟨14,9,false,(781317/1000000)⟩, ⟨15,7,false,(382569/1000000)⟩, ⟨16,6,true,(354471/1000000)⟩, ⟨17,12,false,(364439/1000000)⟩, ⟨18,9,true,(447853/1000000)⟩, ⟨19,4,false,(875199/1000000)⟩, ⟨20,5,false,(876149/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64191/500000),(475769/1000000)), ((12437/100000),(434281/1000000)), ((30931/50000),(875199/1000000)), ((531267/1000000),(875199/1000000)), ((106241/200000),(875199/1000000)), ((154823/250000),(876149/1000000)), ((354471/1000000),(32267/50000)), ((123851/1000000),(382569/1000000)), ((287491/1000000),(243489/500000)), ((447853/1000000),(781317/1000000)), ((837323/1000000),1), ((157691/1000000),(475203/1000000)), ((1243/10000),(364439/1000000)), ((101779/125000),1)]
def cutGroup3 : List Cut := [⟨21,2,true,(30931/50000)⟩, ⟨21,5,true,(154823/250000)⟩, ⟨22,3,false,(875199/1000000)⟩, ⟨22,4,true,(106241/200000)⟩, ⟨23,3,true,(531267/1000000)⟩, ⟨0,0,true,(64191/500000)⟩, ⟨1,1,true,(12437/100000)⟩, ⟨2,11,true,(157691/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64191/500000),(237867/500000)), ((12437/100000),(108543/250000)), ((30931/50000),(174077/200000)), ((139441/250000),(875199/1000000)), ((106241/200000),(875199/1000000)), ((154823/250000),(876149/1000000)), ((354471/1000000),(32267/50000)), ((123851/1000000),(382569/1000000)), ((287491/1000000),(243489/500000)), ((447853/1000000),(781317/1000000)), ((837393/1000000),1), ((157691/1000000),(237563/500000)), ((12437/100000),(364439/1000000)), ((814297/1000000),1)]
def cutGroup4 : List Cut := [⟨4,0,false,(237867/500000)⟩, ⟨5,12,true,(12437/100000)⟩, ⟨6,3,true,(139441/250000)⟩, ⟨6,11,false,(237563/500000)⟩, ⟨7,1,false,(108543/250000)⟩, ⟨7,10,true,(837393/1000000)⟩, ⟨7,13,true,(814297/1000000)⟩, ⟨8,2,false,(174077/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64191/500000),(237867/500000)), ((12437/100000),(108543/250000)), ((30931/50000),(174077/200000)), ((139441/250000),(875199/1000000)), ((106241/200000),(875199/1000000)), ((154823/250000),(876137/1000000)), ((182143/500000),(320197/500000)), ((133589/1000000),(382519/1000000)), ((36037/125000),(243489/500000)), ((447853/1000000),(390639/500000)), ((837393/1000000),1), ((157691/1000000),(237563/500000)), ((12437/100000),(364439/1000000)), ((814297/1000000),1)]
def cutGroup5 : List Cut := [⟨24,5,false,(876137/1000000)⟩, ⟨9,7,true,(62331/500000)⟩, ⟨11,6,false,(320197/500000)⟩, ⟨12,8,true,(36037/125000)⟩, ⟨14,9,false,(390639/500000)⟩, ⟨25,7,true,(133589/1000000)⟩, ⟨15,7,false,(382519/1000000)⟩, ⟨16,6,true,(182143/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64191/500000),(237867/500000)), ((24901/200000),(108543/250000)), ((619193/1000000),(174077/200000)), ((139441/250000),(875199/1000000)), ((106241/200000),(174077/200000)), ((622717/1000000),(437669/500000)), ((182143/500000),(320197/500000)), ((133589/1000000),(382519/1000000)), ((36037/125000),(243489/500000)), ((461911/1000000),(390639/500000)), ((837393/1000000),1), ((157691/1000000),(237563/500000)), ((24901/200000),(362379/1000000)), ((814297/1000000),1)]
def cutGroup6 : List Cut := [⟨17,12,false,(362379/1000000)⟩, ⟨26,9,true,(461911/1000000)⟩, ⟨19,4,false,(174077/200000)⟩, ⟨20,5,false,(437669/500000)⟩, ⟨27,12,true,(24901/200000)⟩, ⟨28,1,true,(24901/200000)⟩, ⟨21,2,true,(619193/1000000)⟩, ⟨21,5,true,(622717/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32127/250000),(472709/1000000)), ((62263/500000),(108543/250000)), ((619193/1000000),(174077/200000)), ((139441/250000),(174077/200000)), ((139441/250000),(174077/200000)), ((622717/1000000),(437669/500000)), ((182143/500000),(63643/100000)), ((133589/1000000),(382519/1000000)), ((36037/125000),(243489/500000)), ((461911/1000000),(390639/500000)), ((837393/1000000),1), ((158007/1000000),(237563/500000)), ((62263/500000),(362379/1000000)), ((814297/1000000),1)]
def cutGroup7 : List Cut := [⟨29,6,false,(63643/100000)⟩, ⟨22,3,false,(174077/200000)⟩, ⟨22,4,true,(139441/250000)⟩, ⟨0,0,true,(32127/250000)⟩, ⟨1,1,true,(62263/500000)⟩, ⟨2,11,true,(158007/1000000)⟩, ⟨4,0,false,(472709/1000000)⟩, ⟨5,12,true,(62263/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32127/250000),(472709/1000000)), ((62263/500000),(431177/1000000)), ((619193/1000000),(217363/250000)), ((558151/1000000),(174077/200000)), ((139441/250000),(174077/200000)), ((622717/1000000),(54707/62500)), ((182143/500000),(63051/100000)), ((133589/1000000),(382519/1000000)), ((36037/125000),(243489/500000)), ((461911/1000000),(390639/500000)), ((837549/1000000),1), ((158007/1000000),(470241/1000000)), ((62263/500000),(362379/1000000)), ((407221/500000),1)]
def cutGroup8 : List Cut := [⟨6,3,true,(558151/1000000)⟩, ⟨6,11,false,(470241/1000000)⟩, ⟨7,1,false,(431177/1000000)⟩, ⟨7,10,true,(837549/1000000)⟩, ⟨7,13,true,(407221/500000)⟩, ⟨8,2,false,(217363/250000)⟩, ⟨24,5,false,(54707/62500)⟩, ⟨11,6,false,(63051/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32127/250000),(472709/1000000)), ((62263/500000),(215573/500000)), ((619193/1000000),(217363/250000)), ((558151/1000000),(174077/200000)), ((139441/250000),(174077/200000)), ((622717/1000000),(54707/62500)), ((373757/1000000),(63051/100000)), ((28311/200000),(37881/100000)), ((291099/1000000),(243489/500000)), ((461911/1000000),(153269/200000)), ((837549/1000000),1), ((158007/1000000),(470241/1000000)), ((62263/500000),(14293/40000)), ((407221/500000),1)]
def cutGroup9 : List Cut := [⟨12,8,true,(291099/1000000)⟩, ⟨13,9,false,(390439/500000)⟩, ⟨14,9,false,(153269/200000)⟩, ⟨25,7,true,(28311/200000)⟩, ⟨15,7,false,(37881/100000)⟩, ⟨16,1,false,(215573/500000)⟩, ⟨16,6,true,(373757/1000000)⟩, ⟨17,12,false,(14293/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32127/250000),(472709/1000000)), ((31139/250000),(215573/500000)), ((309661/500000),(217363/250000)), ((558151/1000000),(174077/200000)), ((139441/250000),(217363/250000)), ((124677/200000),(218789/250000)), ((373757/1000000),(39279/62500)), ((28311/200000),(37881/100000)), ((291099/1000000),(243489/500000)), ((463557/1000000),(153269/200000)), ((837549/1000000),1), ((158007/1000000),(470241/1000000)), ((31139/250000),(14293/40000)), ((407221/500000),1)]
def cutGroup10 : List Cut := [⟨26,9,true,(463557/1000000)⟩, ⟨19,4,false,(217363/250000)⟩, ⟨20,5,false,(218789/250000)⟩, ⟨27,12,true,(31139/250000)⟩, ⟨28,1,true,(31139/250000)⟩, ⟨21,2,true,(309661/500000)⟩, ⟨21,5,true,(124677/200000)⟩, ⟨29,6,false,(39279/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,3,false,(217363/250000)⟩, ⟨22,4,true,(558151/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-129647892487/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5576831389/40000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2108391917/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((28240404559/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-22677415391/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7729777399/100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-160087212399/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-6361805607/31250000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-210479310151/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((25389633367/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-100278591057/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-102987276997/1000000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((87629772717/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((5045070351/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨148, false, (89046452563/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨124, false, (27326422893/31250000000)⟩, ⟨237, false, (1783897891/3125000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (321469620177/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (5576831389/40000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54099601599/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197297681023/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (10858123877/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((10858123877/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (97654854107/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((97654854107/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (89046452563/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((89046452563/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (306668629303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((306668629303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (110039942021/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((110039942021/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (11639/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((11639/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (217363/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((217363/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (101356661029/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((101356661029/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (218861/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218861/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (181211/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((181211/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (41236070363/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((41236070363/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (161386590967/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((161386590967/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (101841515717/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((101841515717/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (218861/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218861/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (31141512829/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((31141512829/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27326422893/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27326422893/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (1783897891/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((1783897891/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (2546485171/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((2546485171/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2529887957/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2529887957/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (216954430639/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((216954430639/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (855027103651/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((855027103651/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (204494346623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((204494346623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (200909895871/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((200909895871/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (58897564163/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((58897564163/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20286706153/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20286706153/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (217363/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((217363/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (204414498709/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((204414498709/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (29525099737/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((29525099737/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (178399435129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((178399435129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (319168595477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((319168595477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16003461663/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16003461663/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (141446958081/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-141446958081/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (25033388759/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-25033388759/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (70833396029/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-70833396029/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (32637/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-32637/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (321469620177/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-321469620177/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (504501854439/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-504501854439/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (148814905459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-148814905459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (5576831389/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5576831389/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (54099601599/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-54099601599/125000000000))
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
    floor_seed hs (0,3,4) true (197297681023/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-197297681023/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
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
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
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
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (8,4,5,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,1,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (8,2,0,1,9) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := earSupportTerms (8,3,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 2 4 5 8
def clause : Clause := [[(-1,[245, 789]), (-1,[458, 279]), (1,[258, 479]), (-1,[248, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨8,2,4,6,9⟩
def clause : Clause := [[(-1,[248, 689]), (-1,[268, 489]), (1,[289, 468])]]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 2 0 1 9 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 3 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 78, 73], ⟨357, false, (124363/250000)⟩⟩, ⟨.polynomial 1, [80, 70, 47], ⟨39, true, (16271/50000)⟩⟩, ⟨.polynomial 2, [87, 64, 85, 66, 12], ⟨24, true, (46567/200000)⟩⟩, ⟨.polynomial 3, [88, 57, 86, 61, 13], ⟨29, true, (2743/25000)⟩⟩, ⟨.polynomial 4, [68, 60, 67, 63, 18], ⟨126, true, (34221/250000)⟩⟩, ⟨.polynomial 5, [68, 59, 66, 61, 19], ⟨269, true, (89479/500000)⟩⟩, ⟨.polynomial 6, [88, 54, 85, 58, 30], ⟨346, true, (137709/1000000)⟩⟩, ⟨.polynomial 7, [87, 57, 84, 59, 33], ⟨138, true, (22509/100000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (22509/100000)⟩, ⟨346, true, (137709/1000000)⟩, ⟨269, true, (89479/500000)⟩, ⟨126, true, (34221/250000)⟩, ⟨29, true, (2743/25000)⟩, ⟨24, true, (46567/200000)⟩, ⟨39, true, (16271/50000)⟩, ⟨357, false, (124363/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 56, 87, 57, 32], ⟨356, true, (7219/40000)⟩⟩, ⟨.polynomial 9, [89, 45, 80, 58, 13], ⟨15, true, (71397/500000)⟩⟩, ⟨.polynomial 10, [88, 70, 83, 77, 9], ⟨27, true, (104319/1000000)⟩⟩, ⟨.polynomial 10, [89, 71, 84, 78, 39], ⟨357, true, (145443/1000000)⟩⟩, ⟨.polynomial 11, [79, 42, 67, 57, 21], ⟨378, true, (71593/500000)⟩⟩, ⟨.polynomial 12, [70, 43, 68, 44, 22], ⟨678, true, (95457/1000000)⟩⟩, ⟨.polynomial 13, [10, 46, 85, 68, 33], ⟨129, true, (109647/1000000)⟩⟩, ⟨.polynomial 14, [13, 47, 86, 59, 34], ⟨139, true, (3363/25000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (3363/25000)⟩, ⟨129, true, (109647/1000000)⟩, ⟨678, true, (95457/1000000)⟩, ⟨378, true, (71593/500000)⟩, ⟨357, true, (145443/1000000)⟩, ⟨27, true, (104319/1000000)⟩, ⟨15, true, (71397/500000)⟩, ⟨356, true, (7219/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 46, 70, 61, 19], ⟨279, true, (29507/200000)⟩⟩, ⟨.polynomial 16, [97, 80, 65, 14, 96, 81, 35], ⟨16, true, (79487/500000)⟩⟩, ⟨.polynomial 17, [71, 102, 94, 86, 99, 81, 44], ⟨256, true, (31379/250000)⟩⟩, ⟨.polynomial 18, [101, 79, 72, 8, 95, 86, 44], ⟨247, true, (147399/1000000)⟩⟩, ⟨.polynomial 19, [83, 12, 76, 72, 82, 68, 37], ⟨468, true, (76377/500000)⟩⟩, ⟨.polynomial 20, [53, 89, 75, 69, 6, 68, 31], ⟨369, true, (24417/200000)⟩⟩, ⟨.polynomial 21, [108, 67, 82, 20, 95, 87, 27], ⟨27, true, (55147/500000)⟩⟩, ⟨.polynomial 22, [76, 93, 99, 70, 104, 2, 49], ⟨568, true, (88117/500000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (88117/500000)⟩, ⟨27, true, (55147/500000)⟩, ⟨369, true, (24417/200000)⟩, ⟨468, true, (76377/500000)⟩, ⟨247, true, (147399/1000000)⟩, ⟨256, true, (31379/250000)⟩, ⟨16, true, (79487/500000)⟩, ⟨279, true, (29507/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [105, 57, 14, 69, 104, 59, 30], ⟨79, true, (119349/1000000)⟩⟩, ⟨.polynomial 24, [2, 98, 85], ⟨25, true, (148147/500000)⟩⟩, ⟨.polynomial 25, [105, 8, 74], ⟨13, true, (172487/500000)⟩⟩, ⟨.polynomial 26, [95, 90, 20], ⟨234, true, (323709/1000000)⟩⟩, ⟨.polynomial 27, [96, 9, 19], ⟨235, true, (398991/1000000)⟩⟩, ⟨.polynomial 28, [97, 24, 77], ⟨123, true, (80721/250000)⟩⟩, ⟨.polynomial 29, [98, 24, 8], ⟨239, true, (394043/1000000)⟩⟩, ⟨.polynomial 30, [94, 87, 10], ⟨248, true, (169377/500000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (169377/500000)⟩, ⟨239, true, (394043/1000000)⟩, ⟨123, true, (80721/250000)⟩, ⟨235, true, (398991/1000000)⟩, ⟨234, true, (323709/1000000)⟩, ⟨13, true, (172487/500000)⟩, ⟨25, true, (148147/500000)⟩, ⟨79, true, (119349/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [13, 88, 8], ⟨258, true, (1579/4000)⟩⟩, ⟨.polynomial 32, [93, 16, 68], ⟨259, true, (66707/200000)⟩⟩, ⟨.polynomial 33, [91, 90, 20], ⟨278, true, (281457/1000000)⟩⟩, ⟨.polynomial 34, [23, 80, 70], ⟨359, true, (331443/1000000)⟩⟩, ⟨.polynomial 35, [23, 81, 66], ⟨389, true, (164593/500000)⟩⟩, ⟨.polynomial 36, [5, 64], ⟨48, true, (182323/1000000)⟩⟩, ⟨.polynomial 37, [3, 65], ⟨78, true, (30297/200000)⟩⟩, ⟨.polynomial 38, [12, 62], ⟨18, true, (186083/1000000)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (186083/1000000)⟩, ⟨78, true, (30297/200000)⟩, ⟨48, true, (182323/1000000)⟩, ⟨389, true, (164593/500000)⟩, ⟨359, true, (331443/1000000)⟩, ⟨278, true, (281457/1000000)⟩, ⟨259, true, (66707/200000)⟩, ⟨258, true, (1579/4000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [10, 56], ⟨127, true, (14271/100000)⟩⟩, ⟨.polynomial 40, [5, 44], ⟨589, true, (132727/1000000)⟩⟩, ⟨.polynomial 41, [14], ⟨123, true, (323709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 103, 116, 20, 124, 14], ⟨357, true, (79619/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 104, 117, 21, 6, 12, 86], ⟨478, true, (141817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [74, 105, 118, 22, 117, 12], ⟨578, true, (60283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 102, 116, 130, 121, 110, 85], ⟨146, true, (17063/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 94, 117, 126, 121, 98, 2], ⟨467, true, (133689/1000000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (133689/1000000)⟩, ⟨146, true, (17063/50000)⟩, ⟨578, true, (60283/500000)⟩, ⟨478, true, (141817/1000000)⟩, ⟨357, true, (79619/500000)⟩, ⟨123, true, (323709/1000000)⟩, ⟨589, true, (132727/1000000)⟩, ⟨127, true, (14271/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (133689/1000000)⟩, ⟨146, true, (17063/50000)⟩, ⟨578, true, (60283/500000)⟩, ⟨357, true, (79619/500000)⟩, ⟨123, true, (323709/1000000)⟩, ⟨589, true, (132727/1000000)⟩, ⟨127, true, (14271/100000)⟩, ⟨18, true, (186083/1000000)⟩, ⟨78, true, (30297/200000)⟩, ⟨389, true, (164593/500000)⟩, ⟨259, true, (66707/200000)⟩, ⟨248, true, (169377/500000)⟩, ⟨239, true, (394043/1000000)⟩, ⟨13, true, (172487/500000)⟩, ⟨25, true, (148147/500000)⟩, ⟨79, true, (119349/1000000)⟩, ⟨247, true, (147399/1000000)⟩, ⟨279, true, (29507/200000)⟩, ⟨139, true, (3363/25000)⟩, ⟨129, true, (109647/1000000)⟩, ⟨378, true, (71593/500000)⟩, ⟨356, true, (7219/40000)⟩, ⟨346, true, (137709/1000000)⟩, ⟨269, true, (89479/500000)⟩, ⟨126, true, (34221/250000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨148, false, (89046452563/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨124, false, (27326422893/31250000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197297681023/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 14, 16, 17, 21, 22, 23, 28, 31, 32, 33, 35, 39, 41, 42, 43, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 108, 109, 111, 112, 114, 116, 118, 119, 121, 122, 124, 125, 127, 129, 130, 131, 132, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [47, 66, 81, 87, 82, 18, 55], ⟨169, true, (137907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [46, 60, 16, 85, 92, 78, 24], ⟨267, true, (102773/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [47, 61, 17, 86, 92, 13, 75], ⟨278, true, (167451/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [47, 5, 11, 86, 85, 60, 58], ⟨179, true, (11323/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [47, 58, 19, 12, 89, 67, 66], ⟨457, true, (28233/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 27, 82, 85, 80, 8, 0], ⟨567, true, (105373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [47, 73, 30, 86, 17, 75, 66], ⟨468, true, (154593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 74, 31, 87, 24, 72, 3], ⟨679, true, (20733/200000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (20733/200000)⟩, ⟨468, true, (154593/1000000)⟩, ⟨567, true, (105373/1000000)⟩, ⟨457, true, (28233/250000)⟩, ⟨179, true, (11323/100000)⟩, ⟨278, true, (167451/500000)⟩, ⟨267, true, (102773/1000000)⟩, ⟨169, true, (137907/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [49, 75, 32, 88, 81, 17, 63], ⟨689, true, (348741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 70, 15, 25, 19, 71, 66], ⟨579, true, (118581/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [49, 3, 84, 87, 50, 37], ⟨146, false, (28787/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 69, 17, 86, 22, 74, 71], ⟨478, true, (142283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 71, 77, 82, 16, 90, 31], ⟨127, true, (37979/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 72, 78, 83, 80, 14, 12], ⟨167, true, (67669/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [42, 68, 79, 34, 27, 21, 96], ⟨17, true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [41, 71, 17, 73, 29, 107, 105], ⟨27, true, (69671/500000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (69671/500000)⟩, ⟨17, true, (3633/25000)⟩, ⟨167, true, (67669/500000)⟩, ⟨127, true, (37979/200000)⟩, ⟨478, true, (142283/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨579, true, (118581/1000000)⟩, ⟨689, true, (348741/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [42, 72, 18, 74, 104, 29, 102], ⟨37, true, (338583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 73, 19, 75, 38, 84, 83], ⟨367, true, (103413/1000000)⟩⟩, ⟨.polynomial 42, [29, 69], ⟨48, true, (252233/1000000)⟩⟩, ⟨.polynomial 43, [92, 70], ⟨89, true, (27497/62500)⟩⟩, ⟨.polynomial 44, [93, 45], ⟨128, true, (402037/1000000)⟩⟩, ⟨.polynomial 45, [34, 68], ⟨18, true, (64273/250000)⟩⟩, ⟨.polynomial 46, [77, 50], ⟨139, true, (93241/500000)⟩⟩, ⟨.polynomial 47, [5, 17], ⟨35, true, (178909/250000)⟩⟩]
def state8 : List Endpoint := [⟨35, true, (178909/250000)⟩, ⟨139, true, (93241/500000)⟩, ⟨18, true, (64273/250000)⟩, ⟨128, true, (402037/1000000)⟩, ⟨89, true, (27497/62500)⟩, ⟨48, true, (252233/1000000)⟩, ⟨367, true, (103413/1000000)⟩, ⟨37, true, (338583/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [22, 16], ⟨289, true, (89161/125000)⟩⟩, ⟨.polynomial 49, [9, 108, 100], ⟨25, true, (162671/500000)⟩⟩, ⟨.polynomial 50, [110, 109, 21], ⟨45, true, (74733/250000)⟩⟩, ⟨.polynomial 51, [111, 12, 88], ⟨14, true, (8283/25000)⟩⟩, ⟨.polynomial 52, [108, 26, 10], ⟨237, true, (149593/500000)⟩⟩, ⟨.polynomial 53, [106, 103, 22], ⟨248, true, (340593/1000000)⟩⟩, ⟨.polynomial 54, [91, 30, 16], ⟨146, true, (362027/1000000)⟩⟩, ⟨.polynomial 55, [92, 19, 87], ⟨148, true, (328283/1000000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (328283/1000000)⟩, ⟨146, true, (362027/1000000)⟩, ⟨248, true, (340593/1000000)⟩, ⟨237, true, (149593/500000)⟩, ⟨14, true, (8283/25000)⟩, ⟨45, true, (74733/250000)⟩, ⟨25, true, (162671/500000)⟩, ⟨289, true, (89161/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨148, true, (328283/1000000)⟩, ⟨146, true, (362027/1000000)⟩, ⟨248, true, (340593/1000000)⟩, ⟨237, true, (149593/500000)⟩, ⟨14, true, (8283/25000)⟩, ⟨45, true, (74733/250000)⟩, ⟨25, true, (162671/500000)⟩, ⟨289, true, (89161/125000)⟩, ⟨35, true, (178909/250000)⟩, ⟨139, true, (93241/500000)⟩, ⟨18, true, (64273/250000)⟩, ⟨128, true, (402037/1000000)⟩, ⟨89, true, (27497/62500)⟩, ⟨48, true, (252233/1000000)⟩, ⟨37, true, (338583/1000000)⟩, ⟨27, true, (69671/500000)⟩, ⟨127, true, (37979/200000)⟩, ⟨146, false, (28787/40000)⟩, ⟨579, true, (118581/1000000)⟩, ⟨689, true, (348741/1000000)⟩, ⟨457, true, (28233/250000)⟩, ⟨179, true, (11323/100000)⟩, ⟨278, true, (167451/500000)⟩, ⟨589, true, (132727/1000000)⟩, ⟨239, true, (394043/1000000)⟩, ⟨13, true, (172487/500000)⟩, ⟨129, true, (109647/1000000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨124, false, (27326422893/31250000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (197297681023/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 23, 27, 28, 29, 37, 44, 45, 51, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [56, 21, 55], ⟨189, true, (29923/100000)⟩⟩, ⟨.polynomial 2, [89, 3, 87, 77, 37], ⟨24, true, (239781/1000000)⟩⟩, ⟨.polynomial 3, [90, 9, 88, 28, 38], ⟨29, true, (117527/1000000)⟩⟩, ⟨.polynomial 4, [79, 75, 78, 14, 43], ⟨126, true, (74457/500000)⟩⟩, ⟨.polynomial 5, [79, 11, 78, 76, 44], ⟨269, true, (90919/500000)⟩⟩, ⟨.polynomial 7, [30, 73, 88, 75, 56], ⟨138, true, (116297/500000)⟩⟩, ⟨.polynomial 8, [14, 72, 90, 73, 55], ⟨356, true, (7343/40000)⟩⟩, ⟨.polynomial 9, [32, 64, 87, 74, 37], ⟨15, true, (30789/200000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (30789/200000)⟩, ⟨356, true, (7343/40000)⟩, ⟨138, true, (116297/500000)⟩, ⟨269, true, (90919/500000)⟩, ⟨126, true, (74457/500000)⟩, ⟨29, true, (117527/1000000)⟩, ⟨24, true, (239781/1000000)⟩, ⟨189, true, (29923/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [22, 81, 89, 11, 61], ⟨357, true, (33247/200000)⟩⟩, ⟨.polynomial 11, [12, 64, 31, 73, 44], ⟨378, true, (162711/1000000)⟩⟩, ⟨.polynomial 57, [12, 33, 17, 72, 47], ⟨489, true, (138229/1000000)⟩⟩, ⟨.polynomial 13, [8, 10, 91, 18, 55], ⟨129, true, (116963/1000000)⟩⟩, ⟨.polynomial 15, [36, 67, 19, 76, 41], ⟨279, true, (5247/31250)⟩⟩, ⟨.polynomial 16, [38, 88, 79, 11, 97, 89, 56], ⟨16, true, (33889/200000)⟩⟩, ⟨.polynomial 17, [85, 101, 19, 92, 22, 89, 65], ⟨256, true, (32561/250000)⟩⟩, ⟨.polynomial 18, [100, 88, 86, 30, 20, 18, 65], ⟨247, true, (82997/500000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (82997/500000)⟩, ⟨256, true, (32561/250000)⟩, ⟨16, true, (33889/200000)⟩, ⟨279, true, (5247/31250)⟩, ⟨129, true, (116963/1000000)⟩, ⟨489, true, (138229/1000000)⟩, ⟨378, true, (162711/1000000)⟩, ⟨357, true, (33247/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [86, 88, 17, 93, 82, 18, 52], ⟨346, true, (143131/1000000)⟩⟩, ⟨.polynomial 19, [92, 11, 89, 87, 19, 83, 59], ⟨468, true, (162611/1000000)⟩⟩, ⟨.polynomial 20, [17, 96, 25, 84, 6, 83, 54], ⟨369, true, (63683/500000)⟩⟩, ⟨.polynomial 59, [21, 37, 8, 92, 26, 39, 58], ⟨578, true, (2388/15625)⟩⟩, ⟨.polynomial 60, [45, 39, 29, 99, 100, 85, 67], ⟨168, true, (45511/250000)⟩⟩, ⟨.polynomial 23, [29, 42, 13, 85, 46, 39, 53], ⟨79, true, (78357/500000)⟩⟩, ⟨.polynomial 25, [106, 8, 88], ⟨13, true, (71089/200000)⟩⟩, ⟨.polynomial 61, [105, 1, 82], ⟨49, true, (171357/500000)⟩⟩]
def state12 : List Endpoint := [⟨49, true, (171357/500000)⟩, ⟨13, true, (71089/200000)⟩, ⟨79, true, (78357/500000)⟩, ⟨168, true, (45511/250000)⟩, ⟨578, true, (2388/15625)⟩, ⟨369, true, (63683/500000)⟩, ⟨468, true, (162611/1000000)⟩, ⟨346, true, (143131/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [102, 9, 17], ⟨235, true, (406819/1000000)⟩⟩, ⟨.polynomial 28, [103, 21, 91], ⟨123, true, (167457/500000)⟩⟩, ⟨.polynomial 29, [104, 21, 7], ⟨239, true, (100551/250000)⟩⟩, ⟨.polynomial 30, [102, 99, 9], ⟨248, true, (348611/1000000)⟩⟩, ⟨.polynomial 32, [101, 15, 46], ⟨259, true, (75897/200000)⟩⟩, ⟨.polynomial 62, [25, 101, 8], ⟨128, true, (211979/500000)⟩⟩, ⟨.polynomial 35, [20, 94, 85], ⟨389, true, (348711/1000000)⟩⟩, ⟨.polynomial 63, [45, 79], ⟨78, true, (45659/250000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (45659/250000)⟩, ⟨389, true, (348711/1000000)⟩, ⟨128, true, (211979/500000)⟩, ⟨259, true, (75897/200000)⟩, ⟨248, true, (348611/1000000)⟩, ⟨239, true, (100551/250000)⟩, ⟨123, true, (167457/500000)⟩, ⟨235, true, (406819/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [32, 59], ⟨489, true, (154063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [87, 106, 114, 48, 46, 5, 95], ⟨478, true, (153439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 106, 113, 121, 38, 110, 34], ⟨146, true, (381439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [81, 94, 13, 117, 122, 110, 30], ⟨267, true, (1031/10000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [82, 95, 14, 118, 122, 8, 43], ⟨278, true, (21357/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 17, 5, 118, 117, 94, 36], ⟨179, true, (115431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [82, 93, 16, 6, 43, 100, 99], ⟨457, true, (28767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [82, 22, 114, 117, 112, 30, 0], ⟨567, true, (21337/200000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (21337/200000)⟩, ⟨457, true, (28767/250000)⟩, ⟨179, true, (115431/1000000)⟩, ⟨278, true, (21357/62500)⟩, ⟨267, true, (1031/10000)⟩, ⟨146, true, (381439/1000000)⟩, ⟨478, true, (153439/1000000)⟩, ⟨489, true, (154063/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [82, 106, 36, 118, 12, 108, 40], ⟨468, true, (16303/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 107, 37, 119, 28, 105, 3], ⟨679, true, (21377/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [84, 108, 38, 120, 49, 11, 41], ⟨689, true, (184801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 103, 59, 27, 14, 104, 100], ⟨579, true, (30867/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [84, 3, 116, 119, 41, 20, 56], ⟨69, true, (39859/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [85, 4, 117, 120, 121, 15], ⟨126, true, (152187/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [80, 3, 41, 118, 18, 13], ⟨468, true, (32709/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [80, 106, 111, 116, 21, 123, 35], ⟨127, true, (98409/500000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (98409/500000)⟩, ⟨468, true, (32709/200000)⟩, ⟨126, true, (152187/1000000)⟩, ⟨69, true, (39859/200000)⟩, ⟨579, true, (30867/250000)⟩, ⟨689, true, (184801/500000)⟩, ⟨679, true, (21377/200000)⟩, ⟨468, true, (16303/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨127, true, (98409/500000)⟩, ⟨468, true, (32709/200000)⟩, ⟨126, true, (152187/1000000)⟩, ⟨69, true, (39859/200000)⟩, ⟨579, true, (30867/250000)⟩, ⟨689, true, (184801/500000)⟩, ⟨679, true, (21377/200000)⟩, ⟨567, true, (21337/200000)⟩, ⟨457, true, (28767/250000)⟩, ⟨179, true, (115431/1000000)⟩, ⟨278, true, (21357/62500)⟩, ⟨267, true, (1031/10000)⟩, ⟨146, true, (381439/1000000)⟩, ⟨478, true, (153439/1000000)⟩, ⟨489, true, (154063/1000000)⟩, ⟨389, true, (348711/1000000)⟩, ⟨248, true, (348611/1000000)⟩, ⟨239, true, (100551/250000)⟩, ⟨235, true, (406819/1000000)⟩, ⟨13, true, (71089/200000)⟩, ⟨168, true, (45511/250000)⟩, ⟨578, true, (2388/15625)⟩, ⟨369, true, (63683/500000)⟩, ⟨129, true, (116963/1000000)⟩, ⟨378, true, (162711/1000000)⟩, ⟨356, true, (7343/40000)⟩, ⟨189, true, (29923/100000)⟩, ⟨25, true, (162671/500000)⟩, ⟨289, true, (89161/125000)⟩, ⟨35, true, (178909/250000)⟩, ⟨18, true, (64273/250000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 23, 25, 27, 28, 29, 36, 38, 41, 47, 54, 55, 56, 58, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [34, 59, 67, 24, 19, 30, 83], ⟨17, true, (6307/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [34, 61, 22, 63, 28, 91, 89], ⟨27, true, (357/2500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [35, 62, 23, 64, 31, 21, 88], ⟨37, true, (86483/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 63, 24, 65, 28, 72, 71], ⟨367, true, (51891/500000)⟩⟩, ⟨.polynomial 42, [20, 60], ⟨48, true, (259573/1000000)⟩⟩, ⟨.polynomial 43, [33, 61], ⟨89, true, (22609/50000)⟩⟩, ⟨.polynomial 45, [25, 58], ⟨18, true, (4139/15625)⟩⟩, ⟨.polynomial 46, [33, 41], ⟨139, true, (200003/1000000)⟩⟩]
def state16 : List Endpoint := [⟨139, true, (200003/1000000)⟩, ⟨18, true, (4139/15625)⟩, ⟨89, true, (22609/50000)⟩, ⟨48, true, (259573/1000000)⟩, ⟨367, true, (51891/500000)⟩, ⟨37, true, (86483/250000)⟩, ⟨27, true, (357/2500)⟩, ⟨17, true, (6307/40000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 65, [23, 40], ⟨138, true, (49271/200000)⟩⟩, ⟨.polynomial 47, [5, 16], ⟨35, true, (717317/1000000)⟩⟩, ⟨.polynomial 48, [21, 16], ⟨289, true, (143367/200000)⟩⟩, ⟨.polynomial 49, [9, 95, 87], ⟨25, true, (411/1250)⟩⟩, ⟨.polynomial 1, [99, 15, 34], ⟨39, true, (419661/1000000)⟩⟩, ⟨.polynomial 50, [98, 97, 21], ⟨45, true, (75267/250000)⟩⟩, ⟨.polynomial 51, [99, 13, 77], ⟨14, true, (13747/40000)⟩⟩, ⟨.polynomial 52, [96, 26, 11], ⟨237, true, (149941/500000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (149941/500000)⟩, ⟨14, true, (13747/40000)⟩, ⟨45, true, (75267/250000)⟩, ⟨39, true, (419661/1000000)⟩, ⟨25, true, (411/1250)⟩, ⟨289, true, (143367/200000)⟩, ⟨35, true, (717317/1000000)⟩, ⟨138, true, (49271/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [94, 91, 17], ⟨248, true, (69909/200000)⟩⟩, ⟨.polynomial 66, [19, 92, 37], ⟨128, true, (427231/1000000)⟩⟩, ⟨.polynomial 55, [81, 31, 78], ⟨148, true, (339439/1000000)⟩⟩, ⟨.polynomial 67, [26, 23, 25], ⟨569, true, (168519/500000)⟩⟩, ⟨.polynomial 56, [80, 29, 79], ⟨189, true, (301431/1000000)⟩⟩, ⟨.polynomial 2, [111, 4, 109, 100, 62], ⟨24, true, (24079/100000)⟩⟩, ⟨.polynomial 3, [112, 11, 110, 45, 63], ⟨29, true, (60201/500000)⟩⟩, ⟨.polynomial 4, [102, 98, 101, 5, 68], ⟨126, true, (38169/250000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (38169/250000)⟩, ⟨29, true, (60201/500000)⟩, ⟨24, true, (24079/100000)⟩, ⟨189, true, (301431/1000000)⟩, ⟨569, true, (168519/500000)⟩, ⟨148, true, (339439/1000000)⟩, ⟨128, true, (427231/1000000)⟩, ⟨248, true, (69909/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [102, 13, 101, 99, 69], ⟨269, true, (5699/31250)⟩⟩, ⟨.polynomial 8, [15, 94, 112, 95, 78], ⟨356, true, (22977/125000)⟩⟩, ⟨.polynomial 68, [14, 100, 12, 44, 80], ⟨245, true, (190239/1000000)⟩⟩, ⟨.polynomial 9, [46, 88, 110, 97, 62], ⟨15, true, (31143/200000)⟩⟩, ⟨.polynomial 10, [25, 104, 112, 12, 85], ⟨357, true, (42083/250000)⟩⟩, ⟨.polynomial 11, [13, 88, 39, 96, 69], ⟨378, true, (164637/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 113, 19, 78], ⟨129, true, (1483/12500)⟩⟩, ⟨.polynomial 15, [48, 90, 20, 98, 65], ⟨279, true, (169679/1000000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (169679/1000000)⟩, ⟨129, true, (1483/12500)⟩, ⟨378, true, (164637/1000000)⟩, ⟨357, true, (42083/250000)⟩, ⟨15, true, (31143/200000)⟩, ⟨245, true, (190239/1000000)⟩, ⟨356, true, (22977/125000)⟩, ⟨269, true, (5699/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [51, 110, 101, 10, 119, 111, 79], ⟨16, true, (171093/1000000)⟩⟩, ⟨.polynomial 17, [107, 122, 19, 114, 23, 111, 88], ⟨256, true, (130679/1000000)⟩⟩, ⟨.polynomial 58, [107, 109, 46, 114, 103, 17, 75], ⟨346, true, (14633/100000)⟩⟩, ⟨.polynomial 19, [113, 26, 110, 108, 18, 104, 81], ⟨468, true, (165851/1000000)⟩⟩, ⟨.polynomial 20, [15, 117, 25, 105, 5, 104, 77], ⟨369, true, (128203/1000000)⟩⟩, ⟨.polynomial 21, [25, 104, 113, 24, 121, 54, 73], ⟨27, true, (7183/50000)⟩⟩, ⟨.polynomial 69, [57, 42, 30, 122, 121, 9, 89], ⟨157, true, (48617/500000)⟩⟩, ⟨.polynomial 59, [22, 43, 53, 115, 28, 47, 83], ⟨578, true, (39971/250000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (39971/250000)⟩, ⟨157, true, (48617/500000)⟩, ⟨27, true, (7183/50000)⟩, ⟨369, true, (128203/1000000)⟩, ⟨468, true, (165851/1000000)⟩, ⟨346, true, (14633/100000)⟩, ⟨256, true, (130679/1000000)⟩, ⟨16, true, (171093/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨578, true, (39971/250000)⟩, ⟨157, true, (48617/500000)⟩, ⟨27, true, (7183/50000)⟩, ⟨369, true, (128203/1000000)⟩, ⟨468, true, (165851/1000000)⟩, ⟨346, true, (14633/100000)⟩, ⟨256, true, (130679/1000000)⟩, ⟨16, true, (171093/1000000)⟩, ⟨279, true, (169679/1000000)⟩, ⟨129, true, (1483/12500)⟩, ⟨378, true, (164637/1000000)⟩, ⟨357, true, (42083/250000)⟩, ⟨15, true, (31143/200000)⟩, ⟨245, true, (190239/1000000)⟩, ⟨356, true, (22977/125000)⟩, ⟨269, true, (5699/31250)⟩, ⟨126, true, (38169/250000)⟩, ⟨29, true, (60201/500000)⟩, ⟨189, true, (301431/1000000)⟩, ⟨569, true, (168519/500000)⟩, ⟨148, true, (339439/1000000)⟩, ⟨248, true, (69909/200000)⟩, ⟨14, true, (13747/40000)⟩, ⟨45, true, (75267/250000)⟩, ⟨289, true, (143367/200000)⟩, ⟨35, true, (717317/1000000)⟩, ⟨139, true, (200003/1000000)⟩, ⟨18, true, (4139/15625)⟩, ⟨89, true, (22609/50000)⟩, ⟨48, true, (259573/1000000)⟩, ⟨37, true, (86483/250000)⟩, ⟨127, true, (98409/500000)⟩, ⟨579, true, (30867/250000)⟩, ⟨689, true, (184801/500000)⟩, ⟨179, true, (115431/1000000)⟩, ⟨13, true, (71089/200000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 29, 30, 32, 33, 34, 35, 37, 40, 44, 45, 49, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [35, 33, 26, 86, 87, 72, 56], ⟨168, true, (9869/50000)⟩⟩, ⟨.polynomial 23, [26, 35, 13, 72, 36, 33, 43], ⟨79, true, (40591/250000)⟩⟩, ⟨.polynomial 70, [15, 66, 71, 10, 23, 34, 49], ⟨479, true, (23741/250000)⟩⟩, ⟨.polynomial 24, [5, 91, 83], ⟨25, true, (16483/50000)⟩⟩, ⟨.polynomial 25, [95, 11, 77], ⟨13, true, (357093/1000000)⟩⟩, ⟨.polynomial 61, [94, 3, 2], ⟨49, true, (43791/125000)⟩⟩, ⟨.polynomial 27, [91, 12, 20], ⟨235, true, (81499/200000)⟩⟩, ⟨.polynomial 28, [92, 23, 80], ⟨123, true, (84669/250000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (84669/250000)⟩, ⟨235, true, (81499/200000)⟩, ⟨49, true, (43791/125000)⟩, ⟨13, true, (357093/1000000)⟩, ⟨25, true, (16483/50000)⟩, ⟨479, true, (23741/250000)⟩, ⟨79, true, (40591/250000)⟩, ⟨168, true, (9869/50000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 29, [93, 23, 11], ⟨239, true, (403571/1000000)⟩⟩, ⟨.polynomial 30, [91, 88, 13], ⟨248, true, (351851/1000000)⟩⟩, ⟨.polynomial 62, [26, 89, 9], ⟨128, true, (27691/62500)⟩⟩, ⟨.polynomial 35, [21, 82, 75], ⟨389, true, (350637/1000000)⟩⟩, ⟨.polynomial 63, [42, 69], ⟨78, true, (933/5000)⟩⟩, ⟨.polynomial 64, [33, 50], ⟨489, true, (79649/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 94, 102, 16, 43, 4, 83], ⟨478, true, (7749/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 94, 101, 108, 37, 98, 35], ⟨146, true, (78127/200000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (78127/200000)⟩, ⟨478, true, (7749/50000)⟩, ⟨489, true, (79649/500000)⟩, ⟨78, true, (933/5000)⟩, ⟨389, true, (350637/1000000)⟩, ⟨128, true, (27691/62500)⟩, ⟨248, true, (351851/1000000)⟩, ⟨239, true, (403571/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 89, 23, 107, 39, 94, 86], ⟨456, true, (153481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [74, 89, 103, 108, 104, 43, 35], ⟨169, true, (155259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [73, 15, 16, 107, 111, 100, 33], ⟨267, true, (2579/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [74, 16, 17, 108, 111, 9, 43], ⟨278, true, (8581/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 20, 7, 108, 107, 86, 38], ⟨179, true, (11567/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [74, 85, 19, 8, 44, 90, 89], ⟨457, true, (115297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 27, 104, 107, 102, 33, 0], ⟨567, true, (107019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 96, 39, 108, 31, 94, 2], ⟨679, true, (107173/1000000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (107173/1000000)⟩, ⟨567, true, (107019/1000000)⟩, ⟨457, true, (115297/1000000)⟩, ⟨179, true, (11567/100000)⟩, ⟨278, true, (8581/25000)⟩, ⟨267, true, (2579/25000)⟩, ⟨169, true, (155259/1000000)⟩, ⟨456, true, (153481/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 97, 40, 109, 48, 12, 42], ⟨689, true, (46527/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [75, 29, 104, 107, 42, 19, 53], ⟨69, true, (102137/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [76, 30, 105, 108, 109, 15], ⟨126, true, (155039/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [75, 28, 58, 107, 109, 10, 11], ⟨467, true, (28317/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [72, 3, 43, 107, 18, 14], ⟨468, true, (4163/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 26, 100, 105, 102, 13, 11], ⟨167, true, (73179/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [69, 94, 101, 40, 25, 57, 117], ⟨17, true, (39777/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [70, 95, 102, 41, 23, 20, 40], ⟨127, true, (100597/500000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (100597/500000)⟩, ⟨17, true, (39777/250000)⟩, ⟨167, true, (73179/500000)⟩, ⟨468, true, (4163/25000)⟩, ⟨467, true, (28317/200000)⟩, ⟨126, true, (155039/1000000)⟩, ⟨69, true, (102137/500000)⟩, ⟨689, true, (46527/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨127, true, (100597/500000)⟩, ⟨17, true, (39777/250000)⟩, ⟨167, true, (73179/500000)⟩, ⟨468, true, (4163/25000)⟩, ⟨467, true, (28317/200000)⟩, ⟨126, true, (155039/1000000)⟩, ⟨69, true, (102137/500000)⟩, ⟨689, true, (46527/125000)⟩, ⟨679, true, (107173/1000000)⟩, ⟨567, true, (107019/1000000)⟩, ⟨457, true, (115297/1000000)⟩, ⟨179, true, (11567/100000)⟩, ⟨278, true, (8581/25000)⟩, ⟨267, true, (2579/25000)⟩, ⟨146, true, (78127/200000)⟩, ⟨478, true, (7749/50000)⟩, ⟨489, true, (79649/500000)⟩, ⟨248, true, (351851/1000000)⟩, ⟨239, true, (403571/1000000)⟩, ⟨235, true, (81499/200000)⟩, ⟨13, true, (357093/1000000)⟩, ⟨25, true, (16483/50000)⟩, ⟨168, true, (9869/50000)⟩, ⟨578, true, (39971/250000)⟩, ⟨157, true, (48617/500000)⟩, ⟨369, true, (128203/1000000)⟩, ⟨129, true, (1483/12500)⟩, ⟨356, true, (22977/125000)⟩, ⟨189, true, (301431/1000000)⟩, ⟨569, true, (168519/500000)⟩, ⟨289, true, (143367/200000)⟩, ⟨35, true, (717317/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 23, 25, 27, 28, 31, 32, 33, 35, 41, 46, 50, 51, 56, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 2, 4, 63, 64, 62, 29], ⟨579, true, (24907/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [35, 62, 24, 25, 22, 91, 89], ⟨27, true, (72161/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 63, 25, 26, 33, 22, 88], ⟨37, true, (8679/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 64, 26, 27, 30, 72, 71], ⟨367, true, (10381/100000)⟩⟩, ⟨.polynomial 42, [21, 61], ⟨48, true, (52397/200000)⟩⟩, ⟨.polynomial 43, [35, 62], ⟨89, true, (113607/250000)⟩⟩, ⟨.polynomial 45, [26, 59], ⟨18, true, (66531/250000)⟩⟩, ⟨.polynomial 46, [35, 42], ⟨139, true, (100737/500000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (100737/500000)⟩, ⟨18, true, (66531/250000)⟩, ⟨89, true, (113607/250000)⟩, ⟨48, true, (52397/200000)⟩, ⟨367, true, (10381/100000)⟩, ⟨37, true, (8679/25000)⟩, ⟨27, true, (72161/500000)⟩, ⟨579, true, (24907/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [4, 17], ⟨35, true, (717679/1000000)⟩⟩, ⟨.polynomial 48, [22, 17], ⟨289, true, (717183/1000000)⟩⟩, ⟨.polynomial 49, [8, 94, 86], ⟨25, true, (165161/500000)⟩⟩, ⟨.polynomial 1, [98, 17, 36], ⟨39, true, (425477/1000000)⟩⟩, ⟨.polynomial 50, [97, 96, 22], ⟨45, true, (301297/1000000)⟩⟩, ⟨.polynomial 51, [98, 14, 76], ⟨14, true, (86277/250000)⟩⟩, ⟨.polynomial 52, [95, 27, 10], ⟨237, true, (29997/100000)⟩⟩, ⟨.polynomial 53, [93, 90, 18], ⟨248, true, (8813/25000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (8813/25000)⟩, ⟨237, true, (29997/100000)⟩, ⟨14, true, (86277/250000)⟩, ⟨45, true, (301297/1000000)⟩, ⟨39, true, (425477/1000000)⟩, ⟨25, true, (165161/500000)⟩, ⟨289, true, (717183/1000000)⟩, ⟨35, true, (717679/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [21, 91, 38], ⟨128, true, (445419/1000000)⟩⟩, ⟨.polynomial 55, [80, 32, 78], ⟨148, true, (17049/50000)⟩⟩, ⟨.polynomial 67, [27, 17, 26], ⟨569, true, (338727/1000000)⟩⟩, ⟨.polynomial 56, [80, 30, 79], ⟨189, true, (30167/100000)⟩⟩, ⟨.polynomial 2, [110, 4, 108, 99, 62], ⟨24, true, (120563/500000)⟩⟩, ⟨.polynomial 3, [111, 11, 109, 47, 63], ⟨29, true, (7563/62500)⟩⟩, ⟨.polynomial 4, [101, 97, 100, 5, 68], ⟨126, true, (2428/15625)⟩⟩, ⟨.polynomial 5, [101, 13, 100, 98, 69], ⟨269, true, (182419/1000000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (182419/1000000)⟩, ⟨126, true, (2428/15625)⟩, ⟨29, true, (7563/62500)⟩, ⟨24, true, (120563/500000)⟩, ⟨189, true, (30167/100000)⟩, ⟨569, true, (338727/1000000)⟩, ⟨148, true, (17049/50000)⟩, ⟨128, true, (445419/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [15, 93, 111, 94, 78], ⟨356, true, (183867/1000000)⟩⟩, ⟨.polynomial 68, [14, 99, 12, 44, 80], ⟨245, true, (190809/1000000)⟩⟩, ⟨.polynomial 9, [46, 88, 109, 96, 62], ⟨15, true, (77997/500000)⟩⟩, ⟨.polynomial 10, [24, 103, 111, 12, 85], ⟨357, true, (6747/40000)⟩⟩, ⟨.polynomial 11, [13, 88, 40, 95, 69], ⟨378, true, (41263/250000)⟩⟩, ⟨.polynomial 71, [13, 36, 104, 45, 69], ⟨468, true, (41701/250000)⟩⟩, ⟨.polynomial 13, [8, 10, 113, 20, 79], ⟨129, true, (118921/1000000)⟩⟩, ⟨.polynomial 15, [49, 91, 21, 98, 66], ⟨279, true, (169939/1000000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (169939/1000000)⟩, ⟨129, true, (118921/1000000)⟩, ⟨468, true, (41701/250000)⟩, ⟨378, true, (41263/250000)⟩, ⟨357, true, (6747/40000)⟩, ⟨15, true, (77997/500000)⟩, ⟨245, true, (190809/1000000)⟩, ⟨356, true, (183867/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 16, [52, 110, 101, 11, 119, 111, 80], ⟨16, true, (85689/500000)⟩⟩, ⟨.polynomial 17, [107, 122, 20, 114, 24, 111, 89], ⟨256, true, (65373/500000)⟩⟩, ⟨.polynomial 58, [107, 109, 48, 114, 103, 18, 76], ⟨346, true, (73851/500000)⟩⟩, ⟨.polynomial 20, [15, 116, 25, 104, 4, 103, 77], ⟨369, true, (128301/1000000)⟩⟩, ⟨.polynomial 21, [25, 103, 112, 24, 120, 54, 73], ⟨27, true, (72373/500000)⟩⟩, ⟨.polynomial 69, [57, 36, 29, 121, 120, 9, 89], ⟨157, true, (98171/1000000)⟩⟩, ⟨.polynomial 59, [22, 37, 54, 114, 28, 48, 83], ⟨578, true, (161523/1000000)⟩⟩, ⟨.polynomial 60, [59, 46, 31, 121, 122, 107, 91], ⟨168, true, (199469/1000000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (199469/1000000)⟩, ⟨578, true, (161523/1000000)⟩, ⟨157, true, (98171/1000000)⟩, ⟨27, true, (72373/500000)⟩, ⟨369, true, (128301/1000000)⟩, ⟨346, true, (73851/500000)⟩, ⟨256, true, (65373/500000)⟩, ⟨16, true, (85689/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨168, true, (199469/1000000)⟩, ⟨578, true, (161523/1000000)⟩, ⟨157, true, (98171/1000000)⟩, ⟨27, true, (72373/500000)⟩, ⟨369, true, (128301/1000000)⟩, ⟨346, true, (73851/500000)⟩, ⟨256, true, (65373/500000)⟩, ⟨16, true, (85689/500000)⟩, ⟨279, true, (169939/1000000)⟩, ⟨129, true, (118921/1000000)⟩, ⟨468, true, (41701/250000)⟩, ⟨378, true, (41263/250000)⟩, ⟨357, true, (6747/40000)⟩, ⟨15, true, (77997/500000)⟩, ⟨245, true, (190809/1000000)⟩, ⟨356, true, (183867/1000000)⟩, ⟨269, true, (182419/1000000)⟩, ⟨126, true, (2428/15625)⟩, ⟨29, true, (7563/62500)⟩, ⟨189, true, (30167/100000)⟩, ⟨569, true, (338727/1000000)⟩, ⟨148, true, (17049/50000)⟩, ⟨248, true, (8813/25000)⟩, ⟨14, true, (86277/250000)⟩, ⟨45, true, (301297/1000000)⟩, ⟨289, true, (717183/1000000)⟩, ⟨35, true, (717679/1000000)⟩, ⟨139, true, (100737/500000)⟩, ⟨18, true, (66531/250000)⟩, ⟨89, true, (113607/250000)⟩, ⟨48, true, (52397/200000)⟩, ⟨37, true, (8679/25000)⟩, ⟨579, true, (24907/200000)⟩, ⟨127, true, (100597/500000)⟩, ⟨179, true, (11567/100000)⟩, ⟨13, true, (357093/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 30, 31, 32, 33, 34, 35, 37, 39, 40, 51, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [26, 34, 13, 71, 35, 32, 42], ⟨79, true, (10207/62500)⟩⟩, ⟨.polynomial 70, [15, 65, 70, 9, 23, 33, 48], ⟨479, true, (95981/1000000)⟩⟩, ⟨.polynomial 24, [5, 90, 82], ⟨25, true, (165373/500000)⟩⟩, ⟨.polynomial 25, [94, 10, 76], ⟨13, true, (178689/500000)⟩⟩, ⟨.polynomial 61, [93, 3, 2], ⟨49, true, (352293/1000000)⟩⟩, ⟨.polynomial 27, [90, 11, 20], ⟨235, true, (407613/1000000)⟩⟩, ⟨.polynomial 28, [91, 23, 79], ⟨123, true, (21337/62500)⟩⟩, ⟨.polynomial 29, [92, 23, 11], ⟨239, true, (10093/25000)⟩⟩]
def state30 : List Endpoint := [⟨239, true, (10093/25000)⟩, ⟨123, true, (21337/62500)⟩, ⟨235, true, (407613/1000000)⟩, ⟨49, true, (352293/1000000)⟩, ⟨13, true, (178689/500000)⟩, ⟨25, true, (165373/500000)⟩, ⟨479, true, (95981/1000000)⟩, ⟨79, true, (10207/62500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 30, [90, 87, 18], ⟨248, true, (88201/250000)⟩⟩, ⟨.polynomial 62, [26, 88, 9], ⟨128, true, (447861/1000000)⟩⟩, ⟨.polynomial 35, [21, 81, 74], ⟨389, true, (87763/250000)⟩⟩, ⟨.polynomial 63, [42, 68], ⟨78, true, (93631/500000)⟩⟩, ⟨.polynomial 64, [33, 49], ⟨489, true, (160021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 93, 101, 16, 43, 4, 82], ⟨478, true, (15547/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 93, 100, 107, 37, 97, 35], ⟨146, true, (391851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 88, 22, 106, 39, 93, 85], ⟨456, true, (30703/200000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (30703/200000)⟩, ⟨146, true, (391851/1000000)⟩, ⟨478, true, (15547/100000)⟩, ⟨489, true, (160021/1000000)⟩, ⟨78, true, (93631/500000)⟩, ⟨389, true, (87763/250000)⟩, ⟨128, true, (447861/1000000)⟩, ⟨248, true, (88201/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [73, 88, 102, 107, 103, 43, 35], ⟨169, true, (38899/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [72, 15, 16, 106, 110, 99, 33], ⟨267, true, (51583/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [73, 16, 17, 107, 110, 9, 43], ⟨278, true, (171777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 20, 7, 107, 106, 85, 38], ⟨179, true, (7231/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [73, 84, 19, 8, 44, 89, 88], ⟨457, true, (57661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 26, 103, 106, 101, 33, 0], ⟨567, true, (107071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 95, 39, 107, 30, 93, 2], ⟨679, true, (107213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [74, 96, 40, 108, 48, 12, 42], ⟨689, true, (186359/500000)⟩⟩]
def state32 : List Endpoint := [⟨689, true, (186359/500000)⟩, ⟨679, true, (107213/1000000)⟩, ⟨567, true, (107071/1000000)⟩, ⟨457, true, (57661/500000)⟩, ⟨179, true, (7231/62500)⟩, ⟨278, true, (171777/500000)⟩, ⟨267, true, (51583/500000)⟩, ⟨169, true, (38899/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [74, 34, 103, 106, 42, 19, 53], ⟨69, true, (12833/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [75, 35, 104, 107, 108, 15], ⟨126, true, (155757/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [74, 28, 59, 106, 108, 10, 11], ⟨467, true, (142057/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [71, 3, 43, 106, 18, 14], ⟨468, true, (41801/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 26, 99, 104, 101, 13, 11], ⟨167, true, (146601/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [68, 93, 100, 40, 25, 57, 116], ⟨17, true, (79669/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [69, 94, 101, 41, 23, 20, 39], ⟨127, true, (202531/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [67, 2, 4, 98, 99, 97, 51], ⟨579, true, (62377/500000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (62377/500000)⟩, ⟨127, true, (202531/1000000)⟩, ⟨17, true, (79669/500000)⟩, ⟨167, true, (146601/1000000)⟩, ⟨468, true, (41801/250000)⟩, ⟨467, true, (142057/1000000)⟩, ⟨126, true, (155757/1000000)⟩, ⟨69, true, (12833/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨579, true, (62377/500000)⟩, ⟨127, true, (202531/1000000)⟩, ⟨17, true, (79669/500000)⟩, ⟨468, true, (41801/250000)⟩, ⟨126, true, (155757/1000000)⟩, ⟨69, true, (12833/62500)⟩, ⟨689, true, (186359/500000)⟩, ⟨679, true, (107213/1000000)⟩, ⟨567, true, (107071/1000000)⟩, ⟨457, true, (57661/500000)⟩, ⟨179, true, (7231/62500)⟩, ⟨278, true, (171777/500000)⟩, ⟨267, true, (51583/500000)⟩, ⟨146, true, (391851/1000000)⟩, ⟨478, true, (15547/100000)⟩, ⟨489, true, (160021/1000000)⟩, ⟨248, true, (88201/250000)⟩, ⟨239, true, (10093/25000)⟩, ⟨235, true, (407613/1000000)⟩, ⟨13, true, (178689/500000)⟩, ⟨25, true, (165373/500000)⟩, ⟨168, true, (199469/1000000)⟩, ⟨578, true, (161523/1000000)⟩, ⟨157, true, (98171/1000000)⟩, ⟨369, true, (128301/1000000)⟩, ⟨129, true, (118921/1000000)⟩, ⟨356, true, (183867/1000000)⟩, ⟨189, true, (30167/100000)⟩, ⟨289, true, (717183/1000000)⟩, ⟨35, true, (717679/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨249, false, (218861/250000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 23, 24, 26, 28, 29, 32, 33, 34, 36, 41, 47, 51, 57, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 59, 22, 23, 29, 19, 84], ⟨37, true, (13897/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 60, 23, 24, 27, 68, 67], ⟨367, true, (12977/125000)⟩⟩, ⟨.polynomial 42, [18, 57], ⟨48, true, (52539/200000)⟩⟩, ⟨.polynomial 43, [31, 58], ⟨89, true, (454649/1000000)⟩⟩, ⟨.polynomial 45, [23, 55], ⟨18, true, (8323/31250)⟩⟩, ⟨.polynomial 46, [32, 38], ⟨139, true, (100817/500000)⟩⟩, ⟨.polynomial 47, [4, 14], ⟨35, true, (717737/1000000)⟩⟩, ⟨.polynomial 48, [19, 14], ⟨289, true, (717229/1000000)⟩⟩]
def state34 : List Endpoint := [⟨289, true, (717229/1000000)⟩, ⟨35, true, (717737/1000000)⟩, ⟨139, true, (100817/500000)⟩, ⟨18, true, (8323/31250)⟩, ⟨89, true, (454649/1000000)⟩, ⟨48, true, (52539/200000)⟩, ⟨367, true, (12977/125000)⟩, ⟨37, true, (13897/40000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 1, [93, 13, 32], ⟨39, true, (426629/1000000)⟩⟩, ⟨.polynomial 50, [92, 91, 18], ⟨45, true, (150661/500000)⟩⟩, ⟨.polynomial 51, [93, 12, 71], ⟨14, true, (172669/500000)⟩⟩, ⟨.polynomial 52, [90, 23, 9], ⟨237, true, (149991/500000)⟩⟩, ⟨.polynomial 53, [88, 85, 15], ⟨248, true, (88301/250000)⟩⟩, ⟨.polynomial 66, [17, 86, 34], ⟨128, true, (224113/500000)⟩⟩, ⟨.polynomial 55, [75, 28, 73], ⟨148, true, (34147/100000)⟩⟩, ⟨.polynomial 67, [23, 15, 22], ⟨569, true, (169519/500000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (169519/500000)⟩, ⟨148, true, (34147/100000)⟩, ⟨128, true, (224113/500000)⟩, ⟨248, true, (88301/250000)⟩, ⟨237, true, (149991/500000)⟩, ⟨14, true, (172669/500000)⟩, ⟨45, true, (150661/500000)⟩, ⟨39, true, (426629/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [75, 26, 74], ⟨189, true, (4714/15625)⟩⟩, ⟨.polynomial 2, [105, 4, 103, 94, 57], ⟨24, true, (241203/1000000)⟩⟩, ⟨.polynomial 3, [106, 10, 104, 43, 58], ⟨29, true, (121109/1000000)⟩⟩, ⟨.polynomial 4, [96, 92, 95, 5, 63], ⟨126, true, (155811/1000000)⟩⟩, ⟨.polynomial 5, [96, 12, 95, 93, 64], ⟨269, true, (91213/500000)⟩⟩, ⟨.polynomial 8, [14, 88, 106, 89, 73], ⟨356, true, (45969/250000)⟩⟩, ⟨.polynomial 68, [42, 94, 12, 40, 75], ⟨245, true, (95463/500000)⟩⟩, ⟨.polynomial 9, [42, 83, 104, 91, 57], ⟨15, true, (78021/500000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (78021/500000)⟩, ⟨245, true, (95463/500000)⟩, ⟨356, true, (45969/250000)⟩, ⟨269, true, (91213/500000)⟩, ⟨126, true, (155811/1000000)⟩, ⟨29, true, (121109/1000000)⟩, ⟨24, true, (241203/1000000)⟩, ⟨189, true, (4714/15625)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 10, [23, 98, 106, 12, 80], ⟨357, true, (168747/1000000)⟩⟩, ⟨.polynomial 11, [13, 83, 36, 90, 64], ⟨378, true, (33027/200000)⟩⟩, ⟨.polynomial 71, [13, 32, 99, 41, 64], ⟨468, true, (1339/8000)⟩⟩, ⟨.polynomial 13, [8, 10, 108, 19, 74], ⟨129, true, (23793/200000)⟩⟩, ⟨.polynomial 15, [45, 86, 20, 93, 61], ⟨279, true, (10623/62500)⟩⟩, ⟨.polynomial 16, [48, 105, 96, 11, 114, 106, 75], ⟨16, true, (17143/100000)⟩⟩, ⟨.polynomial 17, [102, 117, 20, 109, 23, 106, 84], ⟨256, true, (26151/200000)⟩⟩, ⟨.polynomial 58, [102, 104, 44, 109, 98, 18, 71], ⟨346, true, (36979/250000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (36979/250000)⟩, ⟨256, true, (26151/200000)⟩, ⟨16, true, (17143/100000)⟩, ⟨279, true, (10623/62500)⟩, ⟨129, true, (23793/200000)⟩, ⟨468, true, (1339/8000)⟩, ⟨378, true, (33027/200000)⟩, ⟨357, true, (168747/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [15, 111, 24, 99, 4, 98, 72], ⟨369, true, (64157/500000)⟩⟩, ⟨.polynomial 21, [53, 98, 107, 24, 115, 50, 68], ⟨27, true, (72481/500000)⟩⟩, ⟨.polynomial 69, [53, 34, 28, 116, 115, 9, 84], ⟨157, true, (98339/1000000)⟩⟩, ⟨.polynomial 59, [22, 35, 50, 109, 27, 44, 78], ⟨578, true, (40453/250000)⟩⟩, ⟨.polynomial 60, [55, 42, 30, 116, 117, 102, 86], ⟨168, true, (199843/1000000)⟩⟩, ⟨.polynomial 23, [30, 47, 13, 102, 56, 37, 73], ⟨79, true, (163477/1000000)⟩⟩, ⟨.polynomial 70, [15, 96, 101, 9, 25, 38, 79], ⟨479, true, (96199/1000000)⟩⟩, ⟨.polynomial 24, [5, 121, 113], ⟨25, true, (165481/500000)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (165481/500000)⟩, ⟨479, true, (96199/1000000)⟩, ⟨79, true, (163477/1000000)⟩, ⟨168, true, (199843/1000000)⟩, ⟨578, true, (40453/250000)⟩, ⟨157, true, (98339/1000000)⟩, ⟨27, true, (72481/500000)⟩, ⟨369, true, (64157/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨25, true, (165481/500000)⟩, ⟨479, true, (96199/1000000)⟩, ⟨79, true, (163477/1000000)⟩, ⟨168, true, (199843/1000000)⟩, ⟨578, true, (40453/250000)⟩, ⟨157, true, (98339/1000000)⟩, ⟨27, true, (72481/500000)⟩, ⟨369, true, (64157/500000)⟩, ⟨346, true, (36979/250000)⟩, ⟨256, true, (26151/200000)⟩, ⟨16, true, (17143/100000)⟩, ⟨279, true, (10623/62500)⟩, ⟨129, true, (23793/200000)⟩, ⟨468, true, (1339/8000)⟩, ⟨378, true, (33027/200000)⟩, ⟨357, true, (168747/1000000)⟩, ⟨356, true, (45969/250000)⟩, ⟨269, true, (91213/500000)⟩, ⟨126, true, (155811/1000000)⟩, ⟨29, true, (121109/1000000)⟩, ⟨189, true, (4714/15625)⟩, ⟨569, true, (169519/500000)⟩, ⟨148, true, (34147/100000)⟩, ⟨14, true, (172669/500000)⟩, ⟨45, true, (150661/500000)⟩, ⟨289, true, (717229/1000000)⟩, ⟨35, true, (717737/1000000)⟩, ⟨139, true, (100817/500000)⟩, ⟨18, true, (8323/31250)⟩, ⟨89, true, (454649/1000000)⟩, ⟨48, true, (52539/200000)⟩, ⟨37, true, (13897/40000)⟩, ⟨127, true, (202531/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨158, false, (97654854107/125000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨58, false, (855027103651/1000000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16003461663/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 29, 30, 32, 33, 34, 35, 36, 37, 39, 41, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 25, [87, 10, 69], ⟨13, true, (35743/100000)⟩⟩, ⟨.polynomial 61, [86, 3, 2], ⟨49, true, (88169/250000)⟩⟩, ⟨.polynomial 27, [83, 11, 18], ⟨235, true, (407631/1000000)⟩⟩, ⟨.polynomial 28, [84, 21, 72], ⟨123, true, (341811/1000000)⟩⟩, ⟨.polynomial 29, [85, 21, 11], ⟨239, true, (20187/50000)⟩⟩, ⟨.polynomial 30, [83, 80, 18], ⟨248, true, (2827/8000)⟩⟩, ⟨.polynomial 62, [24, 81, 9], ⟨128, true, (224327/500000)⟩⟩, ⟨.polynomial 35, [21, 74, 67], ⟨389, true, (70227/200000)⟩⟩]
def state39 : List Endpoint := [⟨389, true, (70227/200000)⟩, ⟨128, true, (224327/500000)⟩, ⟨248, true, (2827/8000)⟩, ⟨239, true, (20187/50000)⟩, ⟨123, true, (341811/1000000)⟩, ⟨235, true, (407631/1000000)⟩, ⟨49, true, (88169/250000)⟩, ⟨13, true, (35743/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [39, 61], ⟨78, true, (37481/200000)⟩⟩, ⟨.polynomial 64, [31, 43], ⟨489, true, (160251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 86, 94, 16, 40, 4, 75], ⟨478, true, (155657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 86, 93, 100, 34, 90, 33], ⟨146, true, (196097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [66, 81, 22, 99, 36, 86, 78], ⟨456, true, (153519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 81, 95, 100, 96, 40, 33], ⟨169, true, (155633/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 15, 16, 99, 103, 92, 31], ⟨267, true, (103167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [66, 16, 17, 100, 103, 9, 40], ⟨278, true, (42961/125000)⟩⟩]
def state40 : List Endpoint := [⟨278, true, (42961/125000)⟩, ⟨267, true, (103167/1000000)⟩, ⟨169, true, (155633/1000000)⟩, ⟨456, true, (153519/1000000)⟩, ⟨146, true, (196097/500000)⟩, ⟨478, true, (155657/1000000)⟩, ⟨489, true, (160251/1000000)⟩, ⟨78, true, (37481/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 20, 7, 100, 99, 78, 36], ⟨179, true, (115699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 77, 19, 8, 41, 82, 81], ⟨457, true, (28831/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 26, 96, 99, 94, 33, 0], ⟨567, true, (53541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 88, 37, 100, 30, 86, 2], ⟨679, true, (53609/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 89, 38, 101, 45, 12, 40], ⟨689, true, (46599/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [67, 34, 96, 99, 40, 19, 50], ⟨69, true, (205489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [68, 35, 97, 100, 101, 15], ⟨126, true, (1247/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 28, 55, 99, 101, 10, 11], ⟨467, true, (35549/250000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (35549/250000)⟩, ⟨126, true, (1247/8000)⟩, ⟨69, true, (205489/1000000)⟩, ⟨689, true, (46599/125000)⟩, ⟨679, true, (53609/500000)⟩, ⟨567, true, (53541/500000)⟩, ⟨457, true, (28831/250000)⟩, ⟨179, true, (115699/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [65, 3, 41, 99, 18, 14], ⟨468, true, (83751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 26, 92, 97, 94, 13, 11], ⟨167, true, (36663/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [62, 86, 93, 40, 25, 54, 109], ⟨17, true, (79689/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [63, 87, 94, 41, 23, 20, 39], ⟨127, true, (40549/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [61, 2, 4, 91, 92, 90, 49], ⟨579, true, (62397/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 90, 33, 34, 55, 28, 115], ⟨37, true, (21717/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 91, 34, 35, 46, 99, 98], ⟨367, true, (51909/500000)⟩⟩, ⟨.polynomial 42, [25, 88], ⟨48, true, (3289/12500)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (3289/12500)⟩, ⟨367, true, (51909/500000)⟩, ⟨37, true, (21717/62500)⟩, ⟨579, true, (62397/500000)⟩, ⟨127, true, (40549/200000)⟩, ⟨17, true, (79689/500000)⟩, ⟨167, true, (36663/250000)⟩, ⟨468, true, (83751/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨48, true, (3289/12500)⟩, ⟨367, true, (51909/500000)⟩, ⟨37, true, (21717/62500)⟩, ⟨579, true, (62397/500000)⟩, ⟨127, true, (40549/200000)⟩, ⟨17, true, (79689/500000)⟩, ⟨468, true, (83751/500000)⟩, ⟨126, true, (1247/8000)⟩, ⟨69, true, (205489/1000000)⟩, ⟨689, true, (46599/125000)⟩, ⟨679, true, (53609/500000)⟩, ⟨567, true, (53541/500000)⟩, ⟨457, true, (28831/250000)⟩, ⟨179, true, (115699/1000000)⟩, ⟨278, true, (42961/125000)⟩, ⟨267, true, (103167/1000000)⟩, ⟨456, true, (153519/1000000)⟩, ⟨146, true, (196097/500000)⟩, ⟨478, true, (155657/1000000)⟩, ⟨489, true, (160251/1000000)⟩, ⟨239, true, (20187/50000)⟩, ⟨235, true, (407631/1000000)⟩, ⟨13, true, (35743/100000)⟩, ⟨25, true, (165481/500000)⟩, ⟨168, true, (199843/1000000)⟩, ⟨369, true, (64157/500000)⟩, ⟨129, true, (23793/200000)⟩, ⟨189, true, (4714/15625)⟩, ⟨289, true, (717229/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨13, false, (20286706153/31250000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨34, false, (204414498709/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨27, false, (178399435129/500000000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨134, true, (70833396029/125000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (504501854439/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 27, 29, 31, 32, 35, 39, 44, 52, 57, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [28, 51], ⟨89, true, (227339/500000)⟩⟩, ⟨.polynomial 46, [28, 32], ⟨139, true, (201651/1000000)⟩⟩, ⟨.polynomial 47, [3, 13], ⟨35, true, (2871/4000)⟩⟩, ⟨.polynomial 48, [18, 13], ⟨289, true, (143447/200000)⟩⟩, ⟨.polynomial 1, [84, 12, 29], ⟨39, true, (426803/1000000)⟩⟩, ⟨.polynomial 50, [83, 82, 17], ⟨45, true, (75331/250000)⟩⟩, ⟨.polynomial 51, [84, 11, 63], ⟨14, true, (172689/500000)⟩⟩, ⟨.polynomial 52, [81, 22, 8], ⟨237, true, (59997/200000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (59997/200000)⟩, ⟨14, true, (172689/500000)⟩, ⟨45, true, (75331/250000)⟩, ⟨39, true, (426803/1000000)⟩, ⟨289, true, (143447/200000)⟩, ⟨35, true, (2871/4000)⟩, ⟨139, true, (201651/1000000)⟩, ⟨89, true, (227339/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [79, 76, 14], ⟨248, true, (176751/500000)⟩⟩, ⟨.polynomial 66, [16, 77, 33], ⟨128, true, (224359/500000)⟩⟩, ⟨.polynomial 55, [67, 28, 65], ⟨148, true, (341657/1000000)⟩⟩, ⟨.polynomial 67, [22, 14, 21], ⟨569, true, (169547/500000)⟩⟩, ⟨.polynomial 56, [67, 25, 66], ⟨189, true, (301699/1000000)⟩⟩, ⟨.polynomial 2, [96, 4, 94, 85, 51], ⟨24, true, (60309/250000)⟩⟩, ⟨.polynomial 3, [97, 10, 95, 40, 52], ⟨29, true, (30281/250000)⟩⟩, ⟨.polynomial 4, [87, 83, 86, 5, 56], ⟨126, true, (31177/200000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (31177/200000)⟩, ⟨29, true, (30281/250000)⟩, ⟨24, true, (60309/250000)⟩, ⟨189, true, (301699/1000000)⟩, ⟨569, true, (169547/500000)⟩, ⟨148, true, (341657/1000000)⟩, ⟨128, true, (224359/500000)⟩, ⟨248, true, (176751/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 5, [87, 12, 86, 84, 57], ⟨269, true, (182427/1000000)⟩⟩, ⟨.polynomial 8, [14, 79, 97, 80, 65], ⟨356, true, (91939/500000)⟩⟩, ⟨.polynomial 68, [41, 85, 12, 39, 67], ⟨245, true, (38193/200000)⟩⟩, ⟨.polynomial 9, [41, 75, 95, 82, 51], ⟨15, true, (156051/1000000)⟩⟩, ⟨.polynomial 10, [22, 89, 97, 12, 72], ⟨357, true, (4219/25000)⟩⟩, ⟨.polynomial 11, [13, 75, 35, 81, 58], ⟨378, true, (16517/100000)⟩⟩, ⟨.polynomial 71, [13, 31, 90, 41, 58], ⟨468, true, (41889/250000)⟩⟩, ⟨.polynomial 13, [8, 10, 99, 19, 67], ⟨129, true, (118971/1000000)⟩⟩]
def state45 : List Endpoint := [⟨129, true, (118971/1000000)⟩, ⟨468, true, (41889/250000)⟩, ⟨378, true, (16517/100000)⟩, ⟨357, true, (4219/25000)⟩, ⟨15, true, (156051/1000000)⟩, ⟨245, true, (38193/200000)⟩, ⟨356, true, (91939/500000)⟩, ⟨269, true, (182427/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 15, [44, 78, 20, 84, 55], ⟨279, true, (42493/250000)⟩⟩, ⟨.polynomial 16, [47, 96, 87, 11, 105, 97, 68], ⟨16, true, (85721/500000)⟩⟩, ⟨.polynomial 17, [93, 108, 20, 100, 23, 97, 76], ⟨256, true, (130757/1000000)⟩⟩, ⟨.polynomial 58, [93, 95, 44, 100, 89, 18, 65], ⟨346, true, (147989/1000000)⟩⟩, ⟨.polynomial 20, [15, 102, 24, 90, 4, 89, 66], ⟨369, true, (32079/250000)⟩⟩, ⟨.polynomial 21, [52, 89, 98, 24, 106, 49, 62], ⟨27, true, (145013/1000000)⟩⟩, ⟨.polynomial 69, [52, 33, 28, 107, 106, 9, 76], ⟨157, true, (98369/1000000)⟩⟩, ⟨.polynomial 60, [53, 40, 29, 106, 107, 92, 77], ⟨168, true, (99951/500000)⟩⟩]
def state46 : List Endpoint := [⟨168, true, (99951/500000)⟩, ⟨157, true, (98369/1000000)⟩, ⟨27, true, (145013/1000000)⟩, ⟨369, true, (32079/250000)⟩, ⟨346, true, (147989/1000000)⟩, ⟨256, true, (130757/1000000)⟩, ⟨16, true, (85721/500000)⟩, ⟨279, true, (42493/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 23, [29, 45, 12, 92, 54, 35, 66], ⟨79, true, (81753/500000)⟩⟩, ⟨.polynomial 70, [14, 87, 92, 8, 24, 36, 72], ⟨479, true, (24067/250000)⟩⟩, ⟨.polynomial 24, [4, 111, 103], ⟨25, true, (331013/1000000)⟩⟩, ⟨.polynomial 25, [115, 9, 97], ⟨13, true, (178721/500000)⟩⟩, ⟨.polynomial 61, [114, 3, 2], ⟨49, true, (176387/500000)⟩⟩, ⟨.polynomial 27, [111, 10, 19], ⟨235, true, (81527/200000)⟩⟩, ⟨.polynomial 29, [112, 21, 9], ⟨239, true, (403743/1000000)⟩⟩, ⟨.polynomial 30, [110, 107, 16], ⟨248, true, (88389/250000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (88389/250000)⟩, ⟨239, true, (403743/1000000)⟩, ⟨235, true, (81527/200000)⟩, ⟨49, true, (176387/500000)⟩, ⟨13, true, (178721/500000)⟩, ⟨25, true, (331013/1000000)⟩, ⟨479, true, (24067/250000)⟩, ⟨79, true, (81753/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨248, true, (88389/250000)⟩, ⟨239, true, (403743/1000000)⟩, ⟨235, true, (81527/200000)⟩, ⟨49, true, (176387/500000)⟩, ⟨13, true, (178721/500000)⟩, ⟨25, true, (331013/1000000)⟩, ⟨479, true, (24067/250000)⟩, ⟨79, true, (81753/500000)⟩, ⟨168, true, (99951/500000)⟩, ⟨157, true, (98369/1000000)⟩, ⟨27, true, (145013/1000000)⟩, ⟨369, true, (32079/250000)⟩, ⟨346, true, (147989/1000000)⟩, ⟨279, true, (42493/250000)⟩, ⟨129, true, (118971/1000000)⟩, ⟨468, true, (41889/250000)⟩, ⟨378, true, (16517/100000)⟩, ⟨357, true, (4219/25000)⟩, ⟨269, true, (182427/1000000)⟩, ⟨126, true, (31177/200000)⟩, ⟨29, true, (30281/250000)⟩, ⟨189, true, (301699/1000000)⟩, ⟨569, true, (169547/500000)⟩, ⟨148, true, (341657/1000000)⟩, ⟨237, true, (59997/200000)⟩, ⟨14, true, (172689/500000)⟩, ⟨45, true, (75331/250000)⟩, ⟨289, true, (143447/200000)⟩, ⟨139, true, (201651/1000000)⟩, ⟨89, true, (227339/500000)⟩, ⟨48, true, (3289/12500)⟩, ⟨367, true, (51909/500000)⟩, ⟨37, true, (21717/62500)⟩, ⟨127, true, (40549/200000)⟩, ⟨179, true, (115699/1000000)⟩, ⟨267, true, (103167/1000000)⟩, ⟨456, true, (153519/1000000)⟩, ⟨146, false, (28787/40000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨389, false, (306668629303/500000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨349, false, (101356661029/125000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨125, false, (101841515717/125000000000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨89, false, (216954430639/250000000000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨38, false, (58897564163/125000000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (25033388759/100000000000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23, 24, 25, 27, 28, 29, 32, 33, 34, 36, 38, 39, 40, 41, 42, 44, 53, 55, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [19, 72, 8], ⟨128, true, (448787/1000000)⟩⟩, ⟨.polynomial 35, [17, 66, 60], ⟨389, true, (35117/100000)⟩⟩, ⟨.polynomial 63, [34, 57], ⟨78, true, (18743/100000)⟩⟩, ⟨.polynomial 64, [26, 41], ⟨489, true, (160339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 77, 83, 14, 34, 4, 68], ⟨478, true, (31149/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 77, 82, 89, 30, 80, 28], ⟨146, true, (78463/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [61, 72, 83, 88, 84, 34, 27], ⟨169, true, (155637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [60, 13, 14, 87, 90, 7, 34], ⟨278, true, (21483/62500)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (21483/62500)⟩, ⟨169, true, (155637/1000000)⟩, ⟨146, true, (78463/200000)⟩, ⟨478, true, (31149/200000)⟩, ⟨489, true, (160339/1000000)⟩, ⟨78, true, (18743/100000)⟩, ⟨389, true, (35117/100000)⟩, ⟨128, true, (448787/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [60, 67, 15, 5, 34, 72, 71], ⟨457, true, (4613/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 21, 83, 85, 82, 26, 0], ⟨567, true, (26771/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 77, 29, 86, 23, 75, 44], ⟨679, true, (107219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 78, 30, 87, 38, 9, 32], ⟨689, true, (372809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [61, 27, 84, 86, 32, 15, 41], ⟨69, true, (205519/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [62, 28, 85, 87, 88, 12], ⟨126, true, (31179/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [62, 23, 47, 87, 88, 50, 8], ⟨467, true, (71113/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [59, 3, 33, 87, 15, 11], ⟨468, true, (33519/200000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (33519/200000)⟩, ⟨467, true, (71113/500000)⟩, ⟨126, true, (31179/200000)⟩, ⟨69, true, (205519/1000000)⟩, ⟨689, true, (372809/1000000)⟩, ⟨679, true, (107219/1000000)⟩, ⟨567, true, (26771/250000)⟩, ⟨457, true, (4613/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 22, 81, 86, 83, 10, 9], ⟨167, true, (146667/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [56, 76, 82, 33, 18, 44], ⟨279, true, (169973/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 1, 3, 80, 81, 79, 40], ⟨579, true, (124801/1000000)⟩⟩, ⟨.polynomial 42, [19, 76], ⟨48, true, (52651/200000)⟩⟩, ⟨.polynomial 43, [47, 77], ⟨89, true, (227341/500000)⟩⟩, ⟨.polynomial 46, [42, 60], ⟨139, true, (201653/1000000)⟩⟩, ⟨.polynomial 47, [53, 12], ⟨35, true, (89719/125000)⟩⟩, ⟨.polynomial 48, [58, 12], ⟨289, true, (179309/250000)⟩⟩]
def state50 : List Endpoint := [⟨289, true, (179309/250000)⟩, ⟨35, true, (89719/125000)⟩, ⟨139, true, (201653/1000000)⟩, ⟨89, true, (227341/500000)⟩, ⟨48, true, (52651/200000)⟩, ⟨579, true, (124801/1000000)⟩, ⟨279, true, (169973/1000000)⟩, ⟨167, true, (146667/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨289, true, (179309/250000)⟩, ⟨35, true, (89719/125000)⟩, ⟨139, true, (201653/1000000)⟩, ⟨89, true, (227341/500000)⟩, ⟨48, true, (52651/200000)⟩, ⟨579, true, (124801/1000000)⟩, ⟨279, true, (169973/1000000)⟩, ⟨468, true, (33519/200000)⟩, ⟨126, true, (31179/200000)⟩, ⟨69, true, (205519/1000000)⟩, ⟨689, true, (372809/1000000)⟩, ⟨679, true, (107219/1000000)⟩, ⟨457, true, (4613/40000)⟩, ⟨278, true, (21483/62500)⟩, ⟨478, true, (31149/200000)⟩, ⟨489, true, (160339/1000000)⟩, ⟨239, true, (403743/1000000)⟩, ⟨235, true, (81527/200000)⟩, ⟨13, true, (178721/500000)⟩, ⟨25, true, (331013/1000000)⟩, ⟨168, true, (99951/500000)⟩, ⟨369, true, (32079/250000)⟩, ⟨129, true, (118971/1000000)⟩, ⟨269, true, (182427/1000000)⟩, ⟨189, true, (301699/1000000)⟩, ⟨237, true, (59997/200000)⟩, ⟨179, true, (115699/1000000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨139, false, (110039942021/200000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨135, false, (217363/250000)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨258, false, (161386590967/200000000000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨39, false, (200909895871/250000000000)⟩, ⟨35, false, (217363/250000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (141446958081/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (32637/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 16, 19, 20, 25, 26, 28, 29, 32, 35, 38, 42, 45, 48, 58, 62, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 1, [64, 9, 21], ⟨39, true, (85367/200000)⟩⟩, ⟨.polynomial 50, [63, 62, 13], ⟨45, true, (12053/40000)⟩⟩, ⟨.polynomial 53, [58, 56, 9], ⟨248, true, (70719/200000)⟩⟩, ⟨.polynomial 66, [11, 57, 23], ⟨128, true, (448797/1000000)⟩⟩, ⟨.polynomial 55, [50, 18, 48], ⟨148, true, (68349/200000)⟩⟩, ⟨.polynomial 2, [71, 2, 70, 62, 38], ⟨24, true, (241247/1000000)⟩⟩, ⟨.polynomial 3, [72, 6, 71, 28, 39], ⟨29, true, (60563/500000)⟩⟩, ⟨.polynomial 4, [64, 61, 63, 3, 42], ⟨126, true, (19487/125000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (19487/125000)⟩, ⟨29, true, (60563/500000)⟩, ⟨24, true, (241247/1000000)⟩, ⟨148, true, (68349/200000)⟩, ⟨128, true, (448797/1000000)⟩, ⟨248, true, (70719/200000)⟩, ⟨45, true, (12053/40000)⟩, ⟨39, true, (85367/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [27, 61, 6, 25, 48], ⟨245, true, (7639/40000)⟩⟩, ⟨.polynomial 9, [27, 54, 69, 60, 37], ⟨15, true, (156053/1000000)⟩⟩, ⟨.polynomial 11, [35, 53, 23, 58, 42], ⟨378, true, (165181/1000000)⟩⟩, ⟨.polynomial 71, [8, 21, 65, 26, 42], ⟨468, true, (41903/250000)⟩⟩, ⟨.polynomial 16, [30, 68, 62, 6, 76, 69, 49], ⟨16, true, (34289/200000)⟩⟩, ⟨.polynomial 21, [32, 61, 68, 12, 74, 29, 42], ⟨27, true, (2266/15625)⟩⟩, ⟨.polynomial 60, [32, 24, 16, 73, 74, 63, 53], ⟨168, true, (39983/200000)⟩⟩, ⟨.polynomial 23, [16, 41, 5, 63, 33, 20, 45], ⟨79, true, (163511/1000000)⟩⟩]
def state52 : List Endpoint := [⟨79, true, (163511/1000000)⟩, ⟨168, true, (39983/200000)⟩, ⟨27, true, (2266/15625)⟩, ⟨16, true, (34289/200000)⟩, ⟨468, true, (41903/250000)⟩, ⟨378, true, (165181/1000000)⟩, ⟨15, true, (156053/1000000)⟩, ⟨245, true, (7639/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 70, [7, 59, 63, 22, 13, 21, 50], ⟨479, true, (96287/1000000)⟩⟩, ⟨.polynomial 24, [3, 78, 72], ⟨25, true, (20689/62500)⟩⟩, ⟨.polynomial 25, [82, 5, 68], ⟨13, true, (71489/200000)⟩⟩, ⟨.polynomial 61, [81, 3, 2], ⟨49, true, (176399/500000)⟩⟩, ⟨.polynomial 30, [76, 74, 8], ⟨248, true, (88403/250000)⟩⟩, ⟨.polynomial 62, [13, 75, 6], ⟨128, true, (448811/1000000)⟩⟩, ⟨.polynomial 35, [11, 70, 65], ⟨389, true, (351181/1000000)⟩⟩, ⟨.polynomial 64, [18, 50], ⟨489, true, (8019/50000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (8019/50000)⟩, ⟨389, true, (351181/1000000)⟩, ⟨128, true, (448811/1000000)⟩, ⟨248, true, (88403/250000)⟩, ⟨49, true, (176399/500000)⟩, ⟨13, true, (71489/200000)⟩, ⟨25, true, (20689/62500)⟩, ⟨479, true, (96287/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨489, true, (8019/50000)⟩, ⟨389, true, (351181/1000000)⟩, ⟨128, true, (448811/1000000)⟩, ⟨248, true, (88403/250000)⟩, ⟨49, true, (176399/500000)⟩, ⟨13, true, (71489/200000)⟩, ⟨25, true, (20689/62500)⟩, ⟨479, true, (96287/1000000)⟩, ⟨79, true, (163511/1000000)⟩, ⟨168, true, (39983/200000)⟩, ⟨27, true, (2266/15625)⟩, ⟨468, true, (41903/250000)⟩, ⟨126, true, (19487/125000)⟩, ⟨29, true, (60563/500000)⟩, ⟨289, true, (179309/250000)⟩, ⟨89, true, (227341/500000)⟩, ⟨48, true, (52651/200000)⟩, ⟨279, true, (169973/1000000)⟩, ⟨679, true, (107219/1000000)⟩, ⟨239, true, (403743/1000000)⟩, ⟨369, true, (32079/250000)⟩, ⟨269, true, (182427/1000000)⟩, ⟨189, true, (301699/1000000)⟩, ⟨237, true, (59997/200000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨359, false, (11639/15625)⟩, ⟨289, false, (218861/250000)⟩, ⟨279, false, (181211/500000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨248, false, (31141512829/50000000000)⟩, ⟨123, false, (2546485171/3906250000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨49, false, (204494346623/250000000000)⟩, ⟨28, false, (29525099737/62500000000)⟩, ⟨25, false, (319168595477/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 24, 27, 28, 30, 35, 40, 45, 47, 48, 49, 51, 53, 55, 56, 57, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [34, 44, 50, 10, 16, 3, 39], ⟨478, true, (155773/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [33, 8, 9, 52, 55, 4, 15], ⟨278, true, (343739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [32, 43, 14, 49, 16, 3, 24], ⟨689, true, (93203/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [32, 14, 46, 48, 16, 7, 18], ⟨69, true, (51381/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [33, 15, 47, 49, 50, 6], ⟨126, true, (77949/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [31, 2, 26, 48, 8, 5], ⟨468, true, (20953/125000)⟩⟩, ⟨.polynomial 42, [9, 39], ⟨48, true, (4114/15625)⟩⟩, ⟨.polynomial 1, [60, 3, 27], ⟨39, true, (10671/25000)⟩⟩]
def state54 : List Endpoint := [⟨39, true, (10671/25000)⟩, ⟨48, true, (4114/15625)⟩, ⟨468, true, (20953/125000)⟩, ⟨126, true, (77949/500000)⟩, ⟨69, true, (51381/250000)⟩, ⟨689, true, (93203/250000)⟩, ⟨278, true, (343739/1000000)⟩, ⟨478, true, (155773/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [53, 51, 2], ⟨248, true, (44203/125000)⟩⟩, ⟨.polynomial 66, [4, 52, 18], ⟨128, true, (448813/1000000)⟩⟩, ⟨.polynomial 55, [48, 9, 46], ⟨148, true, (341773/1000000)⟩⟩, ⟨.polynomial 2, [66, 2, 65, 57, 39], ⟨24, true, (193/800)⟩⟩, ⟨.polynomial 4, [58, 55, 57, 2, 41], ⟨126, true, (155899/1000000)⟩⟩, ⟨.polynomial 11, [36, 48, 11, 53, 40], ⟨378, true, (2581/15625)⟩⟩, ⟨.polynomial 71, [5, 11, 57, 14, 40], ⟨468, true, (167629/1000000)⟩⟩, ⟨.polynomial 16, [20, 60, 56, 3, 68, 61, 46], ⟨16, true, (85723/500000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (85723/500000)⟩, ⟨468, true, (167629/1000000)⟩, ⟨378, true, (2581/15625)⟩, ⟨126, true, (155899/1000000)⟩, ⟨24, true, (193/800)⟩, ⟨148, true, (341773/1000000)⟩, ⟨128, true, (448813/1000000)⟩, ⟨248, true, (44203/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 21, [22, 56, 60, 8, 66, 35, 41], ⟨27, true, (72513/500000)⟩⟩, ⟨.polynomial 25, [70, 1, 58], ⟨13, true, (178723/500000)⟩⟩, ⟨.polynomial 30, [63, 61, 3], ⟨248, true, (353629/1000000)⟩⟩, ⟨.polynomial 35, [5, 59, 54], ⟨389, true, (21949/62500)⟩⟩, ⟨.polynomial 64, [9, 44], ⟨489, true, (80197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 65, 71, 4, 14, 2, 60], ⟨478, true, (155781/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [52, 63, 9, 69, 36, 2, 44], ⟨689, true, (372813/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [49, 0, 44, 66, 4, 2], ⟨468, true, (167633/1000000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (167633/1000000)⟩, ⟨689, true, (372813/1000000)⟩, ⟨478, true, (155781/1000000)⟩, ⟨489, true, (80197/500000)⟩, ⟨389, true, (21949/62500)⟩, ⟨248, true, (353629/1000000)⟩, ⟨13, true, (178723/500000)⟩, ⟨27, true, (72513/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨468, true, (167633/1000000)⟩, ⟨689, true, (372813/1000000)⟩, ⟨478, true, (155781/1000000)⟩, ⟨489, true, (80197/500000)⟩, ⟨13, true, (178723/500000)⟩, ⟨289, true, (179309/250000)⟩, ⟨279, true, (169973/1000000)⟩, ⟨679, true, (107219/1000000)⟩, ⟨269, true, (182427/1000000)⟩, ⟨189, false, (10858123877/20000000000)⟩, ⟨289, false, (218861/250000)⟩, ⟨128, false, (41236070363/50000000000)⟩, ⟨234, false, (2529887957/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (148814905459/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 6, 38, 41, 42, 45, 48, 50, 52, 55, 60, 61, 62, 64, 65, 66, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 53, [20, 19, 0], ⟨248, true, (353633/1000000)⟩⟩, ⟨.polynomial 55, [16, 3, 14], ⟨148, true, (341781/1000000)⟩⟩, ⟨.polynomial 2, [30, 1, 29, 23, 13], ⟨24, true, (241251/1000000)⟩⟩, ⟨.polynomial 71, [2, 4, 22, 6, 13], ⟨468, true, (33527/200000)⟩⟩, ⟨.polynomial 16, [8, 24, 21, 1, 30, 25, 16], ⟨16, true, (171447/1000000)⟩⟩, ⟨.polynomial 25, [31, 0, 22], ⟨13, true, (357447/1000000)⟩⟩, ⟨.polynomial 30, [26, 25, 2], ⟨248, true, (70727/200000)⟩⟩, ⟨.polynomial 64, [5, 16], ⟨489, true, (160397/1000000)⟩⟩]
def state57 : List Endpoint := [⟨489, true, (160397/1000000)⟩, ⟨248, true, (70727/200000)⟩, ⟨13, true, (357447/1000000)⟩, ⟨16, true, (171447/1000000)⟩, ⟨468, true, (33527/200000)⟩, ⟨24, true, (241251/1000000)⟩, ⟨148, true, (341781/1000000)⟩, ⟨248, true, (353633/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,8, true⟩, [18, 9, 16, 27, 1, 0], ⟨468, true, (41909/250000)⟩⟩, ⟨.polynomial 53, [29, 28, 0], ⟨248, true, (88409/250000)⟩⟩, ⟨.polynomial 71, [0, 11, 29, 2, 20], ⟨468, true, (167637/1000000)⟩⟩, ⟨.polynomial 30, [31, 30, 0], ⟨248, true, (353637/1000000)⟩⟩]
def state58 : List Endpoint := [⟨248, true, (353637/1000000)⟩, ⟨468, true, (167637/1000000)⟩, ⟨248, true, (88409/250000)⟩, ⟨468, true, (41909/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-357447/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-353637/1000000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-179309/250000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-169973/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-107219/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
  · have he := hb (⟨13, true, (357447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((357447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨248, true, (353637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((353637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (179309/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((179309/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (169973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((169973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (107219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((107219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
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

def terminalBox : Box := [((151201/1000000),(462491/1000000)), ((128641/1000000),(200751/500000)), ((620041/1000000),(867519/1000000)), ((571657/1000000),(867519/1000000)), ((571657/1000000),(867519/1000000)), ((312387/500000),(874141/1000000)), ((4849/12500),(153293/250000)), ((37883/250000),(369301/1000000)), ((31097/100000),(243489/500000)), ((470403/1000000),(151643/200000)), ((422917/500000),1), ((20729/125000),(230997/500000)), ((128641/1000000),(87981/250000)), ((411541/500000),1)]

def box0 : Box := [((67027/500000),(464039/1000000)), ((7843/62500),(419501/1000000)), ((309661/500000),(217363/250000)), ((112863/200000),(217363/250000)), ((558151/1000000),(217363/250000)), ((124677/200000),(218789/250000)), ((373757/1000000),(39279/62500)), ((28311/200000),(37881/100000)), ((291099/1000000),(243489/500000)), ((463557/1000000),(153269/200000)), ((837549/1000000),1), ((159933/1000000),(46507/100000)), ((7843/62500),(14293/40000)), ((407221/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(67027/500000)⟩, ⟨1,1,true,(7843/62500)⟩, ⟨2,11,true,(159933/1000000)⟩, ⟨3,0,false,(464039/1000000)⟩, ⟨4,12,true,(7843/62500)⟩, ⟨5,3,true,(112863/200000)⟩, ⟨5,11,false,(46507/100000)⟩, ⟨6,1,false,(419501/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((67027/500000),(464039/1000000)), ((7843/62500),(419501/1000000)), ((309661/500000),(434463/500000)), ((112863/200000),(217363/250000)), ((558151/1000000),(217363/250000)), ((124677/200000),(437497/500000)), ((373757/1000000),(622067/1000000)), ((28311/200000),(37881/100000)), ((151587/500000),(243489/500000)), ((463557/1000000),(153007/200000)), ((210681/250000),1), ((159933/1000000),(46507/100000)), ((7843/62500),(14293/40000)), ((164031/200000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(210681/250000)⟩, ⟨6,13,true,(164031/200000)⟩, ⟨7,2,false,(434463/500000)⟩, ⟨8,5,false,(437497/500000)⟩, ⟨9,6,false,(622067/1000000)⟩, ⟨10,8,true,(295461/1000000)⟩, ⟨11,8,true,(151587/500000)⟩, ⟨12,9,false,(153007/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((67027/500000),(464039/1000000)), ((7843/62500),(417961/1000000)), ((309661/500000),(434463/500000)), ((112863/200000),(217363/250000)), ((558151/1000000),(434463/500000)), ((124677/200000),(437453/500000)), ((47301/125000),(622067/1000000)), ((18139/125000),(371681/1000000)), ((151587/500000),(243489/500000)), ((46593/100000),(153007/200000)), ((210681/250000),1), ((159933/1000000),(46507/100000)), ((7843/62500),(8897/25000)), ((164031/200000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(18139/125000)⟩, ⟨14,7,false,(371681/1000000)⟩, ⟨15,1,false,(417961/1000000)⟩, ⟨15,6,true,(47301/125000)⟩, ⟨16,12,false,(8897/25000)⟩, ⟨17,9,true,(46593/100000)⟩, ⟨18,4,false,(434463/500000)⟩, ⟨19,5,false,(437453/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((145383/1000000),(464039/1000000)), ((3187/25000),(417961/1000000)), ((619499/1000000),(434463/500000)), ((112863/200000),(434463/500000)), ((112863/200000),(434463/500000)), ((623763/1000000),(437453/500000)), ((47301/125000),(622067/1000000)), ((18139/125000),(371681/1000000)), ((151587/500000),(243489/500000)), ((46593/100000),(153007/200000)), ((210681/250000),1), ((159933/1000000),(46507/100000)), ((125531/1000000),(8897/25000)), ((164031/200000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(125531/1000000)⟩, ⟨21,1,true,(125531/1000000)⟩, ⟨22,2,true,(619499/1000000)⟩, ⟨22,5,true,(623763/1000000)⟩, ⟨23,3,false,(434463/500000)⟩, ⟨23,4,true,(112863/200000)⟩, ⟨0,0,true,(145383/1000000)⟩, ⟨1,1,true,(3187/25000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((145383/1000000),(23177/50000)), ((3187/25000),(83397/200000)), ((619499/1000000),(434463/500000)), ((142663/250000),(434463/500000)), ((112863/200000),(434463/500000)), ((623763/1000000),(437453/500000)), ((47301/125000),(622067/1000000)), ((18139/125000),(371681/1000000)), ((151587/500000),(243489/500000)), ((46593/100000),(153007/200000)), ((211179/250000),1), ((165347/1000000),(463621/1000000)), ((3187/25000),(8897/25000)), ((205507/250000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(165347/1000000)⟩, ⟨3,0,false,(23177/50000)⟩, ⟨4,12,true,(3187/25000)⟩, ⟨5,3,true,(142663/250000)⟩, ⟨5,11,false,(463621/1000000)⟩, ⟨6,1,false,(83397/200000)⟩, ⟨6,10,true,(211179/250000)⟩, ⟨6,13,true,(205507/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((145383/1000000),(23177/50000)), ((3187/25000),(83397/200000)), ((619499/1000000),(867819/1000000)), ((142663/250000),(434463/500000)), ((112863/200000),(434463/500000)), ((623763/1000000),(87457/100000)), ((47301/125000),(61749/100000)), ((74551/500000),(370591/1000000)), ((307/1000),(243489/500000)), ((46593/100000),(761679/1000000)), ((211179/250000),1), ((165347/1000000),(463621/1000000)), ((3187/25000),(177587/500000)), ((205507/250000),1)]
def cutGroup5 : List Cut := [⟨7,2,false,(867819/1000000)⟩, ⟨8,5,false,(87457/100000)⟩, ⟨9,6,false,(61749/100000)⟩, ⟨11,8,true,(307/1000)⟩, ⟨11,12,false,(177587/500000)⟩, ⟨12,9,false,(761679/1000000)⟩, ⟨13,7,true,(74551/500000)⟩, ⟨14,7,false,(370591/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((145383/1000000),(23177/50000)), ((31893/250000),(20453/50000)), ((619499/1000000),(867819/1000000)), ((142663/250000),(434463/500000)), ((112863/200000),(867819/1000000)), ((623763/1000000),(437191/500000)), ((384227/1000000),(61749/100000)), ((74551/500000),(370591/1000000)), ((307/1000),(243489/500000)), ((234791/500000),(761679/1000000)), ((211179/250000),1), ((165347/1000000),(463621/1000000)), ((31893/250000),(17719/50000)), ((205507/250000),1)]
def cutGroup6 : List Cut := [⟨15,1,false,(20453/50000)⟩, ⟨15,6,true,(384227/1000000)⟩, ⟨16,12,false,(17719/50000)⟩, ⟨17,9,true,(234791/500000)⟩, ⟨18,4,false,(867819/1000000)⟩, ⟨19,5,false,(437191/500000)⟩, ⟨20,12,true,(31893/250000)⟩, ⟨21,1,true,(31893/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((151201/1000000),(462491/1000000)), ((64299/500000),(20453/50000)), ((61987/100000),(867819/1000000)), ((142663/250000),(867819/1000000)), ((142663/250000),(867819/1000000)), ((312279/500000),(437191/500000)), ((384227/1000000),(61749/100000)), ((74551/500000),(370591/1000000)), ((307/1000),(243489/500000)), ((234791/500000),(761679/1000000)), ((211179/250000),1), ((20729/125000),(463621/1000000)), ((31893/250000),(17719/50000)), ((205507/250000),1)]
def cutGroup7 : List Cut := [⟨22,2,true,(61987/100000)⟩, ⟨22,5,true,(312279/500000)⟩, ⟨23,3,false,(867819/1000000)⟩, ⟨23,4,true,(142663/250000)⟩, ⟨0,0,true,(151201/1000000)⟩, ⟨1,1,true,(64299/500000)⟩, ⟨2,11,true,(20729/125000)⟩, ⟨3,0,false,(462491/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((151201/1000000),(462491/1000000)), ((64299/500000),(20453/50000)), ((61987/100000),(867519/1000000)), ((571657/1000000),(867819/1000000)), ((142663/250000),(867819/1000000)), ((312279/500000),(54637/62500)), ((384227/1000000),(153293/250000)), ((74551/500000),(370591/1000000)), ((307/1000),(243489/500000)), ((234791/500000),(761679/1000000)), ((422917/500000),1), ((20729/125000),(230997/500000)), ((64299/500000),(17719/50000)), ((411541/500000),1)]
def cutGroup8 : List Cut := [⟨4,12,true,(64299/500000)⟩, ⟨5,3,true,(571657/1000000)⟩, ⟨5,11,false,(230997/500000)⟩, ⟨6,10,true,(422917/500000)⟩, ⟨6,13,true,(411541/500000)⟩, ⟨7,2,false,(867519/1000000)⟩, ⟨8,5,false,(54637/62500)⟩, ⟨9,6,false,(153293/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((151201/1000000),(462491/1000000)), ((64299/500000),(200751/500000)), ((61987/100000),(867519/1000000)), ((571657/1000000),(867819/1000000)), ((142663/250000),(867819/1000000)), ((312279/500000),(54637/62500)), ((4849/12500),(153293/250000)), ((37883/250000),(369301/1000000)), ((31097/100000),(243489/500000)), ((470403/1000000),(151643/200000)), ((422917/500000),1), ((20729/125000),(230997/500000)), ((64299/500000),(87981/250000)), ((411541/500000),1)]
def cutGroup9 : List Cut := [⟨11,8,true,(31097/100000)⟩, ⟨11,12,false,(87981/250000)⟩, ⟨12,9,false,(151643/200000)⟩, ⟨13,7,true,(37883/250000)⟩, ⟨14,7,false,(369301/1000000)⟩, ⟨15,1,false,(200751/500000)⟩, ⟨15,6,true,(4849/12500)⟩, ⟨17,9,true,(470403/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,4,false,(867519/1000000)⟩, ⟨19,5,false,(874141/1000000)⟩, ⟨20,12,true,(128641/1000000)⟩, ⟨21,1,true,(128641/1000000)⟩, ⟨22,2,true,(620041/1000000)⟩, ⟨22,5,true,(312387/500000)⟩, ⟨23,3,false,(867519/1000000)⟩, ⟨23,4,true,(571657/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  exact coordinate_bounds p hbox hs hstate58


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-74363295331/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-15186851551/100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3423395349/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2343980183/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-49512865887/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-54865006147/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-42381426663/250000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-55725785719/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-57100074239/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((8393108993/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-59220591751/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-111849696019/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((32661317271/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6990556983/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[4]),(-1,[3])]
def factor3 : Polynomial := [(1,[5]),(-1,[3])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[0]), ((462491/1000000),[])]
def factor14 : Polynomial := [(-1,[2]), ((867519/1000000),[])]
def factor15 : Polynomial := [(1,[1]), ((-128641/1000000),[])]
def factor16 : Polynomial := [(1,[3]), ((-571657/1000000),[])]
def factor17 : Polynomial := [(1,[0]), ((-151201/1000000),[])]
def factor18 : Polynomial := [(-1,[4]), ((867519/1000000),[])]
def factor19 : Polynomial := [(1,[7]), ((-37883/250000),[])]
def factor20 : Polynomial := [(1,[6]), ((-4849/12500),[])]
def factor21 : Polynomial := [(-1,[8]), ((243489/500000),[])]
def factor22 : Polynomial := [(-1,[11]), ((230997/500000),[])]
def factor23 : Polynomial := [(-1,[10]), (1,[])]
def factor24 : Polynomial := [(-1,[3]), ((867519/1000000),[])]
def factor25 : Polynomial := [(1,[9]), ((-470403/1000000),[])]
def factor26 : Polynomial := [(-1,[13]), (1,[])]
def factor27 : Polynomial := [(-1,[9]), ((151643/200000),[])]
def factor28 : Polynomial := [(1,[5]), ((-312387/500000),[])]
def factor29 : Polynomial := [(-1,[5]), ((874141/1000000),[])]
def factor30 : Polynomial := [(1,[11]), ((-20729/125000),[])]
def factor31 : Polynomial := [(1,[12]), ((-128641/1000000),[])]
def factor32 : Polynomial := [(1,[13]), ((-411541/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32], [(70,[13, 14]), (47,[15, 16]), (19,[17, 18]), (16,[15, 19]), (16,[13, 20]), (19,[13, 21]), (63,[15, 22]), (53,[17, 23]), (10,[14, 24]), (45,[14, 19]), (27,[14, 25]), (27,[14, 26]), (47,[24, 20]), (19,[18, 27]), (26,[28, 21]), (26,[29, 23]), (10,[19, 23]), (8,[21, 30]), (8,[27, 23]), (8,[21, 26]), (8,[27, 31]), (27,[23, 32]), (34,[30, 31]), (10,[0]), (30,[1, 17]), (55,[1, 29]), (10,[1, 22]), (11,[2]), (2,[3]), (100,[4]), (19,[5]), (53,[6]), (47,[7]), (63,[8]), (55,[9]), (27,[10]), (26,[11]), (34,[12])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (462491/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (867519/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (128641/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (571657/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (151201/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (867519/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (37883/250000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (4849/12500) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (243489/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (230997/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (867519/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (470403/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (151643/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (312387/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (874141/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (20729/125000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (128641/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (411541/500000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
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
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(243489/500000),true⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmpl
