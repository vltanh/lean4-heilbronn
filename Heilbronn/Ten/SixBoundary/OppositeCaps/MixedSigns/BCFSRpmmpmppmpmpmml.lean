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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppmpmpmm

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpmpmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmml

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

def splitBox : Box := [((61869/500000),(2369/5000)), ((4943/40000),(463247/1000000)), ((283861/500000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(438131/500000)), ((353757/1000000),(645403/1000000)), ((61869/500000),(75801/200000)), ((288691/1000000),(490723/1000000)), ((213497/500000),(156589/200000)), ((184613/250000),1), ((13051/100000),(117181/250000)), ((4943/40000),(226163/500000)), ((141689/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4791069857/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-91380293157/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11335151121/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-5293333017/100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-22423449923/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-45228855293/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-19743/125000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-18414223671/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-286200467/125000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-68295998041/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨179, false, (276965281203/1000000000000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨379, false, (7902338059/25000000000)⟩, ⟨139, false, (632906791/976562500)⟩, ⟨137, false, (478766783687/1000000000000)⟩, ⟨359, false, (150307/200000)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨248, false, (130517211/200000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨237, false, (23536422823/40000000000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨235, false, (150307/200000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨45, false, (654388766761/1000000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨37, false, (79699965043/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (66641124303/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (86294181991/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (179163487671/500000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (276965281203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((276965281203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (6898644711/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((6898644711/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (81872983329/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((81872983329/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (8565634809/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((8565634809/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (727442679/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((727442679/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (7902338059/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((7902338059/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (632906791/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((632906791/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (478766783687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((478766783687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (150307/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((150307/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (87511/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((87511/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (82095548117/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((82095548117/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (6840687377/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((6840687377/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (91787/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((91787/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (16518009833/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((16518009833/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (150307/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((150307/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (412073448053/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((412073448053/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (130517211/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((130517211/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (68446847/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((68446847/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (23536422823/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((23536422823/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (65854156217/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65854156217/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (150307/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((150307/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (13153515877/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((13153515877/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (92320208713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((92320208713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218156445343/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218156445343/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (16463531941/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((16463531941/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (188131/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((188131/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (654388766761/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((654388766761/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6428090261/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6428090261/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (58864780391/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((58864780391/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (79699965043/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((79699965043/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16463531941/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16463531941/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (87511/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((87511/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (8249903941/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((8249903941/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (4731727333/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((4731727333/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (75143010243/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((75143010243/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (3291938447/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((3291938447/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (485767833/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-485767833/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (270378394737/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-270378394737/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (225924648383/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-225924648383/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (536949/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-536949/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (12489/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-12489/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (66641124303/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-66641124303/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (536949/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-536949/1000000))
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
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (86294181991/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-86294181991/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (179163487671/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-179163487671/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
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
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [31, 83, 76], ⟨357, false, (50311/100000)⟩⟩, ⟨.polynomial 1, [58, 51, 43], ⟨349, true, (102981/250000)⟩⟩, ⟨.polynomial 2, [88, 75, 87, 76, 29], ⟨15, true, (109977/1000000)⟩⟩, ⟨.polynomial 3, [94, 68, 92, 70, 16], ⟨24, true, (42561/200000)⟩⟩, ⟨.polynomial 4, [90, 60, 86, 63, 36], ⟨358, true, (120469/1000000)⟩⟩, ⟨.polynomial 5, [92, 58, 89, 63, 35], ⟨346, true, (126431/1000000)⟩⟩, ⟨.polynomial 6, [91, 62, 88, 64, 38], ⟨138, true, (213039/1000000)⟩⟩, ⟨.polynomial 7, [90, 63, 89, 64, 39], ⟨378, true, (21571/200000)⟩⟩]
def state0 : List Endpoint := [⟨378, true, (21571/200000)⟩, ⟨138, true, (213039/1000000)⟩, ⟨346, true, (126431/1000000)⟩, ⟨358, true, (120469/1000000)⟩, ⟨24, true, (42561/200000)⟩, ⟨15, true, (109977/1000000)⟩, ⟨349, true, (102981/250000)⟩, ⟨357, false, (50311/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 6, 89, 64, 40], ⟨389, true, (85379/500000)⟩⟩, ⟨.polynomial 9, [95, 62, 93, 64, 39], ⟨356, true, (174373/1000000)⟩⟩, ⟨.polynomial 10, [96, 49, 7, 64, 19], ⟨59, true, (21763/200000)⟩⟩, ⟨.polynomial 11, [96, 50, 84, 66, 17], ⟨15, true, (1838/15625)⟩⟩, ⟨.polynomial 11, [97, 51, 85, 67, 36], ⟨139, true, (115767/1000000)⟩⟩, ⟨.polynomial 12, [96, 76, 89, 83, 12], ⟨27, true, (51573/500000)⟩⟩, ⟨.polynomial 12, [97, 77, 90, 84, 48], ⟨357, true, (3453/25000)⟩⟩, ⟨.polynomial 13, [72, 51, 7, 57, 20], ⟨478, true, (98203/1000000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (98203/1000000)⟩, ⟨357, true, (3453/25000)⟩, ⟨27, true, (51573/500000)⟩, ⟨139, true, (115767/1000000)⟩, ⟨15, true, (1838/15625)⟩, ⟨59, true, (21763/200000)⟩, ⟨356, true, (174373/1000000)⟩, ⟨389, true, (85379/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [78, 52, 76, 53, 28], ⟨189, true, (94229/1000000)⟩⟩, ⟨.polynomial 15, [84, 101, 62, 110, 83, 102, 49], ⟨126, true, (15429/125000)⟩⟩, ⟨.polynomial 16, [85, 100, 61, 111, 83, 103, 50], ⟨128, true, (307393/1000000)⟩⟩, ⟨.polynomial 17, [11, 8, 55, 105, 10, 95, 42], ⟨379, true, (10561/100000)⟩⟩, ⟨.polynomial 18, [77, 93, 62, 105, 0, 99, 30], ⟨17, true, (9309/100000)⟩⟩, ⟨.polynomial 19, [106, 87, 74, 17, 105, 88, 42], ⟨16, true, (145473/1000000)⟩⟩, ⟨.polynomial 20, [106, 86, 73, 18, 103, 88, 43], ⟨69, true, (58331/500000)⟩⟩, ⟨.polynomial 21, [82, 113, 103, 94, 109, 89, 55], ⟨256, true, (123763/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (123763/1000000)⟩, ⟨69, true, (58331/500000)⟩, ⟨16, true, (145473/1000000)⟩, ⟨17, true, (9309/100000)⟩, ⟨379, true, (10561/100000)⟩, ⟨128, true, (307393/1000000)⟩, ⟨126, true, (15429/125000)⟩, ⟨189, true, (94229/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [111, 87, 83, 10, 104, 94, 55], ⟨247, true, (567/4000)⟩⟩, ⟨.polynomial 23, [21, 15, 91, 111, 115, 84, 45], ⟨46, true, (15071/100000)⟩⟩, ⟨.polynomial 24, [62, 81, 9, 11, 63, 21, 34], ⟨178, true, (49571/500000)⟩⟩, ⟨.polynomial 25, [93, 20, 88, 85, 92, 80, 46], ⟨468, true, (72657/500000)⟩⟩, ⟨.polynomial 26, [120, 8, 91, 109, 104, 96, 36], ⟨27, true, (108257/1000000)⟩⟩, ⟨.polynomial 27, [24, 7, 104, 82, 111, 70, 60], ⟨168, true, (72829/500000)⟩⟩, ⟨.polynomial 28, [89, 102, 110, 82, 116, 2, 62], ⟨568, true, (167771/1000000)⟩⟩, ⟨.polynomial 29, [117, 68, 19, 11, 116, 69, 40], ⟨79, true, (117599/1000000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (117599/1000000)⟩, ⟨568, true, (167771/1000000)⟩, ⟨168, true, (72829/500000)⟩, ⟨27, true, (108257/1000000)⟩, ⟨468, true, (72657/500000)⟩, ⟨178, true, (49571/500000)⟩, ⟨46, true, (15071/100000)⟩, ⟨247, true, (567/4000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [118, 68, 27, 0, 114, 70, 55], ⟨379, true, (29983/250000)⟩⟩, ⟨.polynomial 31, [100, 69, 14, 75, 98, 70, 37], ⟨279, true, (140247/1000000)⟩⟩, ⟨.polynomial 32, [92, 70, 78, 25, 91, 17, 37], ⟨137, true, (63557/500000)⟩⟩, ⟨.polynomial 33, [6, 111, 98], ⟨25, true, (294257/1000000)⟩⟩, ⟨.polynomial 34, [120, 10, 30], ⟨34, true, (370141/1000000)⟩⟩, ⟨.polynomial 35, [121, 15, 90], ⟨13, true, (331473/1000000)⟩⟩, ⟨.polynomial 36, [122, 15, 89], ⟨39, true, (151331/500000)⟩⟩, ⟨.polynomial 37, [117, 18, 83], ⟨14, true, (27909/100000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (27909/100000)⟩, ⟨39, true, (151331/500000)⟩, ⟨13, true, (331473/1000000)⟩, ⟨34, true, (370141/1000000)⟩, ⟨25, true, (294257/1000000)⟩, ⟨137, true, (63557/500000)⟩, ⟨279, true, (140247/1000000)⟩, ⟨379, true, (29983/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨14, true, (27909/100000)⟩, ⟨39, true, (151331/500000)⟩, ⟨13, true, (331473/1000000)⟩, ⟨34, true, (370141/1000000)⟩, ⟨25, true, (294257/1000000)⟩, ⟨137, true, (63557/500000)⟩, ⟨279, true, (140247/1000000)⟩, ⟨379, true, (29983/250000)⟩, ⟨79, true, (117599/1000000)⟩, ⟨568, true, (167771/1000000)⟩, ⟨168, true, (72829/500000)⟩, ⟨27, true, (108257/1000000)⟩, ⟨468, true, (72657/500000)⟩, ⟨178, true, (49571/500000)⟩, ⟨46, true, (15071/100000)⟩, ⟨247, true, (567/4000)⟩, ⟨256, true, (123763/1000000)⟩, ⟨16, true, (145473/1000000)⟩, ⟨126, true, (15429/125000)⟩, ⟨478, true, (98203/1000000)⟩, ⟨357, true, (3453/25000)⟩, ⟨139, true, (115767/1000000)⟩, ⟨356, true, (174373/1000000)⟩, ⟨138, true, (213039/1000000)⟩, ⟨179, false, (276965281203/1000000000000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨137, false, (478766783687/1000000000000)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨248, false, (130517211/200000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨237, false, (23536422823/40000000000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨45, false, (654388766761/1000000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨37, false, (79699965043/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 25, 27, 30, 33, 40, 41, 42, 43, 44, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 84, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 106, 107, 109, 111, 112, 113, 116, 117, 118, 120, 122, 123, 124, 126, 128, 129, 130, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [84, 8, 59], ⟨49, true, (303599/1000000)⟩⟩, ⟨.polynomial 39, [80, 17, 23], ⟨235, true, (12223/31250)⟩⟩, ⟨.polynomial 40, [81, 20, 69], ⟨123, true, (38679/125000)⟩⟩, ⟨.polynomial 41, [79, 76, 15], ⟨248, true, (165657/500000)⟩⟩, ⟨.polynomial 42, [20, 77, 13], ⟨258, true, (192267/500000)⟩⟩, ⟨.polynomial 43, [80, 11, 61], ⟨259, true, (326247/1000000)⟩⟩, ⟨.polynomial 44, [24, 79, 16], ⟨128, true, (36209/100000)⟩⟩, ⟨.polynomial 45, [77, 14, 66], ⟨349, true, (54857/125000)⟩⟩]
def state5 : List Endpoint := [⟨349, true, (54857/125000)⟩, ⟨128, true, (36209/100000)⟩, ⟨259, true, (326247/1000000)⟩, ⟨258, true, (192267/500000)⟩, ⟨248, true, (165657/500000)⟩, ⟨123, true, (38679/125000)⟩, ⟨235, true, (12223/31250)⟩, ⟨49, true, (303599/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [28, 15, 64], ⟨359, true, (87763/250000)⟩⟩, ⟨.polynomial 47, [38, 16, 33], ⟨139, false, (635801/1000000)⟩⟩, ⟨.polynomial 48, [70, 29, 23], ⟨148, true, (58069/200000)⟩⟩, ⟨.polynomial 49, [30, 70, 66], ⟨489, true, (284203/1000000)⟩⟩, ⟨.polynomial 50, [101, 59], ⟨58, true, (37453/100000)⟩⟩, ⟨.polynomial 51, [15, 61], ⟨17, true, (124877/1000000)⟩⟩, ⟨.polynomial 52, [11, 53], ⟨127, true, (32863/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 90, 97, 26, 104, 13], ⟨357, true, (153279/1000000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (153279/1000000)⟩, ⟨127, true, (32863/250000)⟩, ⟨17, true, (124877/1000000)⟩, ⟨58, true, (37453/100000)⟩, ⟨489, true, (284203/1000000)⟩, ⟨148, true, (58069/200000)⟩, ⟨139, false, (635801/1000000)⟩, ⟨359, true, (87763/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [70, 91, 98, 27, 3, 11], ⟨578, true, (5361/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 90, 97, 109, 25, 23, 72], ⟨679, true, (107121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 40, 101, 106, 99, 39, 75], ⟨169, true, (50129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 3, 101, 106, 100, 40, 76], ⟨179, true, (95419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 87, 37, 108, 23, 91], ⟨346, true, (1281/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 88, 38, 109, 106, 93, 85], ⟨456, true, (146313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 88, 102, 110, 22, 93, 11], ⟨146, true, (83059/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 89, 103, 111, 22, 15, 11], ⟨469, true, (12743/40000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (12743/40000)⟩, ⟨146, true, (83059/250000)⟩, ⟨456, true, (146313/1000000)⟩, ⟨346, true, (1281/10000)⟩, ⟨179, true, (95419/1000000)⟩, ⟨169, true, (50129/500000)⟩, ⟨679, true, (107121/1000000)⟩, ⟨578, true, (5361/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [69, 87, 106, 108, 116, 100, 40], ⟨267, true, (97371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [70, 88, 107, 109, 116, 21, 20], ⟨278, true, (37679/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [70, 86, 12, 110, 112, 95, 49], ⟨378, true, (130821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 6, 103, 106, 31, 116, 112], ⟨56, true, (68131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [69, 7, 104, 107, 121, 30, 28], ⟨16, true, (38259/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 8, 105, 108, 104, 13, 92], ⟨567, true, (101523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [70, 97, 48, 109, 26, 99, 19], ⟨468, true, (38631/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 98, 49, 110, 5, 4, 44], ⟨678, true, (133647/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (133647/1000000)⟩, ⟨468, true, (38631/250000)⟩, ⟨567, true, (101523/1000000)⟩, ⟨16, true, (38259/250000)⟩, ⟨56, true, (68131/200000)⟩, ⟨378, true, (130821/1000000)⟩, ⟨278, true, (37679/125000)⟩, ⟨267, true, (97371/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 92, 17, 47, 26, 93, 89], ⟨579, true, (117759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [70, 2, 106, 109, 110, 26], ⟨126, true, (128121/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [69, 1, 40, 109, 110, 12, 10], ⟨467, true, (130863/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [70, 2, 41, 110, 31, 97, 23], ⟨478, true, (77001/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 96, 41, 106, 27, 97, 93], ⟨579, true, (15051/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 96, 44, 107, 39, 37, 118], ⟨17, true, (92/625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [65, 93, 97, 2, 115, 31, 112], ⟨127, true, (189771/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 94, 98, 3, 16, 49, 20], ⟨167, true, (68951/500000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (68951/500000)⟩, ⟨127, true, (189771/1000000)⟩, ⟨17, true, (92/625)⟩, ⟨579, true, (15051/125000)⟩, ⟨478, true, (77001/500000)⟩, ⟨467, true, (130863/1000000)⟩, ⟨126, true, (128121/1000000)⟩, ⟨579, true, (117759/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (68951/500000)⟩, ⟨127, true, (189771/1000000)⟩, ⟨17, true, (92/625)⟩, ⟨579, true, (15051/125000)⟩, ⟨478, true, (77001/500000)⟩, ⟨467, true, (130863/1000000)⟩, ⟨126, true, (128121/1000000)⟩, ⟨678, true, (133647/1000000)⟩, ⟨468, true, (38631/250000)⟩, ⟨567, true, (101523/1000000)⟩, ⟨16, true, (38259/250000)⟩, ⟨56, true, (68131/200000)⟩, ⟨267, true, (97371/1000000)⟩, ⟨346, true, (1281/10000)⟩, ⟨179, true, (95419/1000000)⟩, ⟨679, true, (107121/1000000)⟩, ⟨578, true, (5361/50000)⟩, ⟨139, false, (635801/1000000)⟩, ⟨39, true, (151331/500000)⟩, ⟨25, true, (294257/1000000)⟩, ⟨379, true, (29983/250000)⟩, ⟨168, true, (72829/500000)⟩, ⟨46, true, (15071/100000)⟩, ⟨139, true, (115767/1000000)⟩, ⟨356, true, (174373/1000000)⟩, ⟨138, true, (213039/1000000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 19, 20, 22, 23, 30, 41, 44, 47, 50, 54, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [26, 50, 3, 16, 19, 83, 82], ⟨27, true, (30519/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [27, 51, 4, 17, 82, 80, 19], ⟨37, true, (338623/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [28, 52, 5, 18, 64, 27, 25], ⟨137, true, (190037/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [29, 53, 6, 19, 27, 63, 62], ⟨367, true, (103969/1000000)⟩⟩, ⟨.polynomial 53, [85, 48], ⟨58, true, (1763/4000)⟩⟩, ⟨.polynomial 54, [1, 14], ⟨35, true, (356171/500000)⟩⟩, ⟨.polynomial 55, [5, 82, 75], ⟨25, true, (67719/200000)⟩⟩, ⟨.polynomial 56, [87, 29, 20], ⟨34, true, (37181/100000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (37181/100000)⟩, ⟨25, true, (67719/200000)⟩, ⟨35, true, (356171/500000)⟩, ⟨58, true, (1763/4000)⟩, ⟨367, true, (103969/1000000)⟩, ⟨137, true, (190037/1000000)⟩, ⟨37, true, (338623/1000000)⟩, ⟨27, true, (30519/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [88, 18, 69], ⟨13, true, (84759/250000)⟩⟩, ⟨.polynomial 58, [86, 11, 63], ⟨14, true, (833/2500)⟩⟩, ⟨.polynomial 59, [83, 22, 6], ⟨237, true, (14717/50000)⟩⟩, ⟨.polynomial 60, [81, 78, 19], ⟨248, true, (85131/250000)⟩⟩, ⟨.polynomial 61, [18, 79, 33], ⟨128, true, (366779/1000000)⟩⟩, ⟨.polynomial 62, [25, 80, 20], ⟨278, true, (162009/500000)⟩⟩, ⟨.polynomial 63, [68, 19, 14], ⟨146, true, (72353/200000)⟩⟩, ⟨.polynomial 64, [19, 68, 65], ⟨489, true, (170001/500000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (170001/500000)⟩, ⟨146, true, (72353/200000)⟩, ⟨278, true, (162009/500000)⟩, ⟨128, true, (366779/1000000)⟩, ⟨248, true, (85131/250000)⟩, ⟨237, true, (14717/50000)⟩, ⟨14, true, (833/2500)⟩, ⟨13, true, (84759/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [68, 25, 16], ⟨156, true, (13297/40000)⟩⟩, ⟨.polynomial 66, [26, 20, 32], ⟨569, true, (82263/250000)⟩⟩, ⟨.polynomial 3, [103, 6, 101, 89, 52], ⟨24, true, (54933/250000)⟩⟩, ⟨.polynomial 4, [13, 82, 98, 85, 66], ⟨358, true, (122537/1000000)⟩⟩, ⟨.polynomial 9, [14, 81, 100, 82, 65], ⟨356, true, (44241/250000)⟩⟩, ⟨.polynomial 67, [12, 1, 100, 83, 67], ⟨138, true, (1759/8000)⟩⟩, ⟨.polynomial 11, [13, 73, 97, 84, 39], ⟨15, true, (128689/1000000)⟩⟩, ⟨.polynomial 68, [14, 37, 98, 20, 63], ⟨139, true, (135463/1000000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (135463/1000000)⟩, ⟨15, true, (128689/1000000)⟩, ⟨138, true, (1759/8000)⟩, ⟨356, true, (44241/250000)⟩, ⟨358, true, (122537/1000000)⟩, ⟨24, true, (54933/250000)⟩, ⟨569, true, (82263/250000)⟩, ⟨156, true, (13297/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [22, 93, 100, 13, 73], ⟨357, true, (39169/250000)⟩⟩, ⟨.polynomial 69, [94, 75, 11, 28, 58], ⟨578, true, (6491/50000)⟩⟩, ⟨.polynomial 70, [27, 76, 12, 40, 59], ⟨178, true, (132279/1000000)⟩⟩, ⟨.polynomial 15, [98, 107, 12, 113, 97, 18, 74], ⟨126, true, (139529/1000000)⟩⟩, ⟨.polynomial 19, [19, 98, 89, 9, 108, 99, 67], ⟨16, true, (77471/500000)⟩⟩, ⟨.polynomial 22, [21, 98, 95, 28, 107, 18, 75], ⟨247, true, (155131/1000000)⟩⟩, ⟨.polynomial 71, [95, 97, 15, 102, 91, 18, 64], ⟨346, true, (139543/1000000)⟩⟩, ⟨.polynomial 25, [101, 9, 98, 96, 19, 92, 69], ⟨468, true, (19371/125000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (19371/125000)⟩, ⟨346, true, (139543/1000000)⟩, ⟨247, true, (155131/1000000)⟩, ⟨16, true, (77471/500000)⟩, ⟨126, true, (139529/1000000)⟩, ⟨178, true, (132279/1000000)⟩, ⟨578, true, (6491/50000)⟩, ⟨357, true, (39169/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [12, 3, 27, 93, 111, 15, 78], ⟨168, true, (87259/500000)⟩⟩, ⟨.polynomial 29, [27, 47, 10, 53, 24, 36, 63], ⟨79, true, (35489/250000)⟩⟩, ⟨.polynomial 30, [28, 84, 14, 0, 113, 37, 75], ⟨379, true, (134349/1000000)⟩⟩, ⟨.polynomial 31, [106, 85, 22, 88, 23, 49, 64], ⟨279, true, (156449/1000000)⟩⟩, ⟨.polynomial 72, [82, 116, 15], ⟨56, false, (302573/500000)⟩⟩, ⟨.polynomial 35, [117, 8, 98], ⟨13, true, (170471/500000)⟩⟩, ⟨.polynomial 41, [108, 105, 6], ⟨248, true, (42621/125000)⟩⟩, ⟨.polynomial 43, [108, 3, 42], ⟨259, true, (369857/1000000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (369857/1000000)⟩, ⟨248, true, (42621/125000)⟩, ⟨13, true, (170471/500000)⟩, ⟨56, false, (302573/500000)⟩, ⟨279, true, (156449/1000000)⟩, ⟨379, true, (134349/1000000)⟩, ⟨79, true, (35489/250000)⟩, ⟨168, true, (87259/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨259, true, (369857/1000000)⟩, ⟨248, true, (42621/125000)⟩, ⟨13, true, (170471/500000)⟩, ⟨56, false, (302573/500000)⟩, ⟨279, true, (156449/1000000)⟩, ⟨379, true, (134349/1000000)⟩, ⟨168, true, (87259/500000)⟩, ⟨346, true, (139543/1000000)⟩, ⟨247, true, (155131/1000000)⟩, ⟨16, true, (77471/500000)⟩, ⟨126, true, (139529/1000000)⟩, ⟨178, true, (132279/1000000)⟩, ⟨578, true, (6491/50000)⟩, ⟨357, true, (39169/250000)⟩, ⟨139, true, (135463/1000000)⟩, ⟨138, true, (1759/8000)⟩, ⟨356, true, (44241/250000)⟩, ⟨569, true, (82263/250000)⟩, ⟨489, true, (170001/500000)⟩, ⟨278, true, (162009/500000)⟩, ⟨14, true, (833/2500)⟩, ⟨25, true, (67719/200000)⟩, ⟨35, true, (356171/500000)⟩, ⟨137, true, (190037/1000000)⟩, ⟨37, true, (338623/1000000)⟩, ⟨27, true, (30519/200000)⟩, ⟨127, true, (189771/1000000)⟩, ⟨17, true, (92/625)⟩, ⟨579, true, (15051/125000)⟩, ⟨478, true, (77001/500000)⟩, ⟨56, true, (68131/200000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 26, 30, 33, 34, 37, 38, 39, 41, 42, 43, 44, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [10, 71, 6], ⟨128, true, (407047/1000000)⟩⟩, ⟨.polynomial 46, [14, 6, 29], ⟨359, true, (411433/1000000)⟩⟩, ⟨.polynomial 48, [61, 31, 13], ⟨148, true, (379281/1000000)⟩⟩, ⟨.polynomial 73, [28, 41], ⟨29, true, (97829/1000000)⟩⟩, ⟨.polynomial 74, [21, 7], ⟨59, true, (33601/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 21, 35, 88, 83, 19, 61], ⟨169, true, (109529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 19, 85, 30, 84, 20, 62], ⟨179, true, (12189/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 72, 16, 90, 88, 77, 70], ⟨456, true, (146321/1000000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (146321/1000000)⟩, ⟨179, true, (12189/125000)⟩, ⟨169, true, (109529/1000000)⟩, ⟨59, true, (33601/250000)⟩, ⟨29, true, (97829/1000000)⟩, ⟨148, true, (379281/1000000)⟩, ⟨359, true, (411433/1000000)⟩, ⟨128, true, (407047/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 72, 85, 91, 28, 77, 5], ⟨146, true, (191269/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 68, 36, 89, 94, 83, 19], ⟨267, true, (79/800)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [57, 69, 37, 90, 92, 77, 25], ⟨378, true, (65833/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 18, 85, 87, 32, 33, 92], ⟨56, true, (176461/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 19, 86, 88, 98, 14, 32], ⟨16, true, (81013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 20, 87, 89, 86, 26, 75], ⟨567, true, (25501/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [57, 79, 24, 90, 15, 81, 11], ⟨468, true, (168447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 80, 25, 91, 34, 4, 26], ⟨678, true, (39729/250000)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (39729/250000)⟩, ⟨468, true, (168447/1000000)⟩, ⟨567, true, (25501/250000)⟩, ⟨16, true, (81013/500000)⟩, ⟨56, true, (176461/500000)⟩, ⟨378, true, (65833/500000)⟩, ⟨267, true, (79/800)⟩, ⟨146, true, (191269/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 75, 42, 24, 16, 76, 72], ⟨579, true, (30597/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 74, 43, 90, 91, 9, 8], ⟨467, true, (2759/20000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [58, 1, 22, 91, 19, 79, 36], ⟨478, true, (163947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 78, 42, 87, 17, 79, 75], ⟨579, true, (126821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 78, 25, 88, 22, 40, 98], ⟨17, true, (40099/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [54, 76, 79, 2, 96, 20, 93], ⟨127, true, (6121/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 77, 80, 3, 13, 28, 16], ⟨167, true, (777/5000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [55, 34, 35, 80, 45, 25, 105], ⟨37, true, (71767/200000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (71767/200000)⟩, ⟨167, true, (777/5000)⟩, ⟨127, true, (6121/31250)⟩, ⟨17, true, (40099/250000)⟩, ⟨579, true, (126821/1000000)⟩, ⟨478, true, (163947/1000000)⟩, ⟨467, true, (2759/20000)⟩, ⟨579, true, (30597/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨37, true, (71767/200000)⟩, ⟨167, true, (777/5000)⟩, ⟨127, true, (6121/31250)⟩, ⟨17, true, (40099/250000)⟩, ⟨579, true, (126821/1000000)⟩, ⟨478, true, (163947/1000000)⟩, ⟨467, true, (2759/20000)⟩, ⟨678, true, (39729/250000)⟩, ⟨468, true, (168447/1000000)⟩, ⟨567, true, (25501/250000)⟩, ⟨16, true, (81013/500000)⟩, ⟨56, true, (176461/500000)⟩, ⟨267, true, (79/800)⟩, ⟨179, true, (12189/125000)⟩, ⟨59, true, (33601/250000)⟩, ⟨29, true, (97829/1000000)⟩, ⟨128, true, (407047/1000000)⟩, ⟨379, true, (134349/1000000)⟩, ⟨178, true, (132279/1000000)⟩, ⟨578, true, (6491/50000)⟩, ⟨357, true, (39169/250000)⟩, ⟨139, true, (135463/1000000)⟩, ⟨138, true, (1759/8000)⟩, ⟨356, true, (44241/250000)⟩, ⟨25, true, (67719/200000)⟩, ⟨35, true, (356171/500000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 17, 19, 20, 23, 29, 35, 36, 37, 38, 39, 40, 45, 46, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [27, 18, 19, 50, 23, 57, 56], ⟨367, true, (21313/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [27, 49, 5, 20, 25, 77, 16], ⟨27, true, (163591/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [28, 50, 6, 21, 60, 24, 23], ⟨137, true, (102809/500000)⟩⟩, ⟨.polynomial 53, [28, 45], ⟨58, true, (452399/1000000)⟩⟩, ⟨.polynomial 54, [3, 13], ⟨35, true, (715419/1000000)⟩⟩, ⟨.polynomial 55, [3, 76, 70], ⟨25, true, (349591/1000000)⟩⟩, ⟨.polynomial 57, [81, 16, 63], ⟨13, true, (174013/500000)⟩⟩, ⟨.polynomial 58, [79, 10, 59], ⟨14, true, (86599/250000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (86599/250000)⟩, ⟨13, true, (174013/500000)⟩, ⟨25, true, (349591/1000000)⟩, ⟨35, true, (715419/1000000)⟩, ⟨58, true, (452399/1000000)⟩, ⟨137, true, (102809/500000)⟩, ⟨27, true, (163591/1000000)⟩, ⟨367, true, (21313/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [76, 20, 7], ⟨237, true, (59663/200000)⟩⟩, ⟨.polynomial 60, [75, 72, 17], ⟨248, true, (354447/1000000)⟩⟩, ⟨.polynomial 62, [22, 73, 17], ⟨278, true, (175333/500000)⟩⟩, ⟨.polynomial 75, [31, 28, 15], ⟨359, true, (208923/500000)⟩⟩, ⟨.polynomial 63, [64, 18, 13], ⟨146, true, (7727/20000)⟩⟩, ⟨.polynomial 76, [65, 18, 31], ⟨148, true, (194613/500000)⟩⟩, ⟨.polynomial 64, [19, 65, 62], ⟨489, true, (349947/1000000)⟩⟩, ⟨.polynomial 65, [65, 24, 16], ⟨156, true, (87601/250000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (87601/250000)⟩, ⟨489, true, (349947/1000000)⟩, ⟨148, true, (194613/500000)⟩, ⟨146, true, (7727/20000)⟩, ⟨359, true, (208923/500000)⟩, ⟨278, true, (175333/500000)⟩, ⟨248, true, (354447/1000000)⟩, ⟨237, true, (59663/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [11, 86, 9, 30, 57], ⟨15, true, (137713/1000000)⟩⟩, ⟨.polynomial 4, [12, 76, 91, 79, 62], ⟨358, true, (30721/250000)⟩⟩, ⟨.polynomial 9, [13, 75, 93, 76, 61], ⟨356, true, (88699/500000)⟩⟩, ⟨.polynomial 67, [12, 1, 93, 77, 63], ⟨138, true, (27659/125000)⟩⟩, ⟨.polynomial 10, [15, 69, 3, 8, 50], ⟨59, true, (17723/125000)⟩⟩, ⟨.polynomial 68, [14, 34, 91, 18, 59], ⟨139, true, (71841/500000)⟩⟩, ⟨.polynomial 12, [22, 87, 93, 13, 69], ⟨357, true, (162663/1000000)⟩⟩, ⟨.polynomial 69, [88, 71, 12, 27, 56], ⟨578, true, (28937/200000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (28937/200000)⟩, ⟨357, true, (162663/1000000)⟩, ⟨139, true, (71841/500000)⟩, ⟨59, true, (17723/125000)⟩, ⟨138, true, (27659/125000)⟩, ⟨356, true, (88699/500000)⟩, ⟨358, true, (30721/250000)⟩, ⟨15, true, (137713/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [26, 72, 13, 37, 57], ⟨178, true, (142749/1000000)⟩⟩, ⟨.polynomial 15, [92, 100, 12, 104, 91, 18, 70], ⟨126, true, (71657/500000)⟩⟩, ⟨.polynomial 77, [93, 82, 12, 94, 16, 83, 60], ⟨346, true, (144203/1000000)⟩⟩, ⟨.polynomial 27, [9, 37, 23, 84, 101, 11, 71], ⟨168, true, (11409/62500)⟩⟩, ⟨.polynomial 29, [23, 41, 11, 45, 21, 32, 58], ⟨79, true, (30259/200000)⟩⟩, ⟨.polynomial 30, [24, 77, 11, 0, 103, 33, 68], ⟨379, true, (138099/1000000)⟩⟩, ⟨.polynomial 31, [97, 78, 46, 81, 20, 43, 59], ⟨279, true, (32851/200000)⟩⟩, ⟨.polynomial 44, [5, 94, 3], ⟨128, true, (209429/500000)⟩⟩]
def state21 : List Endpoint := [⟨128, true, (209429/500000)⟩, ⟨279, true, (32851/200000)⟩, ⟨379, true, (138099/1000000)⟩, ⟨79, true, (30259/200000)⟩, ⟨168, true, (11409/62500)⟩, ⟨346, true, (144203/1000000)⟩, ⟨126, true, (71657/500000)⟩, ⟨178, true, (142749/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [9, 2, 36], ⟨359, true, (427583/1000000)⟩⟩, ⟨.polynomial 48, [85, 38, 8], ⟨148, true, (24981/62500)⟩⟩, ⟨.polynomial 73, [32, 67], ⟨29, true, (104879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 16, 46, 110, 105, 13, 84], ⟨169, true, (113439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 13, 107, 36, 106, 14, 85], ⟨179, true, (49193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [79, 93, 106, 112, 29, 98, 3], ⟨146, true, (394553/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [78, 90, 41, 110, 115, 104, 12], ⟨267, true, (49609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [79, 91, 42, 111, 113, 98, 19], ⟨378, true, (131839/1000000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (131839/1000000)⟩, ⟨267, true, (49609/500000)⟩, ⟨146, true, (394553/1000000)⟩, ⟨179, true, (49193/500000)⟩, ⟨169, true, (113439/1000000)⟩, ⟨29, true, (104879/1000000)⟩, ⟨148, true, (24981/62500)⟩, ⟨359, true, (427583/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨378, true, (131839/1000000)⟩, ⟨267, true, (49609/500000)⟩, ⟨146, true, (394553/1000000)⟩, ⟨179, true, (49193/500000)⟩, ⟨169, true, (113439/1000000)⟩, ⟨29, true, (104879/1000000)⟩, ⟨148, true, (24981/62500)⟩, ⟨359, true, (427583/1000000)⟩, ⟨128, true, (209429/500000)⟩, ⟨279, true, (32851/200000)⟩, ⟨379, true, (138099/1000000)⟩, ⟨168, true, (11409/62500)⟩, ⟨346, true, (144203/1000000)⟩, ⟨126, true, (71657/500000)⟩, ⟨178, true, (142749/1000000)⟩, ⟨578, true, (28937/200000)⟩, ⟨357, true, (162663/1000000)⟩, ⟨139, true, (71841/500000)⟩, ⟨59, true, (17723/125000)⟩, ⟨138, true, (27659/125000)⟩, ⟨356, true, (88699/500000)⟩, ⟨489, true, (349947/1000000)⟩, ⟨278, true, (175333/500000)⟩, ⟨248, true, (354447/1000000)⟩, ⟨14, true, (86599/250000)⟩, ⟨13, true, (174013/500000)⟩, ⟨25, true, (349591/1000000)⟩, ⟨35, true, (715419/1000000)⟩, ⟨137, true, (102809/500000)⟩, ⟨579, true, (126821/1000000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 30, 32, 33, 34, 35, 37, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 12, 70, 72, 26, 27, 77], ⟨56, true, (35619/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 13, 71, 73, 83, 26, 25], ⟨16, true, (82447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 14, 72, 74, 71, 18, 61], ⟨567, true, (2057/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [43, 64, 16, 75, 26, 66, 9], ⟨468, true, (173233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [44, 65, 17, 76, 26, 4, 18], ⟨678, true, (82141/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [44, 34, 14, 74, 28, 63, 26], ⟨478, true, (33783/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [42, 62, 34, 70, 13, 63, 59], ⟨579, true, (16067/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 62, 17, 71, 32, 31, 81], ⟨17, true, (32903/200000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (32903/200000)⟩, ⟨579, true, (16067/125000)⟩, ⟨478, true, (33783/200000)⟩, ⟨678, true, (82141/500000)⟩, ⟨468, true, (173233/1000000)⟩, ⟨567, true, (2057/20000)⟩, ⟨16, true, (82447/500000)⟩, ⟨56, true, (35619/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [40, 60, 63, 2, 79, 16, 76], ⟨127, true, (7899/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [41, 61, 64, 3, 11, 20, 13], ⟨167, true, (160969/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 24, 25, 64, 37, 35, 88], ⟨37, true, (367289/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [42, 25, 26, 65, 10, 9, 84], ⟨67, true, (151593/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 26, 27, 66, 32, 73, 72], ⟨367, true, (21543/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [43, 65, 6, 28, 39, 93, 18], ⟨27, true, (17031/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 66, 7, 29, 76, 33, 31], ⟨137, true, (211667/1000000)⟩⟩, ⟨.polynomial 53, [42, 61], ⟨58, true, (454353/1000000)⟩⟩]
def state24 : List Endpoint := [⟨58, true, (454353/1000000)⟩, ⟨137, true, (211667/1000000)⟩, ⟨27, true, (17031/100000)⟩, ⟨367, true, (21543/200000)⟩, ⟨67, true, (151593/1000000)⟩, ⟨37, true, (367289/1000000)⟩, ⟨167, true, (160969/1000000)⟩, ⟨127, true, (7899/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 54, [3, 13], ⟨35, true, (143483/200000)⟩⟩, ⟨.polynomial 55, [3, 92, 86], ⟨25, true, (35631/100000)⟩⟩, ⟨.polynomial 57, [97, 16, 79], ⟨13, true, (175447/500000)⟩⟩, ⟨.polynomial 58, [95, 11, 75], ⟨14, true, (70103/200000)⟩⟩, ⟨.polynomial 59, [92, 21, 7], ⟨237, true, (299933/1000000)⟩⟩, ⟨.polynomial 60, [91, 88, 17], ⟨248, true, (359233/1000000)⟩⟩, ⟨.polynomial 62, [23, 89, 17], ⟨278, true, (713/2000)⟩⟩, ⟨.polynomial 75, [39, 33, 16], ⟨359, true, (214649/500000)⟩⟩]
def state25 : List Endpoint := [⟨359, true, (214649/500000)⟩, ⟨278, true, (713/2000)⟩, ⟨248, true, (359233/1000000)⟩, ⟨237, true, (299933/1000000)⟩, ⟨14, true, (70103/200000)⟩, ⟨13, true, (175447/500000)⟩, ⟨25, true, (35631/100000)⟩, ⟨35, true, (143483/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 76, [80, 18, 38], ⟨148, true, (50583/125000)⟩⟩, ⟨.polynomial 64, [19, 80, 77], ⟨489, true, (70983/200000)⟩⟩, ⟨.polynomial 65, [80, 23, 16], ⟨156, true, (356819/1000000)⟩⟩, ⟨.polynomial 2, [10, 101, 8, 45, 72], ⟨15, true, (70777/500000)⟩⟩, ⟨.polynomial 4, [11, 91, 106, 94, 77], ⟨358, true, (123109/1000000)⟩⟩, ⟨.polynomial 9, [12, 90, 108, 91, 76], ⟨356, true, (2221/12500)⟩⟩, ⟨.polynomial 67, [11, 1, 108, 92, 78], ⟨138, true, (44353/200000)⟩⟩, ⟨.polynomial 10, [14, 84, 3, 7, 65], ⟨59, true, (72841/500000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (72841/500000)⟩, ⟨138, true, (44353/200000)⟩, ⟨356, true, (2221/12500)⟩, ⟨358, true, (123109/1000000)⟩, ⟨15, true, (70777/500000)⟩, ⟨156, true, (356819/1000000)⟩, ⟨489, true, (70983/200000)⟩, ⟨148, true, (50583/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 68, [13, 35, 106, 17, 74], ⟨139, true, (146793/1000000)⟩⟩, ⟨.polynomial 12, [22, 102, 108, 12, 84], ⟨357, true, (41289/250000)⟩⟩, ⟨.polynomial 69, [103, 86, 11, 27, 71], ⟨578, true, (29673/200000)⟩⟩, ⟨.polynomial 70, [26, 87, 12, 38, 72], ⟨178, true, (145553/1000000)⟩⟩, ⟨.polynomial 15, [107, 115, 38, 119, 106, 17, 85], ⟨126, true, (72281/500000)⟩⟩, ⟨.polynomial 77, [108, 97, 12, 109, 15, 98, 75], ⟨346, true, (1831/12500)⟩⟩, ⟨.polynomial 27, [9, 36, 22, 99, 116, 11, 86], ⟨168, true, (92621/500000)⟩⟩, ⟨.polynomial 29, [22, 42, 11, 49, 20, 32, 73], ⟨79, true, (77267/500000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (77267/500000)⟩, ⟨168, true, (92621/500000)⟩, ⟨346, true, (1831/12500)⟩, ⟨126, true, (72281/500000)⟩, ⟨178, true, (145553/1000000)⟩, ⟨578, true, (29673/200000)⟩, ⟨357, true, (41289/250000)⟩, ⟨139, true, (146793/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨79, true, (77267/500000)⟩, ⟨168, true, (92621/500000)⟩, ⟨346, true, (1831/12500)⟩, ⟨126, true, (72281/500000)⟩, ⟨178, true, (145553/1000000)⟩, ⟨578, true, (29673/200000)⟩, ⟨357, true, (41289/250000)⟩, ⟨139, true, (146793/1000000)⟩, ⟨59, true, (72841/500000)⟩, ⟨138, true, (44353/200000)⟩, ⟨356, true, (2221/12500)⟩, ⟨358, true, (123109/1000000)⟩, ⟨489, true, (70983/200000)⟩, ⟨278, true, (713/2000)⟩, ⟨248, true, (359233/1000000)⟩, ⟨14, true, (70103/200000)⟩, ⟨13, true, (175447/500000)⟩, ⟨25, true, (35631/100000)⟩, ⟨35, true, (143483/200000)⟩, ⟨137, true, (211667/1000000)⟩, ⟨27, true, (17031/100000)⟩, ⟨67, true, (151593/1000000)⟩, ⟨37, true, (367289/1000000)⟩, ⟨17, true, (32903/200000)⟩, ⟨579, true, (16067/125000)⟩, ⟨478, true, (33783/200000)⟩, ⟨567, true, (2057/20000)⟩, ⟨56, true, (35619/100000)⟩, ⟨179, true, (49193/500000)⟩, ⟨128, true, (209429/500000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 32, 33, 34, 37, 39, 43, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [18, 52, 11, 0, 78, 24, 43], ⟨379, true, (34839/250000)⟩⟩, ⟨.polynomial 31, [72, 53, 30, 56, 15, 29, 34], ⟨279, true, (83389/500000)⟩⟩, ⟨.polynomial 72, [50, 81, 12], ⟨56, false, (60443/100000)⟩⟩, ⟨.polynomial 44, [6, 70, 4], ⟨128, true, (105701/250000)⟩⟩, ⟨.polynomial 46, [10, 3, 28], ⟨359, true, (54131/125000)⟩⟩, ⟨.polynomial 48, [61, 30, 9], ⟨148, true, (101867/250000)⟩⟩, ⟨.polynomial 73, [26, 43], ⟨29, true, (54593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 17, 34, 86, 81, 14, 60], ⟨169, true, (57447/500000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (57447/500000)⟩, ⟨29, true, (54593/500000)⟩, ⟨148, true, (101867/250000)⟩, ⟨359, true, (54131/125000)⟩, ⟨128, true, (105701/250000)⟩, ⟨56, false, (60443/100000)⟩, ⟨279, true, (83389/500000)⟩, ⟨379, true, (34839/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 14, 83, 30, 82, 15, 61], ⟨179, true, (24679/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 69, 82, 88, 24, 74, 3], ⟨146, true, (19929/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 66, 33, 86, 91, 80, 13], ⟨267, true, (24843/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 37, 32, 86, 89, 22, 71], ⟨378, true, (132201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 14, 82, 84, 29, 30, 89], ⟨56, true, (358213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [54, 15, 83, 85, 95, 29, 28], ⟨16, true, (82941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 16, 84, 86, 83, 20, 73], ⟨567, true, (103203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [55, 76, 18, 87, 29, 78, 9], ⟨468, true, (175007/1000000)⟩⟩]
def state29 : List Endpoint := [⟨468, true, (175007/1000000)⟩, ⟨567, true, (103203/1000000)⟩, ⟨16, true, (82941/500000)⟩, ⟨56, true, (358213/1000000)⟩, ⟨378, true, (132201/1000000)⟩, ⟨267, true, (24843/250000)⟩, ⟨146, true, (19929/50000)⟩, ⟨179, true, (24679/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [56, 77, 19, 88, 29, 4, 20], ⟨678, true, (82881/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [56, 41, 15, 86, 31, 75, 29], ⟨478, true, (34189/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 74, 37, 82, 13, 75, 71], ⟨579, true, (129117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [54, 74, 18, 83, 35, 34, 93], ⟨17, true, (165927/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [52, 72, 75, 2, 91, 16, 88], ⟨127, true, (198011/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [53, 73, 76, 3, 11, 22, 13], ⟨167, true, (81471/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 26, 27, 76, 40, 38, 100], ⟨37, true, (369969/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [54, 27, 28, 77, 10, 9, 96], ⟨67, true, (38339/250000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (38339/250000)⟩, ⟨37, true, (369969/1000000)⟩, ⟨167, true, (81471/500000)⟩, ⟨127, true, (198011/1000000)⟩, ⟨17, true, (165927/1000000)⟩, ⟨579, true, (129117/1000000)⟩, ⟨478, true, (34189/200000)⟩, ⟨678, true, (82881/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 28, 29, 78, 34, 85, 84], ⟨367, true, (54027/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [55, 77, 6, 30, 42, 105, 18], ⟨27, true, (174283/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 78, 7, 31, 88, 35, 33], ⟨137, true, (106967/500000)⟩⟩, ⟨.polynomial 53, [45, 73], ⟨58, true, (455621/1000000)⟩⟩, ⟨.polynomial 54, [3, 13], ⟨35, true, (718107/1000000)⟩⟩, ⟨.polynomial 55, [3, 104, 98], ⟨25, true, (360283/1000000)⟩⟩, ⟨.polynomial 57, [109, 16, 91], ⟨13, true, (175941/500000)⟩⟩, ⟨.polynomial 58, [107, 11, 87], ⟨14, true, (351927/1000000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (351927/1000000)⟩, ⟨13, true, (175941/500000)⟩, ⟨25, true, (360283/1000000)⟩, ⟨35, true, (718107/1000000)⟩, ⟨58, true, (455621/1000000)⟩, ⟨137, true, (106967/500000)⟩, ⟨27, true, (174283/1000000)⟩, ⟨367, true, (54027/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨14, true, (351927/1000000)⟩, ⟨13, true, (175941/500000)⟩, ⟨25, true, (360283/1000000)⟩, ⟨35, true, (718107/1000000)⟩, ⟨58, true, (455621/1000000)⟩, ⟨137, true, (106967/500000)⟩, ⟨27, true, (174283/1000000)⟩, ⟨367, true, (54027/500000)⟩, ⟨67, true, (38339/250000)⟩, ⟨37, true, (369969/1000000)⟩, ⟨167, true, (81471/500000)⟩, ⟨127, true, (198011/1000000)⟩, ⟨17, true, (165927/1000000)⟩, ⟨579, true, (129117/1000000)⟩, ⟨478, true, (34189/200000)⟩, ⟨678, true, (82881/500000)⟩, ⟨468, true, (175007/1000000)⟩, ⟨567, true, (103203/1000000)⟩, ⟨16, true, (82941/500000)⟩, ⟨56, true, (358213/1000000)⟩, ⟨267, true, (24843/250000)⟩, ⟨146, true, (19929/50000)⟩, ⟨179, true, (24679/250000)⟩, ⟨128, true, (105701/250000)⟩, ⟨379, true, (34839/250000)⟩, ⟨178, true, (145553/1000000)⟩, ⟨357, true, (41289/250000)⟩, ⟨59, true, (72841/500000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 28, 31, 36, 38, 40, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [70, 20, 7], ⟨237, true, (150213/500000)⟩⟩, ⟨.polynomial 60, [69, 66, 17], ⟨248, true, (361007/1000000)⟩⟩, ⟨.polynomial 62, [22, 67, 17], ⟨278, true, (179067/500000)⟩⟩, ⟨.polynomial 75, [29, 27, 16], ⟨359, true, (433629/1000000)⟩⟩, ⟨.polynomial 76, [58, 18, 29], ⟨148, true, (204749/500000)⟩⟩, ⟨.polynomial 64, [19, 58, 55], ⟨489, true, (71389/200000)⟩⟩, ⟨.polynomial 65, [58, 23, 16], ⟨156, true, (71829/200000)⟩⟩, ⟨.polynomial 2, [10, 79, 8, 34, 50], ⟨15, true, (14347/100000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (14347/100000)⟩, ⟨156, true, (71829/200000)⟩, ⟨489, true, (71389/200000)⟩, ⟨148, true, (204749/500000)⟩, ⟨359, true, (433629/1000000)⟩, ⟨278, true, (179067/500000)⟩, ⟨248, true, (361007/1000000)⟩, ⟨237, true, (150213/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 4, [11, 69, 84, 72, 55], ⟨358, true, (123187/1000000)⟩⟩, ⟨.polynomial 9, [12, 68, 86, 69, 54], ⟨356, true, (88889/500000)⟩⟩, ⟨.polynomial 67, [11, 1, 86, 70, 56], ⟨138, true, (13871/62500)⟩⟩, ⟨.polynomial 10, [14, 62, 3, 7, 43], ⟨59, true, (73703/500000)⟩⟩, ⟨.polynomial 68, [13, 34, 84, 17, 52], ⟨139, true, (73971/500000)⟩⟩, ⟨.polynomial 12, [22, 80, 86, 12, 62], ⟨357, true, (165941/1000000)⟩⟩, ⟨.polynomial 69, [81, 64, 11, 27, 49], ⟨578, true, (2336/15625)⟩⟩, ⟨.polynomial 70, [26, 65, 12, 37, 50], ⟨178, true, (146449/1000000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (146449/1000000)⟩, ⟨578, true, (2336/15625)⟩, ⟨357, true, (165941/1000000)⟩, ⟨139, true, (73971/500000)⟩, ⟨59, true, (73703/500000)⟩, ⟨138, true, (13871/62500)⟩, ⟨356, true, (88889/500000)⟩, ⟨358, true, (123187/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 15, [85, 93, 37, 97, 84, 17, 63], ⟨126, true, (18141/125000)⟩⟩, ⟨.polynomial 78, [12, 26, 6, 91, 78, 29, 51], ⟨78, true, (10711/50000)⟩⟩, ⟨.polynomial 77, [87, 76, 13, 88, 16, 77, 54], ⟨346, true, (5889/40000)⟩⟩, ⟨.polynomial 27, [10, 37, 23, 78, 95, 12, 65], ⟨168, true, (5821/31250)⟩⟩, ⟨.polynomial 29, [23, 42, 12, 44, 21, 33, 52], ⟨79, true, (15577/100000)⟩⟩, ⟨.polynomial 30, [24, 71, 12, 0, 97, 34, 62], ⟨379, true, (139803/1000000)⟩⟩, ⟨.polynomial 31, [91, 72, 45, 75, 20, 44, 53], ⟨279, true, (33533/200000)⟩⟩, ⟨.polynomial 72, [69, 100, 13], ⟨56, false, (151083/250000)⟩⟩]
def state34 : List Endpoint := [⟨56, false, (151083/250000)⟩, ⟨279, true, (33533/200000)⟩, ⟨379, true, (139803/1000000)⟩, ⟨79, true, (15577/100000)⟩, ⟨168, true, (5821/31250)⟩, ⟨346, true, (5889/40000)⟩, ⟨78, true, (10711/50000)⟩, ⟨126, true, (18141/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 79, [97, 6, 9], ⟨58, true, (114181/250000)⟩⟩, ⟨.polynomial 44, [8, 90, 5], ⟨128, true, (1061/2500)⟩⟩, ⟨.polynomial 46, [12, 4, 39], ⟨359, true, (434861/1000000)⟩⟩, ⟨.polynomial 48, [81, 41, 11], ⟨148, true, (205197/500000)⟩⟩, ⟨.polynomial 73, [34, 63], ⟨29, true, (111733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 19, 48, 106, 101, 16, 80], ⟨169, true, (115489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 16, 103, 39, 102, 17, 81], ⟨179, true, (49419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [75, 89, 102, 108, 31, 94, 3], ⟨146, true, (100003/250000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (100003/250000)⟩, ⟨179, true, (49419/500000)⟩, ⟨169, true, (115489/1000000)⟩, ⟨29, true, (111733/1000000)⟩, ⟨148, true, (205197/500000)⟩, ⟨359, true, (434861/1000000)⟩, ⟨128, true, (1061/2500)⟩, ⟨58, true, (114181/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [74, 86, 44, 106, 111, 100, 15], ⟨267, true, (49721/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 50, 41, 106, 109, 24, 91], ⟨378, true, (132423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 15, 102, 104, 36, 37, 109], ⟨56, true, (44911/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [74, 16, 103, 105, 115, 36, 35], ⟨16, true, (166221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 17, 104, 106, 103, 22, 93], ⟨567, true, (51657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [75, 96, 20, 107, 35, 98, 9], ⟨468, true, (175671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 97, 21, 108, 35, 4, 22], ⟨678, true, (83139/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [76, 52, 16, 106, 37, 95, 33], ⟨478, true, (171707/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (171707/1000000)⟩, ⟨678, true, (83139/500000)⟩, ⟨468, true, (175671/1000000)⟩, ⟨567, true, (51657/500000)⟩, ⟨16, true, (166221/1000000)⟩, ⟨56, true, (44911/125000)⟩, ⟨378, true, (132423/1000000)⟩, ⟨267, true, (49721/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨478, true, (171707/1000000)⟩, ⟨678, true, (83139/500000)⟩, ⟨468, true, (175671/1000000)⟩, ⟨567, true, (51657/500000)⟩, ⟨16, true, (166221/1000000)⟩, ⟨56, true, (44911/125000)⟩, ⟨267, true, (49721/500000)⟩, ⟨146, true, (100003/250000)⟩, ⟨179, true, (49419/500000)⟩, ⟨169, true, (115489/1000000)⟩, ⟨29, true, (111733/1000000)⟩, ⟨359, true, (434861/1000000)⟩, ⟨128, true, (1061/2500)⟩, ⟨58, true, (114181/250000)⟩, ⟨379, true, (139803/1000000)⟩, ⟨168, true, (5821/31250)⟩, ⟨178, true, (146449/1000000)⟩, ⟨578, true, (2336/15625)⟩, ⟨357, true, (165941/1000000)⟩, ⟨139, true, (73971/500000)⟩, ⟨59, true, (73703/500000)⟩, ⟨138, true, (13871/62500)⟩, ⟨356, true, (88889/500000)⟩, ⟨14, true, (351927/1000000)⟩, ⟨13, true, (175941/500000)⟩, ⟨25, true, (360283/1000000)⟩, ⟨35, true, (718107/1000000)⟩, ⟨137, true, (106967/500000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 18, 20, 24, 25, 26, 27, 28, 29, 30, 40, 41, 42, 43, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 54, 27, 62, 11, 55, 51], ⟨579, true, (129309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 54, 15, 63, 25, 24, 73], ⟨17, true, (8321/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [32, 52, 55, 2, 71, 14, 68], ⟨127, true, (198227/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [33, 53, 56, 3, 10, 18, 12], ⟨167, true, (163709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [33, 20, 21, 56, 30, 28, 80], ⟨37, true, (370853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [34, 21, 22, 57, 10, 9, 76], ⟨67, true, (77001/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 22, 23, 58, 28, 65, 64], ⟨367, true, (27041/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [35, 57, 6, 24, 32, 85, 17], ⟨27, true, (11037/62500)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (11037/62500)⟩, ⟨367, true, (27041/250000)⟩, ⟨67, true, (77001/500000)⟩, ⟨37, true, (370853/1000000)⟩, ⟨167, true, (163709/1000000)⟩, ⟨127, true, (198227/1000000)⟩, ⟨17, true, (8321/50000)⟩, ⟨579, true, (129309/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [36, 58, 7, 25, 68, 29, 27], ⟨137, true, (107383/500000)⟩⟩, ⟨.polynomial 54, [2, 12], ⟨35, true, (89791/125000)⟩⟩, ⟨.polynomial 55, [2, 83, 77], ⟨25, true, (11331/31250)⟩⟩, ⟨.polynomial 57, [88, 15, 70], ⟨13, true, (352221/1000000)⟩⟩, ⟨.polynomial 58, [86, 10, 66], ⟨14, true, (17621/50000)⟩⟩, ⟨.polynomial 59, [83, 19, 6], ⟨237, true, (150303/500000)⟩⟩, ⟨.polynomial 60, [82, 79, 16], ⟨248, true, (361671/1000000)⟩⟩, ⟨.polynomial 62, [21, 80, 16], ⟨278, true, (1121/3125)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (1121/3125)⟩, ⟨248, true, (361671/1000000)⟩, ⟨237, true, (150303/500000)⟩, ⟨14, true, (17621/50000)⟩, ⟨13, true, (352221/1000000)⟩, ⟨25, true, (11331/31250)⟩, ⟨35, true, (89791/125000)⟩, ⟨137, true, (107383/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [34, 30, 15], ⟨359, true, (435053/1000000)⟩⟩, ⟨.polynomial 76, [71, 17, 33], ⟨148, true, (102789/250000)⟩⟩, ⟨.polynomial 64, [18, 71, 68], ⟨489, true, (357707/1000000)⟩⟩, ⟨.polynomial 65, [71, 22, 15], ⟨156, true, (360023/1000000)⟩⟩, ⟨.polynomial 2, [10, 92, 8, 40, 63], ⟨15, true, (144293/1000000)⟩⟩, ⟨.polynomial 4, [11, 82, 97, 85, 68], ⟨358, true, (30803/250000)⟩⟩, ⟨.polynomial 9, [12, 81, 99, 82, 67], ⟨356, true, (177809/1000000)⟩⟩, ⟨.polynomial 67, [11, 1, 99, 83, 69], ⟨138, true, (221993/1000000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (221993/1000000)⟩, ⟨356, true, (177809/1000000)⟩, ⟨358, true, (30803/250000)⟩, ⟨15, true, (144293/1000000)⟩, ⟨156, true, (360023/1000000)⟩, ⟨489, true, (357707/1000000)⟩, ⟨148, true, (102789/250000)⟩, ⟨359, true, (435053/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [14, 75, 3, 7, 56], ⟨59, true, (18509/125000)⟩⟩, ⟨.polynomial 68, [13, 33, 97, 16, 65], ⟨139, true, (74179/500000)⟩⟩, ⟨.polynomial 12, [21, 93, 99, 12, 75], ⟨357, true, (41551/250000)⟩⟩, ⟨.polynomial 69, [94, 77, 11, 26, 62], ⟨578, true, (149897/1000000)⟩⟩, ⟨.polynomial 70, [25, 78, 12, 36, 63], ⟨178, true, (7339/50000)⟩⟩, ⟨.polynomial 15, [98, 106, 36, 110, 97, 17, 76], ⟨126, true, (145327/1000000)⟩⟩, ⟨.polynomial 78, [12, 25, 6, 104, 91, 28, 64], ⟨78, true, (107697/500000)⟩⟩, ⟨.polynomial 77, [100, 89, 13, 101, 16, 90, 67], ⟨346, true, (73743/500000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (73743/500000)⟩, ⟨78, true, (107697/500000)⟩, ⟨126, true, (145327/1000000)⟩, ⟨178, true, (7339/50000)⟩, ⟨578, true, (149897/1000000)⟩, ⟨357, true, (41551/250000)⟩, ⟨139, true, (74179/500000)⟩, ⟨59, true, (18509/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [10, 36, 45, 91, 108, 12, 78], ⟨168, true, (186721/1000000)⟩⟩, ⟨.polynomial 29, [23, 41, 12, 47, 21, 32, 65], ⟨79, true, (156227/1000000)⟩⟩, ⟨.polynomial 30, [24, 84, 12, 0, 110, 33, 75], ⟨379, true, (139957/1000000)⟩⟩, ⟨.polynomial 31, [104, 85, 47, 88, 20, 43, 66], ⟨279, true, (168011/1000000)⟩⟩, ⟨.polynomial 72, [82, 113, 13], ⟨56, false, (604301/1000000)⟩⟩, ⟨.polynomial 79, [110, 6, 9], ⟨58, true, (458291/1000000)⟩⟩, ⟨.polynomial 44, [8, 103, 5], ⟨128, true, (53131/125000)⟩⟩, ⟨.polynomial 46, [12, 4, 38], ⟨359, true, (43547/100000)⟩⟩]
def state41 : List Endpoint := [⟨359, true, (43547/100000)⟩, ⟨128, true, (53131/125000)⟩, ⟨58, true, (458291/1000000)⟩, ⟨56, false, (604301/1000000)⟩, ⟨279, true, (168011/1000000)⟩, ⟨379, true, (139957/1000000)⟩, ⟨79, true, (156227/1000000)⟩, ⟨168, true, (186721/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨359, true, (43547/100000)⟩, ⟨128, true, (53131/125000)⟩, ⟨58, true, (458291/1000000)⟩, ⟨56, false, (604301/1000000)⟩, ⟨279, true, (168011/1000000)⟩, ⟨379, true, (139957/1000000)⟩, ⟨346, true, (73743/500000)⟩, ⟨126, true, (145327/1000000)⟩, ⟨178, true, (7339/50000)⟩, ⟨578, true, (149897/1000000)⟩, ⟨357, true, (41551/250000)⟩, ⟨139, true, (74179/500000)⟩, ⟨59, true, (18509/125000)⟩, ⟨138, true, (221993/1000000)⟩, ⟨356, true, (177809/1000000)⟩, ⟨358, true, (30803/250000)⟩, ⟨489, true, (357707/1000000)⟩, ⟨278, true, (1121/3125)⟩, ⟨248, true, (361671/1000000)⟩, ⟨14, true, (17621/50000)⟩, ⟨13, true, (352221/1000000)⟩, ⟨25, true, (11331/31250)⟩, ⟨35, true, (89791/125000)⟩, ⟨137, true, (107383/500000)⟩, ⟨27, true, (11037/62500)⟩, ⟨67, true, (77001/500000)⟩, ⟨37, true, (370853/1000000)⟩, ⟨17, true, (8321/50000)⟩, ⟨579, true, (129309/1000000)⟩, ⟨478, true, (171707/1000000)⟩, ⟨567, true, (51657/500000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 38, 39, 40, 43, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [57, 29, 8], ⟨148, true, (411487/1000000)⟩⟩, ⟨.polynomial 73, [25, 39], ⟨29, true, (56607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 12, 78, 28, 77, 13, 56], ⟨179, true, (98883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 64, 77, 83, 22, 69, 2], ⟨146, true, (200263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [51, 65, 78, 84, 31, 27, 12], ⟨167, true, (41021/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 62, 32, 82, 87, 76, 12], ⟨267, true, (49733/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 36, 31, 82, 85, 21, 67], ⟨378, true, (66249/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 13, 78, 80, 28, 29, 85], ⟨56, true, (359869/1000000)⟩⟩]
def state42 : List Endpoint := [⟨56, true, (359869/1000000)⟩, ⟨378, true, (66249/500000)⟩, ⟨267, true, (49733/500000)⟩, ⟨167, true, (41021/250000)⟩, ⟨146, true, (200263/500000)⟩, ⟨179, true, (98883/1000000)⟩, ⟨29, true, (56607/500000)⟩, ⟨148, true, (411487/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 14, 79, 81, 91, 28, 27], ⟨16, true, (166339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 15, 80, 82, 79, 19, 69], ⟨567, true, (103351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 72, 17, 83, 28, 74, 9], ⟨468, true, (175919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 73, 18, 84, 28, 4, 19], ⟨678, true, (83231/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [52, 40, 16, 82, 30, 71, 28], ⟨478, true, (10749/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 70, 36, 78, 13, 71, 67], ⟨579, true, (64687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 70, 19, 79, 34, 33, 89], ⟨17, true, (166591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [48, 68, 71, 2, 87, 16, 84], ⟨127, true, (39663/200000)⟩⟩]
def state43 : List Endpoint := [⟨127, true, (39663/200000)⟩, ⟨17, true, (166591/1000000)⟩, ⟨579, true, (64687/500000)⟩, ⟨478, true, (10749/62500)⟩, ⟨678, true, (83231/500000)⟩, ⟨468, true, (175919/1000000)⟩, ⟨567, true, (103351/1000000)⟩, ⟨16, true, (166339/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [48, 24, 25, 71, 38, 36, 95], ⟨37, true, (371167/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 25, 26, 72, 9, 8, 91], ⟨67, true, (15427/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 26, 27, 73, 32, 80, 79], ⟨367, true, (27051/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [50, 72, 5, 28, 40, 100, 17], ⟨27, true, (177923/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 73, 6, 29, 83, 33, 31], ⟨137, true, (107533/500000)⟩⟩, ⟨.polynomial 54, [2, 11], ⟨35, true, (143681/200000)⟩⟩, ⟨.polynomial 55, [2, 98, 92], ⟨25, true, (363923/1000000)⟩⟩, ⟨.polynomial 57, [103, 14, 85], ⟨13, true, (352339/1000000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (352339/1000000)⟩, ⟨25, true, (363923/1000000)⟩, ⟨35, true, (143681/200000)⟩, ⟨137, true, (107533/500000)⟩, ⟨27, true, (177923/1000000)⟩, ⟨367, true, (27051/250000)⟩, ⟨67, true, (15427/100000)⟩, ⟨37, true, (371167/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [101, 9, 81], ⟨14, true, (352591/1000000)⟩⟩, ⟨.polynomial 59, [98, 19, 6], ⟨237, true, (30067/100000)⟩⟩, ⟨.polynomial 60, [97, 94, 15], ⟨248, true, (361919/1000000)⟩⟩, ⟨.polynomial 62, [21, 95, 15], ⟨278, true, (22433/62500)⟩⟩, ⟨.polynomial 75, [38, 33, 14], ⟨359, true, (87107/200000)⟩⟩, ⟨.polynomial 76, [86, 16, 37], ⟨148, true, (102941/250000)⟩⟩, ⟨.polynomial 64, [17, 86, 83], ⟨489, true, (11187/31250)⟩⟩, ⟨.polynomial 65, [86, 21, 26], ⟨156, true, (72087/200000)⟩⟩]
def state45 : List Endpoint := [⟨156, true, (72087/200000)⟩, ⟨489, true, (11187/31250)⟩, ⟨148, true, (102941/250000)⟩, ⟨359, true, (87107/200000)⟩, ⟨278, true, (22433/62500)⟩, ⟨248, true, (361919/1000000)⟩, ⟨237, true, (30067/100000)⟩, ⟨14, true, (352591/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨156, true, (72087/200000)⟩, ⟨489, true, (11187/31250)⟩, ⟨148, true, (102941/250000)⟩, ⟨359, true, (87107/200000)⟩, ⟨278, true, (22433/62500)⟩, ⟨248, true, (361919/1000000)⟩, ⟨237, true, (30067/100000)⟩, ⟨14, true, (352591/1000000)⟩, ⟨13, true, (352339/1000000)⟩, ⟨25, true, (363923/1000000)⟩, ⟨35, true, (143681/200000)⟩, ⟨137, true, (107533/500000)⟩, ⟨27, true, (177923/1000000)⟩, ⟨67, true, (15427/100000)⟩, ⟨37, true, (371167/1000000)⟩, ⟨127, true, (39663/200000)⟩, ⟨17, true, (166591/1000000)⟩, ⟨579, true, (64687/500000)⟩, ⟨478, true, (10749/62500)⟩, ⟨567, true, (103351/1000000)⟩, ⟨16, true, (166339/1000000)⟩, ⟨146, true, (200263/500000)⟩, ⟨179, true, (98883/1000000)⟩, ⟨128, true, (53131/125000)⟩, ⟨58, true, (458291/1000000)⟩, ⟨379, true, (139957/1000000)⟩, ⟨59, true, (18509/125000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 28, 29, 33, 34, 37, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 2, [10, 71, 8, 26, 42], ⟨15, true, (4519/31250)⟩⟩, ⟨.polynomial 4, [11, 61, 76, 64, 47], ⟨358, true, (6161/50000)⟩⟩, ⟨.polynomial 9, [12, 60, 78, 61, 46], ⟨356, true, (8891/50000)⟩⟩, ⟨.polynomial 67, [11, 1, 78, 62, 48], ⟨138, true, (222013/1000000)⟩⟩, ⟨.polynomial 10, [14, 54, 3, 7, 35], ⟨59, true, (37079/250000)⟩⟩, ⟨.polynomial 68, [13, 27, 76, 16, 44], ⟨139, true, (37127/250000)⟩⟩, ⟨.polynomial 12, [20, 72, 78, 12, 54], ⟨357, true, (83149/500000)⟩⟩, ⟨.polynomial 69, [73, 56, 11, 24, 41], ⟨578, true, (75017/500000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (75017/500000)⟩, ⟨357, true, (83149/500000)⟩, ⟨139, true, (37127/250000)⟩, ⟨59, true, (37079/250000)⟩, ⟨138, true, (222013/1000000)⟩, ⟨356, true, (8891/50000)⟩, ⟨358, true, (6161/50000)⟩, ⟨15, true, (4519/31250)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 70, [23, 57, 12, 30, 42], ⟨178, true, (146903/1000000)⟩⟩, ⟨.polynomial 15, [77, 85, 30, 89, 76, 17, 55], ⟨126, true, (72699/500000)⟩⟩, ⟨.polynomial 78, [12, 24, 6, 83, 70, 26, 43], ⟨78, true, (215819/1000000)⟩⟩, ⟨.polynomial 77, [79, 68, 13, 80, 16, 69, 46], ⟨346, true, (73791/500000)⟩⟩, ⟨.polynomial 27, [10, 32, 36, 70, 87, 12, 57], ⟨168, true, (187037/1000000)⟩⟩, ⟨.polynomial 29, [23, 35, 12, 38, 21, 30, 44], ⟨79, true, (19549/125000)⟩⟩, ⟨.polynomial 30, [24, 63, 12, 0, 89, 31, 54], ⟨379, true, (140011/1000000)⟩⟩, ⟨.polynomial 31, [83, 64, 38, 67, 20, 37, 45], ⟨279, true, (168147/1000000)⟩⟩]
def state47 : List Endpoint := [⟨279, true, (168147/1000000)⟩, ⟨379, true, (140011/1000000)⟩, ⟨79, true, (19549/125000)⟩, ⟨168, true, (187037/1000000)⟩, ⟨346, true, (73791/500000)⟩, ⟨78, true, (215819/1000000)⟩, ⟨126, true, (72699/500000)⟩, ⟨178, true, (146903/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 72, [61, 92, 13], ⟨56, false, (60429/100000)⟩⟩, ⟨.polynomial 79, [89, 6, 9], ⟨58, true, (458853/1000000)⟩⟩, ⟨.polynomial 44, [8, 82, 5], ⟨128, true, (85087/200000)⟩⟩, ⟨.polynomial 46, [12, 4, 36], ⟨359, true, (435683/1000000)⟩⟩, ⟨.polynomial 48, [73, 38, 11], ⟨148, true, (411887/1000000)⟩⟩, ⟨.polynomial 73, [33, 55], ⟨29, true, (114067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 15, 94, 36, 93, 16, 72], ⟨179, true, (49449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 80, 93, 99, 30, 85, 2], ⟨146, true, (400709/1000000)⟩⟩]
def state48 : List Endpoint := [⟨146, true, (400709/1000000)⟩, ⟨179, true, (49449/500000)⟩, ⟨29, true, (114067/1000000)⟩, ⟨148, true, (411887/1000000)⟩, ⟨359, true, (435683/1000000)⟩, ⟨128, true, (85087/200000)⟩, ⟨58, true, (458853/1000000)⟩, ⟨56, false, (60429/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 81, 94, 100, 40, 35, 15], ⟨167, true, (41063/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [66, 78, 41, 98, 103, 92, 15], ⟨267, true, (3979/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 45, 39, 98, 101, 24, 83], ⟨378, true, (66263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 15, 94, 96, 36, 37, 101], ⟨56, true, (360191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 16, 95, 97, 107, 36, 35], ⟨16, true, (8319/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 17, 96, 98, 95, 22, 85], ⟨567, true, (25841/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 88, 20, 99, 35, 90, 9], ⟨468, true, (17601/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 89, 21, 100, 35, 4, 22], ⟨678, true, (166529/1000000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (166529/1000000)⟩, ⟨468, true, (17601/100000)⟩, ⟨567, true, (25841/250000)⟩, ⟨16, true, (8319/50000)⟩, ⟨56, true, (360191/1000000)⟩, ⟨378, true, (66263/500000)⟩, ⟨267, true, (3979/40000)⟩, ⟨167, true, (41063/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [68, 49, 16, 98, 37, 87, 33], ⟨478, true, (43021/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 86, 44, 94, 13, 87, 83], ⟨579, true, (129397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 86, 19, 95, 42, 41, 105], ⟨17, true, (3333/20000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [64, 84, 87, 2, 103, 16, 100], ⟨127, true, (6199/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 27, 28, 87, 46, 44, 111], ⟨37, true, (371281/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 28, 29, 88, 9, 8, 107], ⟨67, true, (38597/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 29, 30, 89, 35, 96, 95], ⟨367, true, (108219/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 88, 5, 31, 48, 116, 17], ⟨27, true, (89343/500000)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (89343/500000)⟩, ⟨367, true, (108219/1000000)⟩, ⟨67, true, (38597/250000)⟩, ⟨37, true, (371281/1000000)⟩, ⟨127, true, (6199/31250)⟩, ⟨17, true, (3333/20000)⟩, ⟨579, true, (129397/1000000)⟩, ⟨478, true, (43021/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨27, true, (89343/500000)⟩, ⟨367, true, (108219/1000000)⟩, ⟨67, true, (38597/250000)⟩, ⟨37, true, (371281/1000000)⟩, ⟨127, true, (6199/31250)⟩, ⟨17, true, (3333/20000)⟩, ⟨579, true, (129397/1000000)⟩, ⟨478, true, (43021/250000)⟩, ⟨678, true, (166529/1000000)⟩, ⟨468, true, (17601/100000)⟩, ⟨567, true, (25841/250000)⟩, ⟨16, true, (8319/50000)⟩, ⟨267, true, (3979/40000)⟩, ⟨167, true, (41063/250000)⟩, ⟨146, true, (400709/1000000)⟩, ⟨179, true, (49449/500000)⟩, ⟨128, true, (85087/200000)⟩, ⟨58, true, (458853/1000000)⟩, ⟨379, true, (140011/1000000)⟩, ⟨178, true, (146903/1000000)⟩, ⟨578, true, (75017/500000)⟩, ⟨357, true, (83149/500000)⟩, ⟨139, true, (37127/250000)⟩, ⟨59, true, (37079/250000)⟩, ⟨138, true, (222013/1000000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 21, 22, 25, 31, 32, 33, 34, 35, 36, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [25, 47, 6, 20, 57, 24, 22], ⟨137, true, (215173/1000000)⟩⟩, ⟨.polynomial 54, [2, 11], ⟨35, true, (718433/1000000)⟩⟩, ⟨.polynomial 55, [2, 72, 66], ⟨25, true, (182343/500000)⟩⟩, ⟨.polynomial 57, [77, 14, 59], ⟨13, true, (17619/50000)⟩⟩, ⟨.polynomial 58, [75, 9, 55], ⟨14, true, (7053/20000)⟩⟩, ⟨.polynomial 59, [72, 17, 6], ⟨237, true, (150347/500000)⟩⟩, ⟨.polynomial 60, [71, 68, 15], ⟨248, true, (36201/100000)⟩⟩, ⟨.polynomial 62, [19, 69, 15], ⟨278, true, (89751/250000)⟩⟩]
def state51 : List Endpoint := [⟨278, true, (89751/250000)⟩, ⟨248, true, (36201/100000)⟩, ⟨237, true, (150347/500000)⟩, ⟨14, true, (7053/20000)⟩, ⟨13, true, (17619/50000)⟩, ⟨25, true, (182343/500000)⟩, ⟨35, true, (718433/1000000)⟩, ⟨137, true, (215173/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [29, 26, 14], ⟨359, true, (217853/500000)⟩⟩, ⟨.polynomial 76, [60, 16, 28], ⟨148, true, (411987/1000000)⟩⟩, ⟨.polynomial 64, [17, 60, 57], ⟨489, true, (89521/250000)⟩⟩, ⟨.polynomial 65, [60, 21, 24], ⟨156, true, (45077/125000)⟩⟩, ⟨.polynomial 2, [10, 81, 8, 35, 52], ⟨15, true, (144723/1000000)⟩⟩, ⟨.polynomial 4, [11, 71, 86, 74, 57], ⟨358, true, (123223/1000000)⟩⟩, ⟨.polynomial 9, [12, 70, 88, 71, 56], ⟨356, true, (5557/31250)⟩⟩, ⟨.polynomial 67, [11, 1, 88, 72, 58], ⟨138, true, (11101/50000)⟩⟩]
def state52 : List Endpoint := [⟨138, true, (11101/50000)⟩, ⟨356, true, (5557/31250)⟩, ⟨358, true, (123223/1000000)⟩, ⟨15, true, (144723/1000000)⟩, ⟨156, true, (45077/125000)⟩, ⟨489, true, (89521/250000)⟩, ⟨148, true, (411987/1000000)⟩, ⟨359, true, (217853/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 10, [14, 64, 3, 7, 45], ⟨59, true, (29681/200000)⟩⟩, ⟨.polynomial 68, [13, 32, 86, 16, 54], ⟨139, true, (148561/1000000)⟩⟩, ⟨.polynomial 12, [21, 82, 88, 12, 64], ⟨357, true, (41583/250000)⟩⟩, ⟨.polynomial 69, [83, 66, 11, 25, 51], ⟨578, true, (37521/250000)⟩⟩, ⟨.polynomial 70, [24, 67, 12, 35, 52], ⟨178, true, (146951/1000000)⟩⟩, ⟨.polynomial 15, [87, 95, 35, 99, 86, 17, 65], ⟨126, true, (9089/62500)⟩⟩, ⟨.polynomial 78, [12, 25, 6, 93, 80, 27, 53], ⟨78, true, (107987/500000)⟩⟩, ⟨.polynomial 77, [89, 78, 13, 90, 16, 79, 56], ⟨346, true, (73809/500000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (73809/500000)⟩, ⟨78, true, (107987/500000)⟩, ⟨126, true, (9089/62500)⟩, ⟨178, true, (146951/1000000)⟩, ⟨578, true, (37521/250000)⟩, ⟨357, true, (41583/250000)⟩, ⟨139, true, (148561/1000000)⟩, ⟨59, true, (29681/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 27, [10, 35, 41, 80, 97, 12, 67], ⟨168, true, (187161/1000000)⟩⟩, ⟨.polynomial 29, [23, 40, 12, 43, 21, 31, 54], ⟨79, true, (3129/20000)⟩⟩, ⟨.polynomial 30, [24, 73, 12, 0, 99, 32, 64], ⟨379, true, (14003/100000)⟩⟩, ⟨.polynomial 31, [93, 74, 43, 77, 20, 42, 55], ⟨279, true, (33643/200000)⟩⟩, ⟨.polynomial 72, [71, 102, 13], ⟨56, false, (302143/500000)⟩⟩, ⟨.polynomial 79, [99, 6, 9], ⟨58, true, (229529/500000)⟩⟩, ⟨.polynomial 44, [8, 92, 5], ⟨128, true, (85117/200000)⟩⟩, ⟨.polynomial 46, [12, 4, 37], ⟨359, true, (435759/1000000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (435759/1000000)⟩, ⟨128, true, (85117/200000)⟩, ⟨58, true, (229529/500000)⟩, ⟨56, false, (302143/500000)⟩, ⟨279, true, (33643/200000)⟩, ⟨379, true, (14003/100000)⟩, ⟨79, true, (3129/20000)⟩, ⟨168, true, (187161/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [83, 39, 11], ⟨148, true, (82407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 14, 103, 36, 102, 15, 81], ⟨179, true, (12363/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [75, 89, 102, 108, 29, 94, 1], ⟨146, true, (200387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 90, 103, 109, 40, 34, 14], ⟨167, true, (82157/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [75, 87, 41, 107, 112, 101, 14], ⟨267, true, (49739/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 47, 39, 107, 110, 23, 92], ⟨378, true, (132537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 14, 103, 105, 35, 36, 110], ⟨56, true, (360371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [75, 15, 104, 106, 116, 35, 34], ⟨16, true, (83197/500000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (83197/500000)⟩, ⟨56, true, (360371/1000000)⟩, ⟨378, true, (132537/1000000)⟩, ⟨267, true, (49739/500000)⟩, ⟨167, true, (82157/500000)⟩, ⟨146, true, (200387/500000)⟩, ⟨179, true, (12363/125000)⟩, ⟨148, true, (82407/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨16, true, (83197/500000)⟩, ⟨56, true, (360371/1000000)⟩, ⟨378, true, (132537/1000000)⟩, ⟨267, true, (49739/500000)⟩, ⟨167, true, (82157/500000)⟩, ⟨146, true, (200387/500000)⟩, ⟨179, true, (12363/125000)⟩, ⟨148, true, (82407/200000)⟩, ⟨359, true, (435759/1000000)⟩, ⟨128, true, (85117/200000)⟩, ⟨58, true, (229529/500000)⟩, ⟨279, true, (33643/200000)⟩, ⟨379, true, (14003/100000)⟩, ⟨346, true, (73809/500000)⟩, ⟨126, true, (9089/62500)⟩, ⟨178, true, (146951/1000000)⟩, ⟨578, true, (37521/250000)⟩, ⟨357, true, (41583/250000)⟩, ⟨139, true, (148561/1000000)⟩, ⟨59, true, (29681/200000)⟩, ⟨138, true, (11101/50000)⟩, ⟨356, true, (5557/31250)⟩, ⟨489, true, (89521/250000)⟩, ⟨278, true, (89751/250000)⟩, ⟨248, true, (36201/100000)⟩, ⟨14, true, (7053/20000)⟩, ⟨13, true, (17619/50000)⟩, ⟨35, true, (718433/1000000)⟩, ⟨137, true, (215173/1000000)⟩, ⟨579, true, (129397/1000000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 29, 32, 33, 35, 36, 38, 39, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [41, 13, 68, 70, 67, 17, 58], ⟨567, true, (103369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [41, 61, 15, 71, 25, 63, 8], ⟨468, true, (44011/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [42, 62, 16, 72, 25, 4, 17], ⟨678, true, (83277/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [42, 32, 14, 70, 27, 60, 25], ⟨478, true, (4303/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 59, 32, 67, 12, 60, 56], ⟨579, true, (25881/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 59, 17, 68, 31, 30, 77], ⟨17, true, (166671/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [38, 57, 60, 2, 75, 15, 72], ⟨127, true, (49597/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 22, 23, 60, 34, 33, 82], ⟨37, true, (371323/1000000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (371323/1000000)⟩, ⟨127, true, (49597/250000)⟩, ⟨17, true, (166671/1000000)⟩, ⟨579, true, (25881/200000)⟩, ⟨478, true, (4303/25000)⟩, ⟨678, true, (83277/500000)⟩, ⟨468, true, (44011/250000)⟩, ⟨567, true, (103369/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 23, 24, 61, 9, 8, 79], ⟨67, true, (154443/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 24, 25, 62, 30, 69, 68], ⟨367, true, (1691/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [40, 61, 5, 26, 71, 30, 28], ⟨137, true, (53803/250000)⟩⟩, ⟨.polynomial 54, [1, 10], ⟨35, true, (718443/1000000)⟩⟩, ⟨.polynomial 57, [88, 12, 72], ⟨13, true, (176197/500000)⟩⟩, ⟨.polynomial 58, [87, 7, 68], ⟨14, true, (352671/1000000)⟩⟩, ⟨.polynomial 59, [84, 17, 4], ⟨237, true, (150351/500000)⟩⟩, ⟨.polynomial 60, [83, 80, 13], ⟨248, true, (90511/250000)⟩⟩]
def state57 : List Endpoint := [⟨248, true, (90511/250000)⟩, ⟨237, true, (150351/500000)⟩, ⟨14, true, (352671/1000000)⟩, ⟨13, true, (176197/500000)⟩, ⟨35, true, (718443/1000000)⟩, ⟨137, true, (53803/250000)⟩, ⟨367, true, (1691/15625)⟩, ⟨67, true, (154443/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 62, [19, 81, 13], ⟨278, true, (44879/125000)⟩⟩, ⟨.polynomial 75, [34, 29, 12], ⟨359, true, (435767/1000000)⟩⟩, ⟨.polynomial 76, [73, 14, 33], ⟨148, true, (412071/1000000)⟩⟩, ⟨.polynomial 64, [15, 73, 70], ⟨489, true, (8953/25000)⟩⟩, ⟨.polynomial 65, [73, 19, 24], ⟨156, true, (360683/1000000)⟩⟩, ⟨.polynomial 2, [9, 93, 8, 40, 66], ⟨15, true, (28953/200000)⟩⟩, ⟨.polynomial 4, [10, 84, 97, 86, 70], ⟨358, true, (4929/40000)⟩⟩, ⟨.polynomial 9, [11, 83, 99, 84, 69], ⟨356, true, (7113/40000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (7113/40000)⟩, ⟨358, true, (4929/40000)⟩, ⟨15, true, (28953/200000)⟩, ⟨156, true, (360683/1000000)⟩, ⟨489, true, (8953/25000)⟩, ⟨148, true, (412071/1000000)⟩, ⟨359, true, (435767/1000000)⟩, ⟨278, true, (44879/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [11, 1, 99, 85, 71], ⟨138, true, (222023/1000000)⟩⟩, ⟨.polynomial 10, [13, 77, 3, 7, 59], ⟨59, true, (148437/1000000)⟩⟩, ⟨.polynomial 68, [13, 32, 98, 15, 68], ⟨139, true, (7429/50000)⟩⟩, ⟨.polynomial 12, [19, 94, 100, 12, 77], ⟨357, true, (33269/200000)⟩⟩, ⟨.polynomial 69, [95, 79, 11, 23, 65], ⟨578, true, (150101/1000000)⟩⟩, ⟨.polynomial 70, [22, 80, 12, 35, 66], ⟨178, true, (14697/100000)⟩⟩, ⟨.polynomial 15, [99, 106, 35, 110, 98, 17, 78], ⟨126, true, (145433/1000000)⟩⟩, ⟨.polynomial 77, [100, 90, 12, 101, 15, 91, 69], ⟨346, true, (147631/1000000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (147631/1000000)⟩, ⟨126, true, (145433/1000000)⟩, ⟨178, true, (14697/100000)⟩, ⟨578, true, (150101/1000000)⟩, ⟨357, true, (33269/200000)⟩, ⟨139, true, (7429/50000)⟩, ⟨59, true, (148437/1000000)⟩, ⟨138, true, (222023/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨346, true, (147631/1000000)⟩, ⟨126, true, (145433/1000000)⟩, ⟨178, true, (14697/100000)⟩, ⟨578, true, (150101/1000000)⟩, ⟨357, true, (33269/200000)⟩, ⟨139, true, (7429/50000)⟩, ⟨59, true, (148437/1000000)⟩, ⟨138, true, (222023/1000000)⟩, ⟨356, true, (7113/40000)⟩, ⟨358, true, (4929/40000)⟩, ⟨15, true, (28953/200000)⟩, ⟨156, true, (360683/1000000)⟩, ⟨489, true, (8953/25000)⟩, ⟨278, true, (44879/125000)⟩, ⟨248, true, (90511/250000)⟩, ⟨14, true, (352671/1000000)⟩, ⟨13, true, (176197/500000)⟩, ⟨35, true, (718443/1000000)⟩, ⟨137, true, (53803/250000)⟩, ⟨67, true, (154443/1000000)⟩, ⟨37, true, (371323/1000000)⟩, ⟨17, true, (166671/1000000)⟩, ⟨579, true, (25881/200000)⟩, ⟨478, true, (4303/25000)⟩, ⟨567, true, (103369/1000000)⟩, ⟨16, true, (83197/500000)⟩, ⟨179, true, (12363/125000)⟩, ⟨128, true, (85117/200000)⟩, ⟨58, true, (229529/500000)⟩, ⟨379, true, (14003/100000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨259, false, (150307/200000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨35, false, (87511/100000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 31, 32, 38, 41, 42, 44, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [9, 25, 28, 56, 70, 11, 44], ⟨168, true, (187207/1000000)⟩⟩, ⟨.polynomial 29, [18, 27, 11, 30, 17, 23, 35], ⟨79, true, (156471/1000000)⟩⟩, ⟨.polynomial 30, [19, 49, 11, 0, 72, 24, 43], ⟨379, true, (140037/1000000)⟩⟩, ⟨.polynomial 31, [67, 50, 30, 53, 17, 29, 36], ⟨279, true, (168241/1000000)⟩⟩, ⟨.polynomial 72, [48, 75, 12], ⟨56, false, (120857/200000)⟩⟩, ⟨.polynomial 44, [6, 65, 4], ⟨128, true, (10641/25000)⟩⟩, ⟨.polynomial 46, [10, 3, 28], ⟨359, true, (435787/1000000)⟩⟩, ⟨.polynomial 48, [58, 30, 9], ⟨148, true, (41209/100000)⟩⟩]
def state60 : List Endpoint := [⟨148, true, (41209/100000)⟩, ⟨359, true, (435787/1000000)⟩, ⟨128, true, (10641/25000)⟩, ⟨56, false, (120857/200000)⟩, ⟨279, true, (168241/1000000)⟩, ⟨379, true, (140037/1000000)⟩, ⟨79, true, (156471/1000000)⟩, ⟨168, true, (187207/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 12, 76, 28, 75, 13, 56], ⟨179, true, (49453/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [51, 60, 30, 78, 82, 72, 10], ⟨267, true, (99479/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [5, 34, 29, 78, 80, 19, 65], ⟨378, true, (66271/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 11, 74, 76, 85, 27, 26], ⟨16, true, (166399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 12, 75, 77, 74, 16, 66], ⟨567, true, (103371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 69, 14, 78, 27, 71, 5], ⟨468, true, (22007/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 70, 15, 79, 27, 3, 16], ⟨678, true, (41641/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [52, 37, 11, 77, 29, 68, 27], ⟨478, true, (172133/1000000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (172133/1000000)⟩, ⟨678, true, (41641/250000)⟩, ⟨468, true, (22007/125000)⟩, ⟨567, true, (103371/1000000)⟩, ⟨16, true, (166399/1000000)⟩, ⟨378, true, (66271/500000)⟩, ⟨267, true, (99479/1000000)⟩, ⟨179, true, (49453/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨478, true, (172133/1000000)⟩, ⟨678, true, (41641/250000)⟩, ⟨468, true, (22007/125000)⟩, ⟨567, true, (103371/1000000)⟩, ⟨16, true, (166399/1000000)⟩, ⟨267, true, (99479/1000000)⟩, ⟨179, true, (49453/500000)⟩, ⟨359, true, (435787/1000000)⟩, ⟨128, true, (10641/25000)⟩, ⟨379, true, (140037/1000000)⟩, ⟨178, true, (14697/100000)⟩, ⟨578, true, (150101/1000000)⟩, ⟨139, true, (7429/50000)⟩, ⟨59, true, (148437/1000000)⟩, ⟨138, true, (222023/1000000)⟩, ⟨356, true, (7113/40000)⟩, ⟨358, true, (4929/40000)⟩, ⟨13, true, (176197/500000)⟩, ⟨35, true, (718443/1000000)⟩, ⟨137, true, (53803/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨279, false, (91787/250000)⟩, ⟨17, false, (92320208713/250000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨35, false, (87511/100000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨27, false, (75143010243/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (225924648383/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 18, 19, 21, 22, 23, 24, 25, 32, 33, 34, 46, 47, 48, 49, 50, 51, 52, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [25, 37, 19, 43, 7, 38, 34], ⟨579, true, (2022/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [23, 34, 37, 1, 49, 9, 46], ⟨127, true, (49599/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [23, 12, 13, 37, 20, 19, 55], ⟨37, true, (371339/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [24, 13, 14, 38, 18, 43, 42], ⟨367, true, (54113/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [24, 37, 3, 15, 45, 18, 16], ⟨137, true, (8609/40000)⟩⟩, ⟨.polynomial 54, [1, 8], ⟨35, true, (718447/1000000)⟩⟩, ⟨.polynomial 57, [60, 10, 46], ⟨13, true, (352399/1000000)⟩⟩, ⟨.polynomial 59, [56, 12, 3], ⟨237, true, (60141/200000)⟩⟩]
def state62 : List Endpoint := [⟨237, true, (60141/200000)⟩, ⟨13, true, (352399/1000000)⟩, ⟨35, true, (718447/1000000)⟩, ⟨137, true, (8609/40000)⟩, ⟨367, true, (54113/500000)⟩, ⟨37, true, (371339/1000000)⟩, ⟨127, true, (49599/250000)⟩, ⟨579, true, (2022/15625)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 60, [55, 52, 10], ⟨248, true, (45257/125000)⟩⟩, ⟨.polynomial 62, [14, 53, 10], ⟨278, true, (359043/1000000)⟩⟩, ⟨.polynomial 2, [4, 61, 3, 23, 39], ⟨15, true, (7239/50000)⟩⟩, ⟨.polynomial 67, [4, 27, 64, 52, 41], ⟨138, true, (27753/125000)⟩⟩, ⟨.polynomial 68, [5, 18, 63, 7, 39], ⟨139, true, (74293/500000)⟩⟩, ⟨.polynomial 12, [10, 59, 65, 5, 45], ⟨357, true, (166349/1000000)⟩⟩, ⟨.polynomial 69, [60, 47, 4, 13, 40], ⟨578, true, (37527/250000)⟩⟩, ⟨.polynomial 70, [13, 48, 5, 21, 41], ⟨178, true, (146977/1000000)⟩⟩]
def state63 : List Endpoint := [⟨178, true, (146977/1000000)⟩, ⟨578, true, (37527/250000)⟩, ⟨357, true, (166349/1000000)⟩, ⟨139, true, (74293/500000)⟩, ⟨138, true, (27753/125000)⟩, ⟨15, true, (7239/50000)⟩, ⟨278, true, (359043/1000000)⟩, ⟨248, true, (45257/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 29, [10, 22, 5, 25, 9, 15, 40], ⟨79, true, (156479/1000000)⟩⟩, ⟨.polynomial 30, [11, 50, 33, 0, 70, 16, 45], ⟨379, true, (3501/25000)⟩⟩, ⟨.polynomial 31, [66, 51, 26, 54, 9, 24, 41], ⟨279, true, (673/4000)⟩⟩, ⟨.polynomial 46, [5, 1, 18], ⟨359, true, (435797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [51, 64, 70, 76, 3, 1, 53], ⟨679, true, (60133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 7, 73, 18, 72, 8, 55], ⟨179, true, (98907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 59, 17, 65, 2, 60, 56], ⟨579, true, (129409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 56, 0, 8, 64, 11, 10], ⟨137, true, (21523/100000)⟩⟩]
def state64 : List Endpoint := [⟨137, true, (21523/100000)⟩, ⟨579, true, (129409/1000000)⟩, ⟨179, true, (98907/1000000)⟩, ⟨679, true, (60133/500000)⟩, ⟨359, true, (435797/1000000)⟩, ⟨279, true, (673/4000)⟩, ⟨379, true, (3501/25000)⟩, ⟨79, true, (156479/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-718447/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-352399/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-45257/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-435797/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-21523/100000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-673/4000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-60133/500000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-3501/25000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-146977/1000000),[])]
def factor18 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [((168708773161/219065500000),[]), (-1,[6]), (-1,[7])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-98907/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (718447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((718447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (352399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((352399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (45257/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((45257/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (435797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((435797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (21523/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((21523/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (673/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((673/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (60133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((60133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨379, true, (3501/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((3501/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (146977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((146977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hh : h ≤ ((438131/500000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,splitBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((438131/500000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,splitBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (98907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((98907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32331/250000),(470427/1000000)), ((3897/31250),(21519/50000)), ((619371/1000000),(434581/500000)), ((71617/125000),(434581/500000)), ((71617/125000),(434581/500000)), ((623593/1000000),(875087/1000000)), ((374237/1000000),(314137/500000)), ((4433/31250),(186183/500000)), ((160879/500000),(490723/1000000)), ((73429/125000),(381051/500000)), ((99469/125000),1), ((6373/40000),(456513/1000000)), ((3897/31250),(150601/500000)), ((796329/1000000),1)]

def box0 : Box := [((61869/500000),(473571/1000000)), ((4943/40000),(463247/1000000)), ((72173/125000),(437537/500000)), ((543779/1000000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(438131/500000)), ((353757/1000000),(645403/1000000)), ((61869/500000),(75801/200000)), ((288691/1000000),(490723/1000000)), ((213497/500000),(156589/200000)), ((373381/500000),1), ((65337/500000),(92401/200000)), ((4943/40000),(439313/1000000)), ((141689/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(65337/500000)⟩, ⟨1,2,true,(72173/125000)⟩, ⟨2,0,false,(473571/1000000)⟩, ⟨3,3,true,(543779/1000000)⟩, ⟨3,11,false,(92401/200000)⟩, ⟨4,2,false,(437537/500000)⟩, ⟨4,10,true,(373381/500000)⟩, ⟨5,12,false,(439313/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61869/500000),(473571/1000000)), ((4943/40000),(463247/1000000)), ((72173/125000),(437537/500000)), ((543779/1000000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(438131/500000)), ((353757/1000000),(322679/500000)), ((15469/125000),(75801/200000)), ((11673/40000),(490723/1000000)), ((453359/1000000),(781479/1000000)), ((373381/500000),1), ((65337/500000),(92401/200000)), ((4943/40000),(353379/1000000)), ((708609/1000000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(708609/1000000)⟩, ⟨7,7,true,(15469/125000)⟩, ⟨8,6,false,(322679/500000)⟩, ⟨9,9,true,(453359/1000000)⟩, ⟨10,8,true,(11673/40000)⟩, ⟨11,12,false,(353379/1000000)⟩, ⟨12,9,false,(391463/500000)⟩, ⟨13,9,false,(781479/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61869/500000),(473571/1000000)), ((4943/40000),(115793/250000)), ((72173/125000),(437537/500000)), ((543779/1000000),(87511/100000)), ((536949/1000000),(437537/500000)), ((543779/1000000),(438131/500000)), ((70757/200000),(322679/500000)), ((15469/125000),(2353/6250)), ((11673/40000),(490723/1000000)), ((517353/1000000),(781479/1000000)), ((373381/500000),1), ((65337/500000),(92401/200000)), ((4943/40000),(86841/250000)), ((708609/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(2353/6250)⟩, ⟨15,1,false,(115793/250000)⟩, ⟨15,6,true,(70757/200000)⟩, ⟨16,12,false,(86841/250000)⟩, ⟨17,9,true,(46679/100000)⟩, ⟨18,9,true,(517353/1000000)⟩, ⟨19,5,true,(543779/1000000)⟩, ⟨20,4,false,(437537/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15469/125000),(473571/1000000)), ((30897/250000),(115793/250000)), ((12371/20000),(437537/500000)), ((543779/1000000),(437537/500000)), ((543779/1000000),(437537/500000)), ((30969/50000),(109531/125000)), ((70757/200000),(322679/500000)), ((15469/125000),(2353/6250)), ((11673/40000),(490723/1000000)), ((517353/1000000),(781479/1000000)), ((373381/500000),1), ((65337/500000),(92401/200000)), ((30897/250000),(86841/250000)), ((708609/1000000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(15469/125000)⟩, ⟨22,5,false,(109531/125000)⟩, ⟨23,12,true,(30897/250000)⟩, ⟨24,1,true,(30897/250000)⟩, ⟨25,2,true,(12371/20000)⟩, ⟨25,5,true,(30969/50000)⟩, ⟨26,3,false,(437537/500000)⟩, ⟨26,4,true,(543779/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15469/125000),(473541/1000000)), ((30897/250000),(115793/250000)), ((12371/20000),(217531/250000)), ((286061/500000),(437537/500000)), ((543779/1000000),(437537/500000)), ((30969/50000),(109531/125000)), ((70757/200000),(322679/500000)), ((4983/40000),(2353/6250)), ((11673/40000),(490723/1000000)), ((517353/1000000),(781479/1000000)), ((39707/50000),1), ((159011/1000000),(461963/1000000)), ((30897/250000),(86841/250000)), ((194853/250000),1)]
def cutGroup4 : List Cut := [⟨0,11,true,(159011/1000000)⟩, ⟨2,0,false,(473541/1000000)⟩, ⟨3,3,true,(286061/500000)⟩, ⟨3,11,false,(461963/1000000)⟩, ⟨4,2,false,(217531/250000)⟩, ⟨4,10,true,(39707/50000)⟩, ⟨6,13,true,(194853/250000)⟩, ⟨7,7,true,(4983/40000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15469/125000),(473541/1000000)), ((30897/250000),(112491/250000)), ((12371/20000),(217531/250000)), ((286061/500000),(437537/500000)), ((543779/1000000),(437537/500000)), ((30969/50000),(109531/125000)), ((18189/50000),(320143/500000)), ((133711/1000000),(75289/200000)), ((152807/500000),(490723/1000000)), ((517353/1000000),(777609/1000000)), ((39707/50000),1), ((159011/1000000),(461963/1000000)), ((30897/250000),(86841/250000)), ((194853/250000),1)]
def cutGroup5 : List Cut := [⟨8,6,false,(320143/500000)⟩, ⟨10,8,true,(145919/500000)⟩, ⟨11,8,true,(152807/500000)⟩, ⟨13,9,false,(777609/1000000)⟩, ⟨27,7,true,(133711/1000000)⟩, ⟨14,7,false,(75289/200000)⟩, ⟨15,1,false,(112491/250000)⟩, ⟨15,6,true,(18189/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4983/40000),(473541/1000000)), ((123859/1000000),(112491/250000)), ((12371/20000),(217531/250000)), ((286061/500000),(437537/500000)), ((543779/1000000),(217531/250000)), ((30969/50000),(35017/40000)), ((18189/50000),(320143/500000)), ((133711/1000000),(75289/200000)), ((152807/500000),(490723/1000000)), ((289213/500000),(777609/1000000)), ((39707/50000),1), ((159011/1000000),(461963/1000000)), ((123859/1000000),(310337/1000000)), ((194853/250000),1)]
def cutGroup6 : List Cut := [⟨16,12,false,(310337/1000000)⟩, ⟨17,9,true,(519981/1000000)⟩, ⟨18,9,true,(289213/500000)⟩, ⟨20,4,false,(217531/250000)⟩, ⟨21,0,true,(4983/40000)⟩, ⟨22,5,false,(35017/40000)⟩, ⟨23,12,true,(123859/1000000)⟩, ⟨24,1,true,(123859/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32331/250000),(473541/1000000)), ((15581/125000),(112491/250000)), ((154783/250000),(217531/250000)), ((286061/500000),(217531/250000)), ((286061/500000),(217531/250000)), ((77863/125000),(35017/40000)), ((18189/50000),(636419/1000000)), ((133711/1000000),(75289/200000)), ((152807/500000),(490723/1000000)), ((289213/500000),(777609/1000000)), ((39707/50000),1), ((159011/1000000),(461963/1000000)), ((123859/1000000),(310337/1000000)), ((194853/250000),1)]
def cutGroup7 : List Cut := [⟨25,2,true,(154783/250000)⟩, ⟨25,5,true,(77863/125000)⟩, ⟨28,6,false,(636419/1000000)⟩, ⟨26,3,false,(217531/250000)⟩, ⟨26,4,true,(286061/500000)⟩, ⟨29,0,true,(6231/50000)⟩, ⟨30,0,true,(32331/250000)⟩, ⟨31,1,true,(15581/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32331/250000),(470427/1000000)), ((15581/125000),(112491/250000)), ((154783/250000),(434581/500000)), ((71617/125000),(217531/250000)), ((286061/500000),(217531/250000)), ((77863/125000),(54703/62500)), ((18189/50000),(636419/1000000)), ((133711/1000000),(75289/200000)), ((152807/500000),(490723/1000000)), ((289213/500000),(777609/1000000)), ((99469/125000),1), ((6373/40000),(456513/1000000)), ((15581/125000),(310337/1000000)), ((194853/250000),1)]
def cutGroup8 : List Cut := [⟨0,11,true,(6373/40000)⟩, ⟨2,0,false,(470427/1000000)⟩, ⟨32,12,true,(15581/125000)⟩, ⟨3,3,true,(71617/125000)⟩, ⟨3,11,false,(456513/1000000)⟩, ⟨4,2,false,(434581/500000)⟩, ⟨4,10,true,(99469/125000)⟩, ⟨6,5,false,(54703/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32331/250000),(470427/1000000)), ((15581/125000),(21519/50000)), ((154783/250000),(434581/500000)), ((71617/125000),(217531/250000)), ((286061/500000),(217531/250000)), ((77863/125000),(54703/62500)), ((18189/50000),(315063/500000)), ((4433/31250),(186183/500000)), ((62581/200000),(490723/1000000)), ((289213/500000),(381051/500000)), ((99469/125000),1), ((6373/40000),(456513/1000000)), ((15581/125000),(310337/1000000)), ((796329/1000000),1)]
def cutGroup9 : List Cut := [⟨6,13,true,(156761/200000)⟩, ⟨8,6,false,(315063/500000)⟩, ⟨33,13,true,(796329/1000000)⟩, ⟨11,8,true,(62581/200000)⟩, ⟨13,9,false,(381051/500000)⟩, ⟨27,7,true,(4433/31250)⟩, ⟨14,7,false,(186183/500000)⟩, ⟨15,1,false,(21519/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32331/250000),(470427/1000000)), ((3897/31250),(21519/50000)), ((154783/250000),(434581/500000)), ((71617/125000),(217531/250000)), ((286061/500000),(434581/500000)), ((77863/125000),(875087/1000000)), ((374237/1000000),(315063/500000)), ((4433/31250),(186183/500000)), ((160879/500000),(490723/1000000)), ((73429/125000),(381051/500000)), ((99469/125000),1), ((6373/40000),(456513/1000000)), ((3897/31250),(150601/500000)), ((796329/1000000),1)]
def cutGroup10 : List Cut := [⟨15,6,true,(374237/1000000)⟩, ⟨16,8,true,(160879/500000)⟩, ⟨16,12,false,(150601/500000)⟩, ⟨18,9,true,(73429/125000)⟩, ⟨20,4,false,(434581/500000)⟩, ⟨22,5,false,(875087/1000000)⟩, ⟨23,12,true,(3897/31250)⟩, ⟨24,1,true,(3897/31250)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,2,true,(619371/1000000)⟩, ⟨25,5,true,(623593/1000000)⟩, ⟨28,6,false,(314137/500000)⟩, ⟨26,3,false,(434581/500000)⟩, ⟨26,4,true,(71617/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-223833154521/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-67096592859/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-24395975893/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8504241183/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-98023536897/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-78882642023/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-37416768149/200000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-109700261991/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-111599450589/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2072293051/40000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8490393177/125000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-97689177499/1000000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((2867910179/31250000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((566821579/15625000000))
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

def seeds : List Endpoint := [⟨179, false, (195603337783/1000000000000)⟩, ⟨589, false, (81561891931/125000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨157, false, (311316477209/1000000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨139, false, (12874652993/25000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨258, false, (4019407183/5000000000)⟩, ⟨249, false, (27353/31250)⟩, ⟨248, false, (19416171461/31250000000)⟩, ⟨124, false, (1092935161/1250000000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨15, false, (324094430303/500000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨45, false, (19266084849/31250000000)⟩, ⟨39, false, (4973194631/6250000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨37, false, (76681106661/125000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨25, false, (318397449957/500000000000)⟩, ⟨24, false, (6420345693/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (9325979363/100000000000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨134, true, (289781930283/500000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (131903912897/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (98023536897/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨245, true, (47061839829/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (3263403747/12500000000)⟩, ⟨69, true, (67096592859/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (204230961367/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (101021102013/250000000000)⟩, ⟨29, true, (3103294113/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (12342366453/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (195603337783/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((195603337783/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (81561891931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((81561891931/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (97491387927/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((97491387927/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,7) true (311316477209/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((311316477209/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (40502555411/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((40502555411/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (3555235847/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((3555235847/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (137270288421/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((137270288421/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (12874652993/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((12874652993/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (426398187197/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((426398187197/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (434581/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((434581/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (405287379527/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((405287379527/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (34856689073/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((34856689073/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (366019/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((366019/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1607205367/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1607205367/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (372229/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((372229/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (4019407183/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((4019407183/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (27353/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((27353/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (19416171461/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((19416171461/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (1092935161/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((1092935161/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (325732758923/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((325732758923/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (161763651049/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((161763651049/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (365963056649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((365963056649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (106685918383/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((106685918383/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (324094430303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((324094430303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (745763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((745763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (19266084849/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((19266084849/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (4973194631/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4973194631/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (230904535953/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((230904535953/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (76681106661/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((76681106661/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (324094430303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((324094430303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (434581/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((434581/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (81699231007/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((81699231007/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (3661655223/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((3661655223/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (356380435221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((356380435221/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (318397449957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((318397449957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (6420345693/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((6420345693/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (9325979363/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-9325979363/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (115747267031/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-115747267031/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (7341993873/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-7341993873/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (289781930283/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-289781930283/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (65419/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-65419/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (131903912897/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-131903912897/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (98023536897/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-98023536897/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (30089562017/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-30089562017/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (47061839829/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-47061839829/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (3263403747/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-3263403747/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (67096592859/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-67096592859/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (204230961367/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-204230961367/500000000000))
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
    floor_seed hs (0,3,4) true (101021102013/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-101021102013/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (3103294113/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-3103294113/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (12342366453/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-12342366453/125000000000))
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
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 79, 63], ⟨25, true, (142369/500000)⟩⟩, ⟨.polynomial 1, [86, 75, 52], ⟨39, true, (320193/1000000)⟩⟩, ⟨.polynomial 2, [60, 52, 45], ⟨349, true, (479679/1000000)⟩⟩, ⟨.polynomial 3, [58, 53, 41], ⟨359, true, (279259/1000000)⟩⟩, ⟨.polynomial 4, [91, 80, 90, 81, 30], ⟨15, true, (2843/25000)⟩⟩, ⟨.polynomial 5, [98, 70, 95, 73, 18], ⟨24, true, (14723/62500)⟩⟩, ⟨.polynomial 5, [99, 71, 96, 74, 41], ⟨128, true, (12077/40000)⟩⟩, ⟨.polynomial 6, [75, 68, 74, 0, 24], ⟨126, true, (135269/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (135269/1000000)⟩, ⟨128, true, (12077/40000)⟩, ⟨24, true, (14723/62500)⟩, ⟨15, true, (2843/25000)⟩, ⟨359, true, (279259/1000000)⟩, ⟨349, true, (479679/1000000)⟩, ⟨39, true, (320193/1000000)⟩, ⟨25, true, (142369/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [95, 65, 91, 68, 39], ⟨358, true, (773/6250)⟩⟩, ⟨.polynomial 8, [97, 63, 94, 68, 38], ⟨346, true, (14113/100000)⟩⟩, ⟨.polynomial 9, [96, 67, 93, 69, 41], ⟨138, true, (114839/500000)⟩⟩, ⟨.polynomial 10, [95, 68, 94, 69, 42], ⟨378, true, (132049/1000000)⟩⟩, ⟨.polynomial 11, [95, 9, 10, 69, 43], ⟨389, true, (3129/15625)⟩⟩, ⟨.polynomial 12, [100, 67, 98, 69, 42], ⟨356, true, (11413/62500)⟩⟩, ⟨.polynomial 13, [101, 54, 9, 10, 23], ⟨59, true, (22159/200000)⟩⟩, ⟨.polynomial 14, [101, 55, 91, 71, 22], ⟨15, true, (9681/62500)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (9681/62500)⟩, ⟨59, true, (22159/200000)⟩, ⟨356, true, (11413/62500)⟩, ⟨389, true, (3129/15625)⟩, ⟨378, true, (132049/1000000)⟩, ⟨138, true, (114839/500000)⟩, ⟨346, true, (14113/100000)⟩, ⟨358, true, (773/6250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [102, 56, 92, 72, 39], ⟨139, true, (24613/200000)⟩⟩, ⟨.polynomial 15, [101, 80, 96, 88, 50], ⟨357, true, (72807/500000)⟩⟩, ⟨.polynomial 16, [76, 54, 6, 61, 24], ⟨478, true, (72107/500000)⟩⟩, ⟨.polynomial 17, [2, 55, 6, 56, 25], ⟨189, true, (27381/250000)⟩⟩, ⟨.polynomial 18, [88, 103, 65, 114, 85, 106, 51], ⟨128, true, (166273/500000)⟩⟩, ⟨.polynomial 19, [86, 19, 63, 115, 85, 104, 52], ⟨289, true, (160641/500000)⟩⟩, ⟨.polynomial 20, [10, 7, 58, 109, 9, 101, 44], ⟨379, true, (14323/125000)⟩⟩, ⟨.polynomial 21, [81, 99, 66, 109, 0, 104, 33], ⟨17, true, (21029/200000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (21029/200000)⟩, ⟨379, true, (14323/125000)⟩, ⟨289, true, (160641/500000)⟩, ⟨128, true, (166273/500000)⟩, ⟨189, true, (27381/250000)⟩, ⟨478, true, (72107/500000)⟩, ⟨357, true, (72807/500000)⟩, ⟨139, true, (24613/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [110, 91, 78, 18, 109, 92, 44], ⟨16, true, (40113/250000)⟩⟩, ⟨.polynomial 23, [110, 91, 78, 19, 109, 92, 45], ⟨67, true, (20427/200000)⟩⟩, ⟨.polynomial 24, [111, 90, 77, 20, 24, 93, 46], ⟨69, true, (155711/1000000)⟩⟩, ⟨.polynomial 25, [81, 92, 79, 95, 16, 94, 47], ⟨168, true, (31921/200000)⟩⟩, ⟨.polynomial 26, [64, 96, 8, 94, 65, 93, 44], ⟨178, true, (59057/500000)⟩⟩, ⟨.polynomial 27, [89, 121, 111, 101, 116, 96, 60], ⟨256, true, (31413/250000)⟩⟩, ⟨.polynomial 28, [97, 19, 91, 89, 95, 84, 49], ⟨468, true, (19419/125000)⟩⟩, ⟨.polynomial 29, [19, 75, 67, 90, 18, 77, 36], ⟨379, true, (59633/500000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (59633/500000)⟩, ⟨468, true, (19419/125000)⟩, ⟨256, true, (31413/250000)⟩, ⟨178, true, (59057/500000)⟩, ⟨168, true, (31921/200000)⟩, ⟨69, true, (155711/1000000)⟩, ⟨67, true, (20427/200000)⟩, ⟨16, true, (40113/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [92, 107, 114, 84, 119, 1, 63], ⟨568, true, (178617/1000000)⟩⟩, ⟨.polynomial 31, [121, 70, 114, 1, 119, 76, 44], ⟨79, true, (22217/200000)⟩⟩, ⟨.polynomial 32, [122, 70, 91, 0, 117, 77, 40], ⟨48, true, (269023/1000000)⟩⟩, ⟨.polynomial 33, [122, 72, 19, 3, 121, 73, 44], ⟨79, true, (25073/200000)⟩⟩, ⟨.polynomial 34, [123, 72, 27, 0, 119, 74, 58], ⟨379, true, (124189/1000000)⟩⟩, ⟨.polynomial 35, [105, 73, 16, 80, 102, 74, 42], ⟨279, true, (19837/125000)⟩⟩, ⟨.polynomial 36, [37, 74, 101, 111, 117, 16, 39], ⟨27, true, (61793/500000)⟩⟩, ⟨.polynomial 37, [107, 75, 85, 17, 105, 19, 43], ⟨127, true, (165603/1000000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (165603/1000000)⟩, ⟨27, true, (61793/500000)⟩, ⟨279, true, (19837/125000)⟩, ⟨379, true, (124189/1000000)⟩, ⟨79, true, (25073/200000)⟩, ⟨48, true, (269023/1000000)⟩, ⟨79, true, (22217/200000)⟩, ⟨568, true, (178617/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨127, true, (165603/1000000)⟩, ⟨27, true, (61793/500000)⟩, ⟨279, true, (19837/125000)⟩, ⟨379, true, (124189/1000000)⟩, ⟨79, true, (25073/200000)⟩, ⟨48, true, (269023/1000000)⟩, ⟨568, true, (178617/1000000)⟩, ⟨468, true, (19419/125000)⟩, ⟨256, true, (31413/250000)⟩, ⟨178, true, (59057/500000)⟩, ⟨168, true, (31921/200000)⟩, ⟨69, true, (155711/1000000)⟩, ⟨67, true, (20427/200000)⟩, ⟨16, true, (40113/250000)⟩, ⟨17, true, (21029/200000)⟩, ⟨189, true, (27381/250000)⟩, ⟨478, true, (72107/500000)⟩, ⟨357, true, (72807/500000)⟩, ⟨139, true, (24613/200000)⟩, ⟨15, true, (9681/62500)⟩, ⟨356, true, (11413/62500)⟩, ⟨389, true, (3129/15625)⟩, ⟨138, true, (114839/500000)⟩, ⟨346, true, (14113/100000)⟩, ⟨126, true, (135269/1000000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨589, false, (81561891931/125000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨157, false, (311316477209/1000000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨258, false, (4019407183/5000000000)⟩, ⟨248, false, (19416171461/31250000000)⟩, ⟨124, false, (1092935161/1250000000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨45, false, (19266084849/31250000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨37, false, (76681106661/125000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨25, false, (318397449957/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨134, true, (289781930283/500000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (98023536897/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨245, true, (47061839829/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (204230961367/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (3103294113/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 112, 115, 116, 118, 119, 120, 122, 123, 125, 127, 129, 130, 132, 133, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [73, 56, 62, 21, 72, 15, 29], ⟨137, true, (32309/200000)⟩⟩, ⟨.polynomial 39, [2, 88, 78], ⟨25, true, (154793/500000)⟩⟩, ⟨.polynomial 40, [93, 15, 71], ⟨13, true, (86613/250000)⟩⟩, ⟨.polynomial 41, [94, 15, 71], ⟨37, true, (57627/200000)⟩⟩, ⟨.polynomial 42, [95, 15, 70], ⟨39, true, (341711/1000000)⟩⟩, ⟨.polynomial 43, [93, 19, 67], ⟨14, true, (58229/200000)⟩⟩, ⟨.polynomial 44, [94, 10, 67], ⟨49, true, (62273/200000)⟩⟩, ⟨.polynomial 45, [94, 51, 35], ⟨15, false, (14607/25000)⟩⟩]
def state5 : List Endpoint := [⟨15, false, (14607/25000)⟩, ⟨49, true, (62273/200000)⟩, ⟨14, true, (58229/200000)⟩, ⟨39, true, (341711/1000000)⟩, ⟨37, true, (57627/200000)⟩, ⟨13, true, (86613/250000)⟩, ⟨25, true, (154793/500000)⟩, ⟨137, true, (32309/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [95, 20, 66], ⟨56, true, (57627/200000)⟩⟩, ⟨.polynomial 47, [92, 17, 29], ⟨235, true, (20063/50000)⟩⟩, ⟨.polynomial 48, [89, 85, 17], ⟨248, true, (42669/125000)⟩⟩, ⟨.polynomial 49, [19, 86, 17], ⟨258, true, (397269/1000000)⟩⟩, ⟨.polynomial 50, [89, 14, 69], ⟨259, true, (43087/125000)⟩⟩, ⟨.polynomial 51, [37, 88, 23], ⟨128, true, (193937/500000)⟩⟩, ⟨.polynomial 52, [86, 17, 75], ⟨349, true, (127717/250000)⟩⟩, ⟨.polynomial 53, [32, 18, 72], ⟨359, true, (362803/1000000)⟩⟩]
def state6 : List Endpoint := [⟨359, true, (362803/1000000)⟩, ⟨349, true, (127717/250000)⟩, ⟨128, true, (193937/500000)⟩, ⟨259, true, (43087/125000)⟩, ⟨258, true, (397269/1000000)⟩, ⟨248, true, (42669/125000)⟩, ⟨235, true, (20063/50000)⟩, ⟨56, true, (57627/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [48, 19, 41], ⟨139, false, (497813/1000000)⟩⟩, ⟨.polynomial 55, [79, 33, 26], ⟨148, true, (5552/15625)⟩⟩, ⟨.polynomial 56, [34, 79, 74], ⟨489, true, (165107/500000)⟩⟩, ⟨.polynomial 57, [16, 68], ⟨17, true, (138699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 97, 107, 21, 112, 10], ⟨357, true, (39989/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 98, 108, 22, 26, 10, 85], ⟨478, true, (154977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [77, 99, 109, 23, 108, 10], ⟨578, true, (14709/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 98, 107, 118, 17, 103, 5], ⟨146, true, (4569/12500)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (4569/12500)⟩, ⟨578, true, (14709/125000)⟩, ⟨478, true, (154977/1000000)⟩, ⟨357, true, (39989/250000)⟩, ⟨17, true, (138699/1000000)⟩, ⟨489, true, (165107/500000)⟩, ⟨148, true, (5552/15625)⟩, ⟨139, false, (497813/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 44, 15, 115, 109, 42, 83], ⟨169, true, (51483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 4, 112, 21, 110, 43, 84], ⟨179, true, (12027/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 93, 110, 117, 114, 98, 4], ⟨467, true, (72947/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [74, 92, 114, 115, 121, 16, 15], ⟨278, true, (153123/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [74, 90, 8, 116, 123, 107, 52], ⟨267, true, (98271/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [75, 91, 9, 117, 119, 100, 51], ⟨378, true, (133239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 53, 109, 113, 28, 122, 119], ⟨56, true, (172659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [74, 54, 110, 114, 124, 26, 24], ⟨69, true, (10289/62500)⟩⟩]
def state8 : List Endpoint := [⟨69, true, (10289/62500)⟩, ⟨56, true, (172659/500000)⟩, ⟨378, true, (133239/1000000)⟩, ⟨267, true, (98271/1000000)⟩, ⟨278, true, (153123/500000)⟩, ⟨467, true, (72947/500000)⟩, ⟨179, true, (12027/125000)⟩, ⟨169, true, (51483/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 55, 111, 115, 109, 11, 97], ⟨567, true, (102623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [75, 102, 57, 116, 22, 104, 15], ⟨468, true, (82951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 103, 58, 117, 6, 4, 43], ⟨678, true, (148111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 97, 35, 113, 22, 98, 94], ⟨579, true, (119771/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [76, 2, 111, 115, 116, 22], ⟨126, true, (29627/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [75, 1, 39, 114, 26, 101, 18], ⟨478, true, (162589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [73, 100, 37, 110, 22, 101, 97], ⟨579, true, (60897/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [73, 100, 42, 111, 36, 33, 124], ⟨17, true, (152437/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (152437/1000000)⟩, ⟨579, true, (60897/500000)⟩, ⟨478, true, (162589/1000000)⟩, ⟨126, true, (29627/200000)⟩, ⟨579, true, (119771/1000000)⟩, ⟨678, true, (148111/1000000)⟩, ⟨468, true, (82951/500000)⟩, ⟨567, true, (102623/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (152437/1000000)⟩, ⟨579, true, (60897/500000)⟩, ⟨478, true, (162589/1000000)⟩, ⟨126, true, (29627/200000)⟩, ⟨678, true, (148111/1000000)⟩, ⟨468, true, (82951/500000)⟩, ⟨567, true, (102623/1000000)⟩, ⟨69, true, (10289/62500)⟩, ⟨56, true, (172659/500000)⟩, ⟨267, true, (98271/1000000)⟩, ⟨467, true, (72947/500000)⟩, ⟨179, true, (12027/125000)⟩, ⟨169, true, (51483/500000)⟩, ⟨146, true, (4569/12500)⟩, ⟨578, true, (14709/125000)⟩, ⟨357, true, (39989/250000)⟩, ⟨139, false, (497813/1000000)⟩, ⟨349, true, (127717/250000)⟩, ⟨128, true, (193937/500000)⟩, ⟨15, false, (14607/25000)⟩, ⟨13, true, (86613/250000)⟩, ⟨25, true, (154793/500000)⟩, ⟨379, true, (124189/1000000)⟩, ⟨178, true, (59057/500000)⟩, ⟨168, true, (31921/200000)⟩, ⟨139, true, (24613/200000)⟩, ⟨15, true, (9681/62500)⟩, ⟨356, true, (11413/62500)⟩, ⟨138, true, (114839/500000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨589, false, (81561891931/125000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨258, false, (4019407183/5000000000)⟩, ⟨248, false, (19416171461/31250000000)⟩, ⟨124, false, (1092935161/1250000000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (98023536897/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨245, true, (47061839829/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (3103294113/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 19, 23, 25, 26, 32, 37, 38, 43, 49, 50, 58, 59, 60, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [32, 56, 59, 2, 76, 18, 72], ⟨127, true, (208333/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [33, 57, 60, 3, 14, 25, 13], ⟨167, true, (148773/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [33, 25, 16, 60, 89, 22, 87], ⟨37, true, (14081/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 26, 17, 61, 30, 69, 68], ⟨367, true, (10657/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [34, 60, 5, 18, 25, 93, 92], ⟨27, true, (81409/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 61, 6, 19, 72, 33, 30], ⟨137, true, (25989/125000)⟩⟩, ⟨.polynomial 58, [93, 56], ⟨58, true, (445649/1000000)⟩⟩, ⟨.polynomial 59, [3, 13], ⟨35, true, (716043/1000000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (716043/1000000)⟩, ⟨58, true, (445649/1000000)⟩, ⟨137, true, (25989/125000)⟩, ⟨27, true, (81409/500000)⟩, ⟨367, true, (10657/100000)⟩, ⟨37, true, (14081/40000)⟩, ⟨167, true, (148773/1000000)⟩, ⟨127, true, (208333/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [3, 90, 81], ⟨25, true, (174409/500000)⟩⟩, ⟨.polynomial 1, [95, 16, 73], ⟨39, true, (10957/31250)⟩⟩, ⟨.polynomial 60, [93, 10, 70], ⟨14, true, (338437/1000000)⟩⟩, ⟨.polynomial 61, [90, 20, 7], ⟨237, true, (297841/1000000)⟩⟩, ⟨.polynomial 62, [87, 83, 17], ⟨248, true, (175951/500000)⟩⟩, ⟨.polynomial 63, [16, 84, 37], ⟨128, true, (20037/50000)⟩⟩, ⟨.polynomial 64, [23, 85, 18], ⟨278, true, (169691/500000)⟩⟩, ⟨.polynomial 65, [84, 9, 75], ⟨134, true, (594591/1000000)⟩⟩]
def state11 : List Endpoint := [⟨134, true, (594591/1000000)⟩, ⟨278, true, (169691/500000)⟩, ⟨128, true, (20037/50000)⟩, ⟨248, true, (175951/500000)⟩, ⟨237, true, (297841/1000000)⟩, ⟨14, true, (338437/1000000)⟩, ⟨39, true, (10957/31250)⟩, ⟨25, true, (174409/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [31, 38, 17], ⟨359, true, (405939/1000000)⟩⟩, ⟨.polynomial 66, [77, 27, 15], ⟨146, true, (387667/1000000)⟩⟩, ⟨.polynomial 67, [76, 24, 16], ⟨156, true, (86099/250000)⟩⟩, ⟨.polynomial 5, [110, 6, 108, 95, 59], ⟨24, true, (243807/1000000)⟩⟩, ⟨.polynomial 7, [12, 88, 105, 90, 73], ⟨358, true, (126189/1000000)⟩⟩, ⟨.polynomial 9, [41, 89, 106, 5, 74], ⟨138, true, (30311/125000)⟩⟩, ⟨.polynomial 10, [19, 90, 107, 91, 75], ⟨378, true, (70181/500000)⟩⟩, ⟨.polynomial 11, [108, 40, 13, 91, 76], ⟨389, true, (214371/1000000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (214371/1000000)⟩, ⟨378, true, (70181/500000)⟩, ⟨138, true, (30311/125000)⟩, ⟨358, true, (126189/1000000)⟩, ⟨24, true, (243807/1000000)⟩, ⟨156, true, (86099/250000)⟩, ⟨146, true, (387667/1000000)⟩, ⟨359, true, (405939/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [16, 90, 110, 91, 75], ⟨356, true, (18577/100000)⟩⟩, ⟨.polynomial 13, [17, 82, 51, 8, 61], ⟨59, true, (148959/1000000)⟩⟩, ⟨.polynomial 14, [46, 83, 107, 93, 42], ⟨15, true, (172841/1000000)⟩⟩, ⟨.polynomial 14, [47, 84, 108, 94, 46], ⟨139, true, (73631/500000)⟩⟩, ⟨.polynomial 15, [25, 101, 110, 16, 83], ⟨357, true, (169587/1000000)⟩⟩, ⟨.polynomial 68, [102, 85, 14, 30, 68], ⟨578, true, (1707/12500)⟩⟩, ⟨.polynomial 69, [29, 86, 15, 41, 69], ⟨178, true, (35537/250000)⟩⟩, ⟨.polynomial 70, [100, 42, 53, 91, 66], ⟨479, true, (46677/500000)⟩⟩]
def state13 : List Endpoint := [⟨479, true, (46677/500000)⟩, ⟨178, true, (35537/250000)⟩, ⟨578, true, (1707/12500)⟩, ⟨357, true, (169587/1000000)⟩, ⟨139, true, (73631/500000)⟩, ⟨15, true, (172841/1000000)⟩, ⟨59, true, (148959/1000000)⟩, ⟨356, true, (18577/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨479, true, (46677/500000)⟩, ⟨178, true, (35537/250000)⟩, ⟨578, true, (1707/12500)⟩, ⟨357, true, (169587/1000000)⟩, ⟨139, true, (73631/500000)⟩, ⟨15, true, (172841/1000000)⟩, ⟨59, true, (148959/1000000)⟩, ⟨356, true, (18577/100000)⟩, ⟨389, true, (214371/1000000)⟩, ⟨378, true, (70181/500000)⟩, ⟨138, true, (30311/125000)⟩, ⟨358, true, (126189/1000000)⟩, ⟨24, true, (243807/1000000)⟩, ⟨156, true, (86099/250000)⟩, ⟨146, true, (387667/1000000)⟩, ⟨134, true, (594591/1000000)⟩, ⟨278, true, (169691/500000)⟩, ⟨128, true, (20037/50000)⟩, ⟨248, true, (175951/500000)⟩, ⟨14, true, (338437/1000000)⟩, ⟨25, true, (174409/500000)⟩, ⟨35, true, (716043/1000000)⟩, ⟨58, true, (445649/1000000)⟩, ⟨137, true, (25989/125000)⟩, ⟨37, true, (14081/40000)⟩, ⟨127, true, (208333/1000000)⟩, ⟨17, true, (152437/1000000)⟩, ⟨579, true, (60897/500000)⟩, ⟨478, true, (162589/1000000)⟩, ⟨56, true, (172659/500000)⟩, ⟨179, true, (12027/125000)⟩, ⟨13, true, (86613/250000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨589, false, (81561891931/125000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨258, false, (4019407183/5000000000)⟩, ⟨248, false, (19416171461/31250000000)⟩, ⟨124, false, (1092935161/1250000000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (98023536897/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨245, true, (47061839829/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 29, 31, 32, 33, 34, 40, 43, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [76, 86, 14, 90, 75, 31, 56], ⟨126, true, (152069/1000000)⟩⟩, ⟨.polynomial 20, [10, 7, 60, 22, 9, 83, 52], ⟨379, true, (125879/1000000)⟩⟩, ⟨.polynomial 72, [79, 82, 65, 90, 20, 31, 47], ⟨46, true, (183701/1000000)⟩⟩, ⟨.polynomial 22, [34, 78, 69, 15, 89, 79, 52], ⟨16, true, (171331/1000000)⟩⟩, ⟨.polynomial 73, [19, 75, 18, 82, 70, 22, 47], ⟨346, true, (75391/500000)⟩⟩, ⟨.polynomial 28, [80, 15, 76, 20, 23, 71, 53], ⟨468, true, (169733/1000000)⟩⟩, ⟨.polynomial 74, [17, 2, 28, 72, 91, 19, 61], ⟨168, true, (183109/1000000)⟩⟩, ⟨.polynomial 33, [28, 37, 12, 5, 38, 34, 46], ⟨79, true, (30569/200000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (30569/200000)⟩, ⟨168, true, (183109/1000000)⟩, ⟨468, true, (169733/1000000)⟩, ⟨346, true, (75391/500000)⟩, ⟨16, true, (171331/1000000)⟩, ⟨46, true, (183701/1000000)⟩, ⟨379, true, (125879/1000000)⟩, ⟨126, true, (152069/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [29, 67, 19, 0, 93, 35, 59], ⟨379, true, (28087/200000)⟩⟩, ⟨.polynomial 35, [85, 68, 26, 9, 27, 39, 45], ⟨279, true, (178941/1000000)⟩⟩, ⟨.polynomial 75, [96, 7, 5], ⟨34, true, (427483/1000000)⟩⟩, ⟨.polynomial 40, [97, 7, 77], ⟨13, true, (357331/1000000)⟩⟩, ⟨.polynomial 48, [87, 83, 6], ⟨248, true, (355733/1000000)⟩⟩, ⟨.polynomial 50, [86, 3, 40], ⟨259, true, (78747/200000)⟩⟩, ⟨.polynomial 51, [13, 85, 7], ⟨128, true, (214089/500000)⟩⟩, ⟨.polynomial 53, [18, 6, 42], ⟨359, true, (53977/125000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (53977/125000)⟩, ⟨128, true, (214089/500000)⟩, ⟨259, true, (78747/200000)⟩, ⟨248, true, (355733/1000000)⟩, ⟨13, true, (357331/1000000)⟩, ⟨34, true, (427483/1000000)⟩, ⟨279, true, (178941/1000000)⟩, ⟨379, true, (28087/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 54, [54, 7, 48], ⟨139, false, (481567/1000000)⟩⟩, ⟨.polynomial 55, [78, 45, 18], ⟨148, true, (397737/1000000)⟩⟩, ⟨.polynomial 56, [46, 18, 77], ⟨489, true, (348943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 90, 99, 107, 38, 95, 1], ⟨146, true, (402459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 27, 49, 106, 101, 24, 80], ⟨169, true, (57279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [76, 24, 103, 45, 26, 88], ⟨157, true, (2989/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 25, 104, 46, 103, 26, 82], ⟨179, true, (49403/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [76, 88, 103, 109, 106, 92, 51], ⟨467, true, (147427/1000000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (147427/1000000)⟩, ⟨179, true, (49403/500000)⟩, ⟨157, true, (2989/31250)⟩, ⟨169, true, (57279/500000)⟩, ⟨146, true, (402459/1000000)⟩, ⟨489, true, (348943/1000000)⟩, ⟨148, true, (397737/1000000)⟩, ⟨139, false, (481567/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [76, 85, 50, 107, 112, 99, 23], ⟨267, true, (50183/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 20, 100, 104, 45, 46, 109], ⟨56, true, (89521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 21, 101, 105, 99, 29, 90], ⟨567, true, (104007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [75, 93, 26, 106, 14, 95, 9], ⟨468, true, (174009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 94, 27, 107, 44, 37, 29], ⟨678, true, (42257/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 90, 54, 103, 15, 91, 89], ⟨579, true, (124987/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [76, 2, 101, 105, 106, 15], ⟨126, true, (154167/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [75, 1, 21, 104, 18, 94, 12], ⟨478, true, (169083/1000000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (169083/1000000)⟩, ⟨126, true, (154167/1000000)⟩, ⟨579, true, (124987/1000000)⟩, ⟨678, true, (42257/250000)⟩, ⟨468, true, (174009/1000000)⟩, ⟨567, true, (104007/1000000)⟩, ⟨56, true, (89521/250000)⟩, ⟨267, true, (50183/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨478, true, (169083/1000000)⟩, ⟨126, true, (154167/1000000)⟩, ⟨678, true, (42257/250000)⟩, ⟨468, true, (174009/1000000)⟩, ⟨567, true, (104007/1000000)⟩, ⟨56, true, (89521/250000)⟩, ⟨267, true, (50183/500000)⟩, ⟨467, true, (147427/1000000)⟩, ⟨179, true, (49403/500000)⟩, ⟨157, true, (2989/31250)⟩, ⟨169, true, (57279/500000)⟩, ⟨146, true, (402459/1000000)⟩, ⟨139, false, (481567/1000000)⟩, ⟨359, true, (53977/125000)⟩, ⟨128, true, (214089/500000)⟩, ⟨13, true, (357331/1000000)⟩, ⟨34, true, (427483/1000000)⟩, ⟨379, true, (28087/200000)⟩, ⟨79, true, (30569/200000)⟩, ⟨168, true, (183109/1000000)⟩, ⟨479, true, (46677/500000)⟩, ⟨178, true, (35537/250000)⟩, ⟨578, true, (1707/12500)⟩, ⟨139, true, (73631/500000)⟩, ⟨356, true, (18577/100000)⟩, ⟨138, true, (30311/125000)⟩, ⟨14, true, (338437/1000000)⟩, ⟨35, true, (716043/1000000)⟩, ⟨137, true, (25989/125000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨589, false, (81561891931/125000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨258, false, (4019407183/5000000000)⟩, ⟨248, false, (19416171461/31250000000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨245, true, (47061839829/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 21, 23, 24, 25, 32, 33, 34, 36, 39, 42, 51, 53, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 57, 28, 65, 13, 58, 56], ⟨579, true, (129159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 21, 18, 66, 16, 27, 77], ⟨17, true, (33193/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [34, 57, 22, 2, 73, 16, 70], ⟨127, true, (2143/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [35, 58, 23, 3, 14, 22, 13], ⟨167, true, (165749/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [35, 25, 26, 13, 31, 19, 83], ⟨37, true, (372369/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 26, 27, 14, 29, 67, 66], ⟨367, true, (109907/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [36, 61, 5, 28, 69, 31, 29], ⟨137, true, (227609/1000000)⟩⟩, ⟨.polynomial 58, [34, 56], ⟨58, true, (114951/250000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (114951/250000)⟩, ⟨137, true, (227609/1000000)⟩, ⟨367, true, (109907/1000000)⟩, ⟨37, true, (372369/1000000)⟩, ⟨167, true, (165749/1000000)⟩, ⟨127, true, (2143/10000)⟩, ⟨17, true, (33193/200000)⟩, ⟨579, true, (129159/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [2, 12], ⟨35, true, (180191/250000)⟩⟩, ⟨.polynomial 60, [87, 7, 66], ⟨14, true, (70393/200000)⟩⟩, ⟨.polynomial 61, [84, 16, 4], ⟨237, true, (303273/1000000)⟩⟩, ⟨.polynomial 62, [81, 78, 14], ⟨248, true, (360009/1000000)⟩⟩, ⟨.polynomial 63, [13, 79, 31], ⟨128, true, (107569/250000)⟩⟩, ⟨.polynomial 64, [19, 80, 15], ⟨278, true, (181197/500000)⟩⟩, ⟨.polynomial 65, [79, 7, 71], ⟨134, true, (38393/62500)⟩⟩, ⟨.polynomial 66, [72, 22, 11], ⟨146, true, (12693/31250)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (12693/31250)⟩, ⟨134, true, (38393/62500)⟩, ⟨278, true, (181197/500000)⟩, ⟨128, true, (107569/250000)⟩, ⟨248, true, (360009/1000000)⟩, ⟨237, true, (303273/1000000)⟩, ⟨14, true, (70393/200000)⟩, ⟨35, true, (180191/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [25, 20, 12], ⟨156, true, (91351/250000)⟩⟩, ⟨.polynomial 5, [100, 5, 98, 88, 57], ⟨24, true, (244723/1000000)⟩⟩, ⟨.polynomial 7, [9, 82, 97, 84, 70], ⟨358, true, (63363/500000)⟩⟩, ⟨.polynomial 9, [34, 83, 98, 4, 71], ⟨138, true, (62613/250000)⟩⟩, ⟨.polynomial 10, [15, 84, 99, 85, 72], ⟨378, true, (71339/500000)⟩⟩, ⟨.polynomial 12, [12, 83, 101, 84, 71], ⟨356, true, (11653/62500)⟩⟩, ⟨.polynomial 14, [37, 78, 98, 85, 34], ⟨15, true, (45193/250000)⟩⟩, ⟨.polynomial 76, [38, 31, 99, 16, 69], ⟨139, true, (38579/250000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (38579/250000)⟩, ⟨15, true, (45193/250000)⟩, ⟨356, true, (11653/62500)⟩, ⟨378, true, (71339/500000)⟩, ⟨138, true, (62613/250000)⟩, ⟨358, true, (63363/500000)⟩, ⟨24, true, (244723/1000000)⟩, ⟨156, true, (91351/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [19, 93, 101, 13, 78], ⟨357, true, (176313/1000000)⟩⟩, ⟨.polynomial 77, [102, 22, 23, 94, 79], ⟨157, true, (3101/31250)⟩⟩, ⟨.polynomial 68, [95, 81, 12, 25, 65], ⟨578, true, (151509/1000000)⟩⟩, ⟨.polynomial 69, [24, 82, 13, 35, 66], ⟨178, true, (152277/1000000)⟩⟩, ⟨.polynomial 70, [93, 36, 45, 85, 63], ⟨479, true, (98681/1000000)⟩⟩, ⟨.polynomial 71, [100, 109, 13, 113, 99, 44, 81], ⟨126, true, (77707/500000)⟩⟩, ⟨.polynomial 72, [102, 105, 89, 112, 18, 35, 72], ⟨46, true, (1929/10000)⟩⟩, ⟨.polynomial 22, [46, 101, 93, 13, 111, 102, 76], ⟨16, true, (86513/500000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (86513/500000)⟩, ⟨46, true, (1929/10000)⟩, ⟨126, true, (77707/500000)⟩, ⟨479, true, (98681/1000000)⟩, ⟨178, true, (152277/1000000)⟩, ⟨578, true, (151509/1000000)⟩, ⟨157, true, (3101/31250)⟩, ⟨357, true, (176313/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 73, [17, 99, 16, 105, 94, 20, 72], ⟨346, true, (9751/62500)⟩⟩, ⟨.polynomial 28, [103, 13, 100, 18, 21, 95, 77], ⟨468, true, (174839/1000000)⟩⟩, ⟨.polynomial 74, [15, 2, 26, 96, 113, 17, 85], ⟨168, true, (4793/25000)⟩⟩, ⟨.polynomial 32, [51, 90, 99, 53, 114, 6, 69], ⟨48, true, (74217/250000)⟩⟩, ⟨.polynomial 33, [27, 44, 13, 53, 51, 35, 72], ⟨79, true, (41061/250000)⟩⟩, ⟨.polynomial 34, [28, 92, 18, 0, 116, 36, 84], ⟨379, true, (72573/500000)⟩⟩, ⟨.polynomial 35, [109, 93, 25, 9, 26, 46, 71], ⟨279, true, (188451/1000000)⟩⟩, ⟨.polynomial 75, [119, 8, 6], ⟨34, true, (110479/250000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (110479/250000)⟩, ⟨279, true, (188451/1000000)⟩, ⟨379, true, (72573/500000)⟩, ⟨79, true, (41061/250000)⟩, ⟨48, true, (74217/250000)⟩, ⟨168, true, (4793/25000)⟩, ⟨468, true, (174839/1000000)⟩, ⟨346, true, (9751/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨34, true, (110479/250000)⟩, ⟨279, true, (188451/1000000)⟩, ⟨379, true, (72573/500000)⟩, ⟨79, true, (41061/250000)⟩, ⟨48, true, (74217/250000)⟩, ⟨168, true, (4793/25000)⟩, ⟨468, true, (174839/1000000)⟩, ⟨346, true, (9751/62500)⟩, ⟨16, true, (86513/500000)⟩, ⟨126, true, (77707/500000)⟩, ⟨479, true, (98681/1000000)⟩, ⟨178, true, (152277/1000000)⟩, ⟨578, true, (151509/1000000)⟩, ⟨157, true, (3101/31250)⟩, ⟨357, true, (176313/1000000)⟩, ⟨139, true, (38579/250000)⟩, ⟨356, true, (11653/62500)⟩, ⟨378, true, (71339/500000)⟩, ⟨138, true, (62613/250000)⟩, ⟨134, true, (38393/62500)⟩, ⟨278, true, (181197/500000)⟩, ⟨14, true, (70393/200000)⟩, ⟨35, true, (180191/250000)⟩, ⟨137, true, (227609/1000000)⟩, ⟨37, true, (372369/1000000)⟩, ⟨17, true, (33193/200000)⟩, ⟨579, true, (129159/1000000)⟩, ⟨478, true, (169083/1000000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨248, false, (19416171461/31250000000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 25, 26, 30, 31, 33, 35, 38, 39, 40, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [76, 8, 59], ⟨13, true, (179513/500000)⟩⟩, ⟨.polynomial 48, [68, 65, 7], ⟨248, true, (360839/1000000)⟩⟩, ⟨.polynomial 51, [11, 66, 7], ⟨128, true, (220067/500000)⟩⟩, ⟨.polynomial 53, [17, 5, 29], ⟨359, true, (225309/500000)⟩⟩, ⟨.polynomial 54, [37, 6, 32], ⟨139, false, (59607/125000)⟩⟩, ⟨.polynomial 55, [59, 32, 16], ⟨148, true, (10359/25000)⟩⟩, ⟨.polynomial 56, [33, 16, 58], ⟨489, true, (90191/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 21, 80, 31, 79, 22, 60], ⟨179, true, (2489/25000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (2489/25000)⟩, ⟨489, true, (90191/250000)⟩, ⟨148, true, (10359/25000)⟩, ⟨139, false, (59607/125000)⟩, ⟨359, true, (225309/500000)⟩, ⟨128, true, (220067/500000)⟩, ⟨248, true, (360839/1000000)⟩, ⟨13, true, (179513/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 66, 79, 84, 29, 27, 2], ⟨146, true, (417357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 63, 34, 83, 87, 76, 18], ⟨267, true, (100783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 17, 77, 80, 76, 24, 67], ⟨567, true, (52487/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 70, 20, 81, 9, 72, 5], ⟨468, true, (177111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [53, 71, 21, 82, 32, 29, 23], ⟨678, true, (175413/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [53, 1, 77, 80, 81, 10], ⟨126, true, (155957/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [53, 40, 15, 80, 12, 70, 7], ⟨478, true, (86459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 69, 38, 77, 11, 70, 68], ⟨579, true, (26233/200000)⟩⟩]
def state24 : List Endpoint := [⟨579, true, (26233/200000)⟩, ⟨478, true, (86459/500000)⟩, ⟨126, true, (155957/1000000)⟩, ⟨678, true, (175413/1000000)⟩, ⟨468, true, (177111/1000000)⟩, ⟨567, true, (52487/500000)⟩, ⟨267, true, (100783/1000000)⟩, ⟨146, true, (417357/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [51, 26, 18, 78, 15, 37, 88], ⟨17, true, (85879/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [47, 69, 27, 2, 85, 14, 82], ⟨127, true, (54719/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [48, 70, 28, 3, 37, 36, 33], ⟨137, true, (46993/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [48, 30, 31, 32, 41, 18, 94], ⟨37, true, (380797/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 31, 32, 33, 36, 79, 78], ⟨367, true, (22249/200000)⟩⟩, ⟨.polynomial 59, [0, 10], ⟨35, true, (723069/1000000)⟩⟩, ⟨.polynomial 60, [96, 5, 76], ⟨14, true, (178879/500000)⟩⟩, ⟨.polynomial 61, [93, 13, 2], ⟨237, true, (76257/250000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (76257/250000)⟩, ⟨14, true, (178879/500000)⟩, ⟨35, true, (723069/1000000)⟩, ⟨367, true, (22249/200000)⟩, ⟨37, true, (380797/1000000)⟩, ⟨137, true, (46993/200000)⟩, ⟨127, true, (54719/250000)⟩, ⟨17, true, (85879/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [91, 88, 12], ⟨248, true, (363111/1000000)⟩⟩, ⟨.polynomial 63, [11, 89, 30], ⟨128, true, (440677/1000000)⟩⟩, ⟨.polynomial 64, [16, 90, 13], ⟨278, true, (92299/250000)⟩⟩, ⟨.polynomial 65, [89, 8, 81], ⟨134, true, (155411/250000)⟩⟩, ⟨.polynomial 5, [107, 3, 105, 96, 66], ⟨24, true, (122537/500000)⟩⟩, ⟨.polynomial 7, [7, 90, 104, 92, 78], ⟨358, true, (126989/1000000)⟩⟩, ⟨.polynomial 9, [29, 91, 105, 2, 79], ⟨138, true, (253157/1000000)⟩⟩, ⟨.polynomial 10, [11, 92, 106, 93, 80], ⟨378, true, (143637/1000000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (143637/1000000)⟩, ⟨138, true, (253157/1000000)⟩, ⟨358, true, (126989/1000000)⟩, ⟨24, true, (122537/500000)⟩, ⟨134, true, (155411/250000)⟩, ⟨278, true, (92299/250000)⟩, ⟨128, true, (440677/1000000)⟩, ⟨248, true, (363111/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨378, true, (143637/1000000)⟩, ⟨138, true, (253157/1000000)⟩, ⟨358, true, (126989/1000000)⟩, ⟨24, true, (122537/500000)⟩, ⟨134, true, (155411/250000)⟩, ⟨278, true, (92299/250000)⟩, ⟨128, true, (440677/1000000)⟩, ⟨248, true, (363111/1000000)⟩, ⟨237, true, (76257/250000)⟩, ⟨14, true, (178879/500000)⟩, ⟨35, true, (723069/1000000)⟩, ⟨37, true, (380797/1000000)⟩, ⟨137, true, (46993/200000)⟩, ⟨127, true, (54719/250000)⟩, ⟨17, true, (85879/500000)⟩, ⟨579, true, (26233/200000)⟩, ⟨478, true, (86459/500000)⟩, ⟨146, true, (417357/1000000)⟩, ⟨179, true, (2489/25000)⟩, ⟨139, false, (59607/125000)⟩, ⟨13, true, (179513/500000)⟩, ⟨34, true, (110479/250000)⟩, ⟨379, true, (72573/500000)⟩, ⟨79, true, (41061/250000)⟩, ⟨48, true, (74217/250000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨379, false, (137270288421/500000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 23, 24, 27, 31, 32, 34, 35, 36, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 12, [10, 55, 72, 56, 43], ⟨356, true, (93389/500000)⟩⟩, ⟨.polynomial 14, [21, 50, 69, 57, 20], ⟨15, true, (182889/1000000)⟩⟩, ⟨.polynomial 76, [22, 20, 70, 14, 41], ⟨139, true, (157383/1000000)⟩⟩, ⟨.polynomial 15, [14, 65, 72, 11, 50], ⟨357, true, (17897/100000)⟩⟩, ⟨.polynomial 77, [73, 17, 18, 66, 51], ⟨157, true, (50969/500000)⟩⟩, ⟨.polynomial 68, [67, 53, 10, 20, 39], ⟨578, true, (155933/1000000)⟩⟩, ⟨.polynomial 69, [19, 54, 11, 24, 40], ⟨178, true, (156037/1000000)⟩⟩, ⟨.polynomial 70, [65, 25, 29, 57, 37], ⟨479, true, (25057/250000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (25057/250000)⟩, ⟨178, true, (156037/1000000)⟩, ⟨578, true, (155933/1000000)⟩, ⟨157, true, (50969/500000)⟩, ⟨357, true, (17897/100000)⟩, ⟨139, true, (157383/1000000)⟩, ⟨15, true, (182889/1000000)⟩, ⟨356, true, (93389/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 71, [72, 80, 25, 84, 71, 28, 53], ⟨126, true, (1961/12500)⟩⟩, ⟨.polynomial 22, [29, 72, 64, 12, 81, 73, 47], ⟨16, true, (4333/25000)⟩⟩, ⟨.polynomial 73, [14, 70, 27, 75, 65, 17, 45], ⟨346, true, (158461/1000000)⟩⟩, ⟨.polynomial 78, [68, 1, 35, 66, 82, 28, 56], ⟨168, true, (12253/62500)⟩⟩, ⟨.polynomial 32, [33, 60, 69, 35, 83, 4, 41], ⟨48, true, (307191/1000000)⟩⟩, ⟨.polynomial 33, [23, 31, 11, 35, 33, 28, 44], ⟨79, true, (167547/1000000)⟩⟩, ⟨.polynomial 34, [24, 62, 16, 0, 85, 29, 54], ⟨379, true, (29319/200000)⟩⟩, ⟨.polynomial 35, [79, 63, 21, 7, 22, 33, 43], ⟨279, true, (191669/1000000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (191669/1000000)⟩, ⟨379, true, (29319/200000)⟩, ⟨79, true, (167547/1000000)⟩, ⟨48, true, (307191/1000000)⟩, ⟨168, true, (12253/62500)⟩, ⟨346, true, (158461/1000000)⟩, ⟨16, true, (4333/25000)⟩, ⟨126, true, (1961/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [88, 6, 71], ⟨13, true, (8983/25000)⟩⟩, ⟨.polynomial 51, [8, 77, 5], ⟨128, true, (55741/125000)⟩⟩, ⟨.polynomial 53, [14, 3, 33], ⟨359, true, (45673/100000)⟩⟩, ⟨.polynomial 54, [49, 4, 44], ⟨139, false, (475407/1000000)⟩⟩, ⟨.polynomial 55, [70, 36, 13], ⟨148, true, (84391/200000)⟩⟩, ⟨.polynomial 56, [37, 13, 69], ⟨489, true, (183073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 18, 91, 33, 90, 19, 71], ⟨179, true, (6243/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 77, 90, 95, 32, 27, 2], ⟨146, true, (423827/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (423827/1000000)⟩, ⟨179, true, (6243/62500)⟩, ⟨489, true, (183073/500000)⟩, ⟨148, true, (84391/200000)⟩, ⟨139, false, (475407/1000000)⟩, ⟨359, true, (45673/100000)⟩, ⟨128, true, (55741/125000)⟩, ⟨13, true, (8983/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 74, 38, 94, 98, 87, 15], ⟨267, true, (50483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 14, 88, 91, 87, 21, 78], ⟨567, true, (26339/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [63, 81, 17, 92, 33, 83, 5], ⟨468, true, (178519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 82, 18, 93, 32, 27, 20], ⟨678, true, (88803/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [64, 43, 12, 90, 35, 80, 6], ⟨478, true, (21839/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 79, 41, 87, 10, 80, 78], ⟨579, true, (65909/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 22, 15, 88, 13, 39, 98], ⟨17, true, (43453/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [58, 79, 23, 2, 95, 13, 92], ⟨127, true, (220601/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (220601/1000000)⟩, ⟨17, true, (43453/250000)⟩, ⟨579, true, (65909/500000)⟩, ⟨478, true, (21839/125000)⟩, ⟨678, true, (88803/500000)⟩, ⟨468, true, (178519/1000000)⟩, ⟨567, true, (26339/250000)⟩, ⟨267, true, (50483/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨127, true, (220601/1000000)⟩, ⟨17, true, (43453/250000)⟩, ⟨579, true, (65909/500000)⟩, ⟨478, true, (21839/125000)⟩, ⟨678, true, (88803/500000)⟩, ⟨468, true, (178519/1000000)⟩, ⟨567, true, (26339/250000)⟩, ⟨267, true, (50483/500000)⟩, ⟨146, true, (423827/1000000)⟩, ⟨179, true, (6243/62500)⟩, ⟨139, false, (475407/1000000)⟩, ⟨128, true, (55741/125000)⟩, ⟨13, true, (8983/25000)⟩, ⟨379, true, (29319/200000)⟩, ⟨48, true, (307191/1000000)⟩, ⟨479, true, (25057/250000)⟩, ⟨178, true, (156037/1000000)⟩, ⟨578, true, (155933/1000000)⟩, ⟨157, true, (50969/500000)⟩, ⟨139, true, (157383/1000000)⟩, ⟨356, true, (93389/500000)⟩, ⟨138, true, (253157/1000000)⟩, ⟨134, true, (155411/250000)⟩, ⟨35, true, (723069/1000000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 17, 19, 24, 25, 26, 27, 29, 31, 33, 36, 42, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [26, 46, 15, 3, 22, 21, 19], ⟨137, true, (238821/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [26, 17, 18, 19, 24, 13, 70], ⟨37, true, (383901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [27, 18, 19, 20, 22, 55, 54], ⟨367, true, (111761/1000000)⟩⟩, ⟨.polynomial 59, [0, 9], ⟨35, true, (723967/1000000)⟩⟩, ⟨.polynomial 60, [72, 5, 52], ⟨14, true, (89953/250000)⟩⟩, ⟨.polynomial 61, [69, 12, 2], ⟨237, true, (305727/1000000)⟩⟩, ⟨.polynomial 62, [67, 64, 11], ⟨248, true, (364519/1000000)⟩⟩, ⟨.polynomial 64, [14, 65, 11], ⟨278, true, (92893/250000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (92893/250000)⟩, ⟨248, true, (364519/1000000)⟩, ⟨237, true, (305727/1000000)⟩, ⟨14, true, (89953/250000)⟩, ⟨35, true, (723967/1000000)⟩, ⟨367, true, (111761/1000000)⟩, ⟨37, true, (383901/1000000)⟩, ⟨137, true, (238821/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [64, 7, 56], ⟨134, true, (1251/2000)⟩⟩, ⟨.polynomial 79, [57, 12, 25], ⟨148, true, (423749/1000000)⟩⟩, ⟨.polynomial 5, [83, 3, 81, 72, 43], ⟨24, true, (245233/1000000)⟩⟩, ⟨.polynomial 7, [7, 66, 80, 68, 54], ⟨358, true, (127091/1000000)⟩⟩, ⟨.polynomial 9, [24, 67, 81, 3, 55], ⟨138, true, (63627/250000)⟩⟩, ⟨.polynomial 10, [11, 68, 82, 69, 56], ⟨378, true, (14399/100000)⟩⟩, ⟨.polynomial 12, [10, 67, 84, 68, 55], ⟨356, true, (186907/1000000)⟩⟩, ⟨.polynomial 14, [27, 62, 81, 69, 25], ⟨15, true, (11469/62500)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (11469/62500)⟩, ⟨356, true, (186907/1000000)⟩, ⟨378, true, (14399/100000)⟩, ⟨138, true, (63627/250000)⟩, ⟨358, true, (127091/1000000)⟩, ⟨24, true, (245233/1000000)⟩, ⟨148, true, (423749/1000000)⟩, ⟨134, true, (1251/2000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 76, [28, 25, 82, 15, 53], ⟨139, true, (39691/250000)⟩⟩, ⟨.polynomial 15, [15, 77, 84, 11, 62], ⟨357, true, (179963/1000000)⟩⟩, ⟨.polynomial 77, [85, 18, 19, 78, 63], ⟨157, true, (25731/250000)⟩⟩, ⟨.polynomial 68, [79, 65, 11, 21, 51], ⟨578, true, (157447/1000000)⟩⟩, ⟨.polynomial 69, [20, 66, 12, 29, 52], ⟨178, true, (78727/500000)⟩⟩, ⟨.polynomial 70, [77, 30, 34, 69, 49], ⟨479, true, (10077/100000)⟩⟩, ⟨.polynomial 71, [84, 92, 30, 96, 83, 34, 65], ⟨126, true, (3153/20000)⟩⟩, ⟨.polynomial 80, [13, 21, 10, 91, 78, 24, 54], ⟨78, true, (232393/1000000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (232393/1000000)⟩, ⟨126, true, (3153/20000)⟩, ⟨479, true, (10077/100000)⟩, ⟨178, true, (78727/500000)⟩, ⟨578, true, (157447/1000000)⟩, ⟨157, true, (25731/250000)⟩, ⟨357, true, (179963/1000000)⟩, ⟨139, true, (39691/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [36, 85, 77, 13, 94, 86, 60], ⟨16, true, (34677/200000)⟩⟩, ⟨.polynomial 73, [16, 83, 33, 88, 78, 18, 58], ⟨346, true, (159787/1000000)⟩⟩, ⟨.polynomial 78, [81, 1, 40, 79, 95, 34, 69], ⟨168, true, (2493/12500)⟩⟩, ⟨.polynomial 33, [23, 36, 11, 40, 39, 29, 56], ⟨79, true, (84323/500000)⟩⟩, ⟨.polynomial 34, [24, 74, 16, 0, 97, 30, 66], ⟨379, true, (14709/100000)⟩⟩, ⟨.polynomial 35, [91, 75, 40, 7, 22, 38, 56], ⟨279, true, (96557/500000)⟩⟩, ⟨.polynomial 40, [100, 5, 83], ⟨13, true, (71877/200000)⟩⟩, ⟨.polynomial 81, [98, 7, 11], ⟨58, true, (12071/25000)⟩⟩]
def state34 : List Endpoint := [⟨58, true, (12071/25000)⟩, ⟨13, true, (71877/200000)⟩, ⟨279, true, (96557/500000)⟩, ⟨379, true, (14709/100000)⟩, ⟨79, true, (84323/500000)⟩, ⟨168, true, (2493/12500)⟩, ⟨346, true, (159787/1000000)⟩, ⟨16, true, (34677/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [9, 90, 5], ⟨128, true, (45009/100000)⟩⟩, ⟨.polynomial 53, [15, 4, 35], ⟨359, true, (458871/1000000)⟩⟩, ⟨.polynomial 54, [62, 5, 58], ⟨139, false, (14841/31250)⟩⟩, ⟨.polynomial 55, [83, 38, 14], ⟨148, true, (212583/500000)⟩⟩, ⟨.polynomial 56, [39, 14, 82], ⟨489, true, (184241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 19, 104, 35, 103, 20, 84], ⟨179, true, (25009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 90, 103, 108, 33, 29, 2], ⟨146, true, (426477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 91, 104, 109, 40, 38, 18], ⟨167, true, (88567/500000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (88567/500000)⟩, ⟨146, true, (426477/1000000)⟩, ⟨179, true, (25009/250000)⟩, ⟨489, true, (184241/500000)⟩, ⟨148, true, (212583/500000)⟩, ⟨139, false, (14841/31250)⟩, ⟨359, true, (458871/1000000)⟩, ⟨128, true, (45009/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨167, true, (88567/500000)⟩, ⟨146, true, (426477/1000000)⟩, ⟨179, true, (25009/250000)⟩, ⟨489, true, (184241/500000)⟩, ⟨148, true, (212583/500000)⟩, ⟨139, false, (14841/31250)⟩, ⟨359, true, (458871/1000000)⟩, ⟨128, true, (45009/100000)⟩, ⟨58, true, (12071/25000)⟩, ⟨13, true, (71877/200000)⟩, ⟨279, true, (96557/500000)⟩, ⟨379, true, (14709/100000)⟩, ⟨346, true, (159787/1000000)⟩, ⟨126, true, (3153/20000)⟩, ⟨479, true, (10077/100000)⟩, ⟨178, true, (78727/500000)⟩, ⟨578, true, (157447/1000000)⟩, ⟨157, true, (25731/250000)⟩, ⟨357, true, (179963/1000000)⟩, ⟨139, true, (39691/250000)⟩, ⟨356, true, (186907/1000000)⟩, ⟨378, true, (14399/100000)⟩, ⟨138, true, (63627/250000)⟩, ⟨134, true, (1251/2000)⟩, ⟨278, true, (92893/250000)⟩, ⟨248, true, (364519/1000000)⟩, ⟨14, true, (89953/250000)⟩, ⟨35, true, (723967/1000000)⟩, ⟨137, true, (238821/1000000)⟩, ⟨17, true, (43453/250000)⟩, ⟨579, true, (65909/500000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 31, 32, 33, 35, 36, 39, 41, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 55, 29, 75, 79, 68, 13], ⟨267, true, (50531/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 13, 69, 72, 68, 19, 59], ⟨567, true, (105499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [44, 62, 15, 73, 27, 64, 6], ⟨468, true, (179179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [45, 63, 16, 74, 27, 24, 18], ⟨678, true, (223/1250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [45, 34, 14, 71, 29, 61, 7], ⟨478, true, (17549/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 60, 33, 68, 11, 61, 59], ⟨579, true, (66023/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 20, 17, 69, 15, 32, 79], ⟨17, true, (174533/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [40, 60, 21, 2, 76, 14, 73], ⟨127, true, (221543/1000000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (221543/1000000)⟩, ⟨17, true, (174533/1000000)⟩, ⟨579, true, (66023/500000)⟩, ⟨478, true, (17549/100000)⟩, ⟨678, true, (223/1250)⟩, ⟨468, true, (179179/1000000)⟩, ⟨567, true, (105499/1000000)⟩, ⟨267, true, (50531/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [41, 61, 22, 3, 31, 30, 27], ⟨137, true, (240633/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 24, 25, 26, 36, 18, 85], ⟨37, true, (192529/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 25, 26, 27, 30, 70, 69], ⟨367, true, (55979/500000)⟩⟩, ⟨.polynomial 59, [0, 9], ⟨35, true, (724307/1000000)⟩⟩, ⟨.polynomial 60, [87, 5, 67], ⟨14, true, (360533/1000000)⟩⟩, ⟨.polynomial 61, [84, 12, 2], ⟨237, true, (15301/50000)⟩⟩, ⟨.polynomial 62, [82, 79, 11], ⟨248, true, (365179/1000000)⟩⟩, ⟨.polynomial 64, [14, 80, 11], ⟨278, true, (186231/500000)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (186231/500000)⟩, ⟨248, true, (365179/1000000)⟩, ⟨237, true, (15301/50000)⟩, ⟨14, true, (360533/1000000)⟩, ⟨35, true, (724307/1000000)⟩, ⟨367, true, (55979/500000)⟩, ⟨37, true, (192529/500000)⟩, ⟨137, true, (240633/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [79, 7, 71], ⟨134, true, (39207/62500)⟩⟩, ⟨.polynomial 79, [72, 12, 32], ⟨148, true, (53243/125000)⟩⟩, ⟨.polynomial 67, [35, 16, 18], ⟨156, true, (385557/1000000)⟩⟩, ⟨.polynomial 5, [99, 4, 97, 88, 59], ⟨24, true, (61327/250000)⟩⟩, ⟨.polynomial 7, [8, 82, 96, 84, 70], ⟨358, true, (12713/100000)⟩⟩, ⟨.polynomial 9, [30, 83, 97, 4, 71], ⟨138, true, (127567/500000)⟩⟩, ⟨.polynomial 10, [12, 84, 98, 85, 72], ⟨378, true, (72061/500000)⟩⟩, ⟨.polynomial 12, [11, 83, 100, 84, 71], ⟨356, true, (46739/250000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (46739/250000)⟩, ⟨378, true, (72061/500000)⟩, ⟨138, true, (127567/500000)⟩, ⟨358, true, (12713/100000)⟩, ⟨24, true, (61327/250000)⟩, ⟨156, true, (385557/1000000)⟩, ⟨148, true, (53243/125000)⟩, ⟨134, true, (39207/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 14, [33, 78, 97, 85, 29], ⟨15, true, (45927/250000)⟩⟩, ⟨.polynomial 76, [34, 27, 98, 16, 69], ⟨139, true, (39847/250000)⟩⟩, ⟨.polynomial 15, [16, 93, 100, 12, 78], ⟨357, true, (180341/1000000)⟩⟩, ⟨.polynomial 77, [101, 19, 20, 94, 79], ⟨157, true, (51679/500000)⟩⟩, ⟨.polynomial 68, [95, 81, 12, 22, 67], ⟨578, true, (79/500)⟩⟩, ⟨.polynomial 69, [21, 82, 13, 31, 68], ⟨178, true, (158087/1000000)⟩⟩, ⟨.polynomial 70, [93, 32, 41, 85, 65], ⟨479, true, (5049/50000)⟩⟩, ⟨.polynomial 71, [100, 108, 32, 112, 99, 40, 81], ⟨126, true, (157959/1000000)⟩⟩]
def state39 : List Endpoint := [⟨126, true, (157959/1000000)⟩, ⟨479, true, (5049/50000)⟩, ⟨178, true, (158087/1000000)⟩, ⟨578, true, (79/500)⟩, ⟨157, true, (51679/500000)⟩, ⟨357, true, (180341/1000000)⟩, ⟨139, true, (39847/250000)⟩, ⟨15, true, (45927/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨126, true, (157959/1000000)⟩, ⟨479, true, (5049/50000)⟩, ⟨178, true, (158087/1000000)⟩, ⟨578, true, (79/500)⟩, ⟨157, true, (51679/500000)⟩, ⟨357, true, (180341/1000000)⟩, ⟨139, true, (39847/250000)⟩, ⟨15, true, (45927/250000)⟩, ⟨356, true, (46739/250000)⟩, ⟨378, true, (72061/500000)⟩, ⟨138, true, (127567/500000)⟩, ⟨358, true, (12713/100000)⟩, ⟨24, true, (61327/250000)⟩, ⟨156, true, (385557/1000000)⟩, ⟨148, true, (53243/125000)⟩, ⟨134, true, (39207/62500)⟩, ⟨278, true, (186231/500000)⟩, ⟨248, true, (365179/1000000)⟩, ⟨14, true, (360533/1000000)⟩, ⟨35, true, (724307/1000000)⟩, ⟨37, true, (192529/500000)⟩, ⟨137, true, (240633/1000000)⟩, ⟨17, true, (174533/1000000)⟩, ⟨579, true, (66023/500000)⟩, ⟨478, true, (17549/100000)⟩, ⟨146, true, (426477/1000000)⟩, ⟨179, true, (25009/250000)⟩, ⟨128, true, (45009/100000)⟩, ⟨58, true, (12071/25000)⟩, ⟨13, true, (71877/200000)⟩, ⟨379, true, (14709/100000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 33, 34, 39, 40, 41, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [14, 20, 10, 75, 62, 22, 38], ⟨78, true, (234069/1000000)⟩⟩, ⟨.polynomial 22, [30, 69, 61, 13, 78, 70, 44], ⟨16, true, (34681/200000)⟩⟩, ⟨.polynomial 73, [17, 67, 27, 72, 62, 19, 42], ⟨346, true, (80183/500000)⟩⟩, ⟨.polynomial 74, [14, 1, 31, 63, 79, 16, 52], ⟨168, true, (20079/100000)⟩⟩, ⟨.polynomial 33, [23, 30, 11, 34, 33, 27, 40], ⟨79, true, (42263/250000)⟩⟩, ⟨.polynomial 34, [24, 58, 16, 0, 81, 28, 50], ⟨379, true, (147269/1000000)⟩⟩, ⟨.polynomial 35, [75, 59, 33, 7, 23, 32, 40], ⟨279, true, (97003/500000)⟩⟩, ⟨.polynomial 40, [84, 5, 67], ⟨13, true, (71881/200000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (71881/200000)⟩, ⟨279, true, (97003/500000)⟩, ⟨379, true, (147269/1000000)⟩, ⟨79, true, (42263/250000)⟩, ⟨168, true, (20079/100000)⟩, ⟨346, true, (80183/500000)⟩, ⟨16, true, (34681/200000)⟩, ⟨78, true, (234069/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 81, [82, 7, 11], ⟨58, true, (485069/1000000)⟩⟩, ⟨.polynomial 51, [9, 74, 5], ⟨128, true, (451749/1000000)⟩⟩, ⟨.polynomial 53, [15, 4, 33], ⟨359, true, (57457/125000)⟩⟩, ⟨.polynomial 54, [46, 5, 42], ⟨139, false, (474733/1000000)⟩⟩, ⟨.polynomial 55, [67, 36, 14], ⟨148, true, (426577/1000000)⟩⟩, ⟨.polynomial 56, [37, 14, 66], ⟨489, true, (36947/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 19, 88, 34, 87, 20, 68], ⟨179, true, (100103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 74, 87, 92, 33, 30, 2], ⟨146, true, (427557/1000000)⟩⟩]
def state41 : List Endpoint := [⟨146, true, (427557/1000000)⟩, ⟨179, true, (100103/1000000)⟩, ⟨489, true, (36947/100000)⟩, ⟨148, true, (426577/1000000)⟩, ⟨139, false, (474733/1000000)⟩, ⟨359, true, (57457/125000)⟩, ⟨128, true, (451749/1000000)⟩, ⟨58, true, (485069/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 75, 88, 93, 38, 37, 18], ⟨167, true, (89011/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [63, 72, 39, 92, 96, 85, 17], ⟨267, true, (1011/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 15, 86, 89, 85, 23, 76], ⟨567, true, (105553/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [61, 79, 19, 90, 36, 81, 6], ⟨468, true, (89737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 80, 20, 91, 36, 29, 22], ⟨678, true, (22339/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [62, 44, 14, 88, 38, 78, 7], ⟨478, true, (87907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 77, 43, 85, 11, 78, 76], ⟨579, true, (13213/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 24, 17, 86, 15, 41, 96], ⟨17, true, (87397/500000)⟩⟩]
def state42 : List Endpoint := [⟨17, true, (87397/500000)⟩, ⟨579, true, (13213/100000)⟩, ⟨478, true, (87907/500000)⟩, ⟨678, true, (22339/125000)⟩, ⟨468, true, (89737/500000)⟩, ⟨567, true, (105553/1000000)⟩, ⟨267, true, (1011/10000)⟩, ⟨167, true, (89011/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [57, 77, 25, 2, 93, 14, 90], ⟨127, true, (221917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [58, 78, 26, 3, 40, 35, 31], ⟨137, true, (120729/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [58, 28, 29, 30, 45, 18, 102], ⟨37, true, (385549/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 29, 30, 31, 35, 87, 86], ⟨367, true, (28011/250000)⟩⟩, ⟨.polynomial 59, [0, 9], ⟨35, true, (724447/1000000)⟩⟩, ⟨.polynomial 60, [104, 5, 84], ⟨14, true, (180397/500000)⟩⟩, ⟨.polynomial 61, [101, 12, 2], ⟨237, true, (9567/31250)⟩⟩, ⟨.polynomial 62, [99, 96, 11], ⟨248, true, (182737/500000)⟩⟩]
def state43 : List Endpoint := [⟨248, true, (182737/500000)⟩, ⟨237, true, (9567/31250)⟩, ⟨14, true, (180397/500000)⟩, ⟨35, true, (724447/1000000)⟩, ⟨367, true, (28011/250000)⟩, ⟨37, true, (385549/1000000)⟩, ⟨137, true, (120729/500000)⟩, ⟨127, true, (221917/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨248, true, (182737/500000)⟩, ⟨237, true, (9567/31250)⟩, ⟨14, true, (180397/500000)⟩, ⟨35, true, (724447/1000000)⟩, ⟨37, true, (385549/1000000)⟩, ⟨137, true, (120729/500000)⟩, ⟨127, true, (221917/1000000)⟩, ⟨17, true, (87397/500000)⟩, ⟨579, true, (13213/100000)⟩, ⟨478, true, (87907/500000)⟩, ⟨678, true, (22339/125000)⟩, ⟨567, true, (105553/1000000)⟩, ⟨267, true, (1011/10000)⟩, ⟨167, true, (89011/500000)⟩, ⟨146, true, (427557/1000000)⟩, ⟨179, true, (100103/1000000)⟩, ⟨139, false, (474733/1000000)⟩, ⟨128, true, (451749/1000000)⟩, ⟨58, true, (485069/1000000)⟩, ⟨13, true, (71881/200000)⟩, ⟨379, true, (147269/1000000)⟩, ⟨78, true, (234069/1000000)⟩, ⟨178, true, (158087/1000000)⟩, ⟨157, true, (51679/500000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 22, 23, 24, 26, 31, 34, 36, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [12, 58, 10], ⟨278, true, (93203/250000)⟩⟩, ⟨.polynomial 65, [57, 6, 49], ⟨134, true, (628137/1000000)⟩⟩, ⟨.polynomial 79, [50, 11, 24], ⟨148, true, (426901/1000000)⟩⟩, ⟨.polynomial 67, [26, 14, 16], ⟨156, true, (386933/1000000)⟩⟩, ⟨.polynomial 5, [77, 4, 75, 66, 37], ⟨24, true, (245341/1000000)⟩⟩, ⟨.polynomial 7, [8, 60, 74, 62, 48], ⟨358, true, (63573/500000)⟩⟩, ⟨.polynomial 9, [25, 61, 75, 4, 49], ⟨138, true, (127709/500000)⟩⟩, ⟨.polynomial 10, [11, 62, 76, 63, 50], ⟨378, true, (72089/500000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (72089/500000)⟩, ⟨138, true, (127709/500000)⟩, ⟨358, true, (63573/500000)⟩, ⟨24, true, (245341/1000000)⟩, ⟨156, true, (386933/1000000)⟩, ⟨148, true, (426901/1000000)⟩, ⟨134, true, (628137/1000000)⟩, ⟨278, true, (93203/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 12, [11, 61, 78, 62, 49], ⟨356, true, (5843/31250)⟩⟩, ⟨.polynomial 14, [28, 56, 75, 63, 25], ⟨15, true, (183781/1000000)⟩⟩, ⟨.polynomial 76, [29, 25, 76, 15, 47], ⟨139, true, (159669/1000000)⟩⟩, ⟨.polynomial 15, [15, 71, 78, 12, 56], ⟨357, true, (90251/500000)⟩⟩, ⟨.polynomial 77, [79, 18, 19, 72, 57], ⟨157, true, (25881/250000)⟩⟩, ⟨.polynomial 82, [80, 12, 34, 73, 58], ⟨578, true, (158369/1000000)⟩⟩, ⟨.polynomial 69, [20, 60, 13, 29, 46], ⟨178, true, (79173/500000)⟩⟩, ⟨.polynomial 70, [71, 30, 35, 63, 43], ⟨479, true, (20213/200000)⟩⟩]
def state45 : List Endpoint := [⟨479, true, (20213/200000)⟩, ⟨178, true, (79173/500000)⟩, ⟨578, true, (158369/1000000)⟩, ⟨157, true, (25881/250000)⟩, ⟨357, true, (90251/500000)⟩, ⟨139, true, (159669/1000000)⟩, ⟨15, true, (183781/1000000)⟩, ⟨356, true, (5843/31250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 71, [78, 86, 30, 90, 77, 35, 59], ⟨126, true, (39521/250000)⟩⟩, ⟨.polynomial 80, [14, 21, 10, 85, 72, 24, 48], ⟨78, true, (234791/1000000)⟩⟩, ⟨.polynomial 22, [37, 79, 71, 13, 88, 80, 54], ⟨16, true, (173413/1000000)⟩⟩, ⟨.polynomial 73, [17, 77, 33, 82, 72, 19, 52], ⟨346, true, (32123/200000)⟩⟩, ⟨.polynomial 74, [14, 1, 38, 73, 89, 16, 62], ⟨168, true, (8059/40000)⟩⟩, ⟨.polynomial 33, [24, 36, 11, 41, 40, 29, 50], ⟨79, true, (42303/250000)⟩⟩, ⟨.polynomial 34, [25, 68, 16, 0, 91, 30, 60], ⟨379, true, (147339/1000000)⟩⟩, ⟨.polynomial 35, [85, 69, 40, 7, 23, 38, 50], ⟨279, true, (194371/1000000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (194371/1000000)⟩, ⟨379, true, (147339/1000000)⟩, ⟨79, true, (42303/250000)⟩, ⟨168, true, (8059/40000)⟩, ⟨346, true, (32123/200000)⟩, ⟨16, true, (173413/1000000)⟩, ⟨78, true, (234791/1000000)⟩, ⟨126, true, (39521/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [94, 5, 77], ⟨13, true, (359413/1000000)⟩⟩, ⟨.polynomial 81, [92, 7, 11], ⟨58, true, (6077/12500)⟩⟩, ⟨.polynomial 51, [9, 84, 5], ⟨128, true, (452559/1000000)⟩⟩, ⟨.polynomial 53, [15, 4, 35], ⟨359, true, (459971/1000000)⟩⟩, ⟨.polynomial 54, [56, 5, 52], ⟨139, false, (474663/1000000)⟩⟩, ⟨.polynomial 55, [77, 38, 14], ⟨148, true, (10679/25000)⟩⟩, ⟨.polynomial 56, [39, 14, 76], ⟨489, true, (369879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 19, 98, 35, 97, 20, 78], ⟨179, true, (100133/1000000)⟩⟩]
def state47 : List Endpoint := [⟨179, true, (100133/1000000)⟩, ⟨489, true, (369879/1000000)⟩, ⟨148, true, (10679/25000)⟩, ⟨139, false, (474663/1000000)⟩, ⟨359, true, (459971/1000000)⟩, ⟨128, true, (452559/1000000)⟩, ⟨58, true, (6077/12500)⟩, ⟨13, true, (359413/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 84, 97, 102, 34, 30, 2], ⟨146, true, (106999/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [73, 85, 98, 103, 40, 38, 18], ⟨167, true, (35679/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [73, 82, 41, 102, 106, 95, 17], ⟨267, true, (25279/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 15, 96, 99, 95, 23, 86], ⟨567, true, (13197/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [71, 89, 19, 100, 36, 91, 6], ⟨468, true, (449/2500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 90, 20, 101, 36, 29, 22], ⟨678, true, (178839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [72, 46, 14, 98, 38, 88, 7], ⟨478, true, (43987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 87, 44, 95, 11, 88, 86], ⟨579, true, (33041/250000)⟩⟩]
def state48 : List Endpoint := [⟨579, true, (33041/250000)⟩, ⟨478, true, (43987/250000)⟩, ⟨678, true, (178839/1000000)⟩, ⟨468, true, (449/2500)⟩, ⟨567, true, (13197/125000)⟩, ⟨267, true, (25279/250000)⟩, ⟨167, true, (35679/200000)⟩, ⟨146, true, (106999/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨579, true, (33041/250000)⟩, ⟨478, true, (43987/250000)⟩, ⟨678, true, (178839/1000000)⟩, ⟨468, true, (449/2500)⟩, ⟨567, true, (13197/125000)⟩, ⟨267, true, (25279/250000)⟩, ⟨167, true, (35679/200000)⟩, ⟨146, true, (106999/250000)⟩, ⟨179, true, (100133/1000000)⟩, ⟨139, false, (474663/1000000)⟩, ⟨128, true, (452559/1000000)⟩, ⟨58, true, (6077/12500)⟩, ⟨13, true, (359413/1000000)⟩, ⟨379, true, (147339/1000000)⟩, ⟨78, true, (234791/1000000)⟩, ⟨479, true, (20213/200000)⟩, ⟨178, true, (79173/500000)⟩, ⟨578, true, (158369/1000000)⟩, ⟨157, true, (25881/250000)⟩, ⟨139, true, (159669/1000000)⟩, ⟨356, true, (5843/31250)⟩, ⟨138, true, (127709/500000)⟩, ⟨134, true, (628137/1000000)⟩, ⟨14, true, (180397/500000)⟩, ⟨35, true, (724447/1000000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 22, 24, 25, 26, 27, 29, 31, 33, 38, 42, 43, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [31, 15, 13, 57, 12, 23, 67], ⟨17, true, (87447/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [28, 48, 16, 2, 64, 11, 61], ⟨127, true, (222091/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [29, 49, 17, 3, 24, 23, 21], ⟨137, true, (241831/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 19, 20, 21, 27, 15, 73], ⟨37, true, (77153/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 20, 21, 22, 24, 58, 57], ⟨367, true, (112079/1000000)⟩⟩, ⟨.polynomial 59, [0, 9], ⟨35, true, (144901/200000)⟩⟩, ⟨.polynomial 60, [75, 5, 55], ⟨14, true, (180447/500000)⟩⟩, ⟨.polynomial 61, [72, 12, 2], ⟨237, true, (61239/200000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (61239/200000)⟩, ⟨14, true, (180447/500000)⟩, ⟨35, true, (144901/200000)⟩, ⟨367, true, (112079/1000000)⟩, ⟨37, true, (77153/200000)⟩, ⟨137, true, (241831/1000000)⟩, ⟨127, true, (222091/1000000)⟩, ⟨17, true, (87447/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 62, [70, 67, 11], ⟨248, true, (457/1250)⟩⟩, ⟨.polynomial 64, [14, 68, 11], ⟨278, true, (74591/200000)⟩⟩, ⟨.polynomial 65, [67, 7, 59], ⟨134, true, (62851/100000)⟩⟩, ⟨.polynomial 79, [60, 12, 27], ⟨148, true, (213647/500000)⟩⟩, ⟨.polynomial 67, [30, 16, 18], ⟨156, true, (77499/200000)⟩⟩, ⟨.polynomial 5, [87, 4, 85, 76, 47], ⟨24, true, (49071/200000)⟩⟩, ⟨.polynomial 7, [8, 70, 84, 72, 58], ⟨358, true, (7947/62500)⟩⟩, ⟨.polynomial 9, [27, 71, 85, 4, 59], ⟨138, true, (127773/500000)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (127773/500000)⟩, ⟨358, true, (7947/62500)⟩, ⟨24, true, (49071/200000)⟩, ⟨156, true, (77499/200000)⟩, ⟨148, true, (213647/500000)⟩, ⟨134, true, (62851/100000)⟩, ⟨278, true, (74591/200000)⟩, ⟨248, true, (457/1250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 10, [12, 72, 86, 73, 60], ⟨378, true, (144203/1000000)⟩⟩, ⟨.polynomial 12, [11, 71, 88, 72, 59], ⟨356, true, (23373/125000)⟩⟩, ⟨.polynomial 14, [30, 66, 85, 73, 27], ⟨15, true, (18381/100000)⟩⟩, ⟨.polynomial 76, [31, 27, 86, 16, 57], ⟨139, true, (31959/200000)⟩⟩, ⟨.polynomial 15, [16, 81, 88, 12, 66], ⟨357, true, (180571/1000000)⟩⟩, ⟨.polynomial 77, [89, 19, 20, 82, 67], ⟨157, true, (25899/250000)⟩⟩, ⟨.polynomial 82, [90, 12, 36, 83, 68], ⟨578, true, (31719/200000)⟩⟩, ⟨.polynomial 69, [21, 70, 13, 31, 56], ⟨178, true, (7923/50000)⟩⟩]
def state51 : List Endpoint := [⟨178, true, (7923/50000)⟩, ⟨578, true, (31719/200000)⟩, ⟨157, true, (25899/250000)⟩, ⟨357, true, (180571/1000000)⟩, ⟨139, true, (31959/200000)⟩, ⟨15, true, (18381/100000)⟩, ⟨356, true, (23373/125000)⟩, ⟨378, true, (144203/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 70, [81, 32, 37, 73, 53], ⟨479, true, (101101/1000000)⟩⟩, ⟨.polynomial 71, [88, 96, 32, 100, 87, 37, 69], ⟨126, true, (31627/200000)⟩⟩, ⟨.polynomial 80, [14, 22, 10, 95, 82, 25, 58], ⟨78, true, (47019/200000)⟩⟩, ⟨.polynomial 22, [39, 89, 81, 13, 98, 90, 64], ⟨16, true, (21677/125000)⟩⟩, ⟨.polynomial 73, [17, 87, 35, 92, 82, 19, 62], ⟨346, true, (160721/1000000)⟩⟩, ⟨.polynomial 74, [14, 1, 40, 83, 99, 16, 72], ⟨168, true, (201773/1000000)⟩⟩, ⟨.polynomial 33, [24, 38, 11, 43, 42, 30, 60], ⟨79, true, (84639/500000)⟩⟩, ⟨.polynomial 34, [25, 78, 16, 0, 101, 31, 70], ⟨379, true, (18421/125000)⟩⟩]
def state52 : List Endpoint := [⟨379, true, (18421/125000)⟩, ⟨79, true, (84639/500000)⟩, ⟨168, true, (201773/1000000)⟩, ⟨346, true, (160721/1000000)⟩, ⟨16, true, (21677/125000)⟩, ⟨78, true, (47019/200000)⟩, ⟨126, true, (31627/200000)⟩, ⟨479, true, (101101/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 35, [95, 79, 42, 7, 23, 40, 60], ⟨279, true, (194543/1000000)⟩⟩, ⟨.polynomial 40, [104, 5, 87], ⟨13, true, (44927/125000)⟩⟩, ⟨.polynomial 81, [102, 7, 11], ⟨58, true, (48669/100000)⟩⟩, ⟨.polynomial 51, [9, 94, 5], ⟨128, true, (113227/250000)⟩⟩, ⟨.polynomial 53, [15, 4, 36], ⟨359, true, (460103/1000000)⟩⟩, ⟨.polynomial 54, [66, 5, 62], ⟨139, false, (237317/500000)⟩⟩, ⟨.polynomial 55, [87, 39, 14], ⟨148, true, (26713/62500)⟩⟩, ⟨.polynomial 56, [40, 14, 86], ⟨489, true, (370049/1000000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (370049/1000000)⟩, ⟨148, true, (26713/62500)⟩, ⟨139, false, (237317/500000)⟩, ⟨359, true, (460103/1000000)⟩, ⟨128, true, (113227/250000)⟩, ⟨58, true, (48669/100000)⟩, ⟨13, true, (44927/125000)⟩, ⟨279, true, (194543/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨489, true, (370049/1000000)⟩, ⟨148, true, (26713/62500)⟩, ⟨139, false, (237317/500000)⟩, ⟨359, true, (460103/1000000)⟩, ⟨128, true, (113227/250000)⟩, ⟨58, true, (48669/100000)⟩, ⟨13, true, (44927/125000)⟩, ⟨279, true, (194543/1000000)⟩, ⟨379, true, (18421/125000)⟩, ⟨346, true, (160721/1000000)⟩, ⟨78, true, (47019/200000)⟩, ⟨126, true, (31627/200000)⟩, ⟨479, true, (101101/1000000)⟩, ⟨178, true, (7923/50000)⟩, ⟨578, true, (31719/200000)⟩, ⟨157, true, (25899/250000)⟩, ⟨357, true, (180571/1000000)⟩, ⟨139, true, (31959/200000)⟩, ⟨356, true, (23373/125000)⟩, ⟨378, true, (144203/1000000)⟩, ⟨138, true, (127773/500000)⟩, ⟨134, true, (62851/100000)⟩, ⟨278, true, (74591/200000)⟩, ⟨248, true, (457/1250)⟩, ⟨14, true, (180447/500000)⟩, ⟨35, true, (144901/200000)⟩, ⟨37, true, (77153/200000)⟩, ⟨137, true, (241831/1000000)⟩, ⟨17, true, (87447/500000)⟩, ⟨579, true, (33041/250000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨349, false, (405287379527/500000000000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨38, false, (230904535953/500000000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 29, 30, 31, 33, 34, 36, 37, 39, 40, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 16, 73, 26, 72, 17, 53], ⟨179, true, (100147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [47, 59, 72, 77, 25, 22, 2], ⟨146, true, (428181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 60, 73, 78, 30, 29, 15], ⟨167, true, (89279/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 57, 31, 77, 81, 70, 14], ⟨267, true, (50561/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 13, 71, 74, 70, 20, 61], ⟨567, true, (52793/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 64, 16, 75, 28, 66, 6], ⟨468, true, (179653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [47, 65, 17, 76, 28, 25, 19], ⟨678, true, (178893/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [47, 36, 14, 73, 30, 63, 7], ⟨478, true, (44001/250000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (44001/250000)⟩, ⟨678, true, (178893/1000000)⟩, ⟨468, true, (179653/1000000)⟩, ⟨567, true, (52793/500000)⟩, ⟨267, true, (50561/500000)⟩, ⟨167, true, (89279/500000)⟩, ⟨146, true, (428181/1000000)⟩, ⟨179, true, (100147/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 62, 35, 70, 11, 63, 61], ⟨579, true, (66089/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [45, 21, 17, 71, 15, 33, 81], ⟨17, true, (87467/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [42, 62, 22, 2, 78, 14, 75], ⟨127, true, (44433/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [43, 63, 23, 3, 32, 31, 28], ⟨137, true, (120999/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 25, 26, 27, 37, 18, 87], ⟨37, true, (192933/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 26, 27, 28, 31, 72, 71], ⟨367, true, (56047/500000)⟩⟩, ⟨.polynomial 59, [0, 9], ⟨35, true, (72453/100000)⟩⟩, ⟨.polynomial 61, [85, 11, 1], ⟨237, true, (38277/125000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (38277/125000)⟩, ⟨35, true, (72453/100000)⟩, ⟨367, true, (56047/500000)⟩, ⟨37, true, (192933/500000)⟩, ⟨137, true, (120999/500000)⟩, ⟨127, true, (44433/200000)⟩, ⟨17, true, (87467/500000)⟩, ⟨579, true, (66089/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [83, 80, 10], ⟨248, true, (365653/1000000)⟩⟩, ⟨.polynomial 64, [13, 81, 10], ⟨278, true, (74603/200000)⟩⟩, ⟨.polynomial 65, [80, 6, 72], ⟨134, true, (628677/1000000)⟩⟩, ⟨.polynomial 67, [34, 14, 16], ⟨156, true, (19387/50000)⟩⟩, ⟨.polynomial 5, [99, 3, 97, 88, 59], ⟨24, true, (245361/1000000)⟩⟩, ⟨.polynomial 7, [6, 82, 96, 84, 70], ⟨358, true, (25431/200000)⟩⟩, ⟨.polynomial 9, [28, 83, 97, 3, 71], ⟨138, true, (63901/250000)⟩⟩, ⟨.polynomial 10, [10, 84, 98, 85, 72], ⟨378, true, (72107/500000)⟩⟩]
def state56 : List Endpoint := [⟨378, true, (72107/500000)⟩, ⟨138, true, (63901/250000)⟩, ⟨358, true, (25431/200000)⟩, ⟨24, true, (245361/1000000)⟩, ⟨156, true, (19387/50000)⟩, ⟨134, true, (628677/1000000)⟩, ⟨278, true, (74603/200000)⟩, ⟨248, true, (365653/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨378, true, (72107/500000)⟩, ⟨138, true, (63901/250000)⟩, ⟨358, true, (25431/200000)⟩, ⟨24, true, (245361/1000000)⟩, ⟨156, true, (19387/50000)⟩, ⟨134, true, (628677/1000000)⟩, ⟨278, true, (74603/200000)⟩, ⟨248, true, (365653/1000000)⟩, ⟨237, true, (38277/125000)⟩, ⟨35, true, (72453/100000)⟩, ⟨37, true, (192933/500000)⟩, ⟨137, true, (120999/500000)⟩, ⟨127, true, (44433/200000)⟩, ⟨17, true, (87467/500000)⟩, ⟨579, true, (66089/500000)⟩, ⟨478, true, (44001/250000)⟩, ⟨146, true, (428181/1000000)⟩, ⟨179, true, (100147/1000000)⟩, ⟨139, false, (237317/500000)⟩, ⟨128, true, (113227/250000)⟩, ⟨58, true, (48669/100000)⟩, ⟨13, true, (44927/125000)⟩, ⟨379, true, (18421/125000)⟩, ⟨78, true, (47019/200000)⟩, ⟨179, false, (195603337783/1000000000000)⟩, ⟨158, false, (97491387927/125000000000)⟩, ⟨489, false, (40502555411/62500000000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨134, false, (34856689073/40000000000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨259, false, (372229/500000)⟩, ⟨123, false, (325732758923/500000000000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨14, false, (745763/1000000)⟩, ⟨13, false, (324094430303/500000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 23, 26, 28, 29, 30, 32, 34, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 12, [9, 51, 68, 52, 39], ⟨356, true, (46747/250000)⟩⟩, ⟨.polynomial 14, [22, 46, 65, 53, 19], ⟨15, true, (183821/1000000)⟩⟩, ⟨.polynomial 76, [23, 19, 66, 13, 38], ⟨139, true, (39963/250000)⟩⟩, ⟨.polynomial 15, [13, 61, 68, 11, 46], ⟨357, true, (180603/1000000)⟩⟩, ⟨.polynomial 77, [69, 16, 17, 62, 47], ⟨157, true, (829/8000)⟩⟩, ⟨.polynomial 82, [70, 11, 28, 63, 48], ⟨578, true, (15869/100000)⟩⟩, ⟨.polynomial 69, [18, 50, 12, 23, 37], ⟨178, true, (15851/100000)⟩⟩, ⟨.polynomial 70, [61, 24, 29, 53, 35], ⟨479, true, (101117/1000000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (101117/1000000)⟩, ⟨178, true, (15851/100000)⟩, ⟨578, true, (15869/100000)⟩, ⟨157, true, (829/8000)⟩, ⟨357, true, (180603/1000000)⟩, ⟨139, true, (39963/250000)⟩, ⟨15, true, (183821/1000000)⟩, ⟨356, true, (46747/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 71, [68, 76, 24, 80, 67, 29, 49], ⟨126, true, (158157/1000000)⟩⟩, ⟨.polynomial 22, [30, 68, 60, 12, 77, 69, 44], ⟨16, true, (173417/1000000)⟩⟩, ⟨.polynomial 73, [15, 66, 26, 71, 61, 17, 42], ⟨346, true, (160767/1000000)⟩⟩, ⟨.polynomial 74, [13, 1, 31, 62, 78, 15, 51], ⟨168, true, (201909/1000000)⟩⟩, ⟨.polynomial 33, [21, 29, 10, 34, 33, 26, 41], ⟨79, true, (169307/1000000)⟩⟩, ⟨.polynomial 34, [22, 57, 15, 0, 80, 27, 50], ⟨379, true, (7369/50000)⟩⟩, ⟨.polynomial 35, [74, 58, 33, 6, 21, 31, 41], ⟨279, true, (194617/1000000)⟩⟩, ⟨.polynomial 40, [83, 5, 66], ⟨13, true, (359417/1000000)⟩⟩]
def state58 : List Endpoint := [⟨13, true, (359417/1000000)⟩, ⟨279, true, (194617/1000000)⟩, ⟨379, true, (7369/50000)⟩, ⟨79, true, (169307/1000000)⟩, ⟨168, true, (201909/1000000)⟩, ⟨346, true, (160767/1000000)⟩, ⟨16, true, (173417/1000000)⟩, ⟨126, true, (158157/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [7, 72, 4], ⟨128, true, (226533/500000)⟩⟩, ⟨.polynomial 53, [13, 3, 31], ⟨359, true, (460161/1000000)⟩⟩, ⟨.polynomial 54, [46, 4, 42], ⟨139, false, (237311/500000)⟩⟩, ⟨.polynomial 55, [65, 34, 12], ⟨148, true, (213757/500000)⟩⟩, ⟨.polynomial 56, [35, 12, 64], ⟨489, true, (370121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 17, 86, 31, 85, 18, 66], ⟨179, true, (100153/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 68, 35, 88, 92, 81, 13], ⟨267, true, (809/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 12, 82, 85, 81, 19, 72], ⟨567, true, (105591/1000000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (105591/1000000)⟩, ⟨267, true, (809/8000)⟩, ⟨179, true, (100153/1000000)⟩, ⟨489, true, (370121/1000000)⟩, ⟨148, true, (213757/500000)⟩, ⟨139, false, (237311/500000)⟩, ⟨359, true, (460161/1000000)⟩, ⟨128, true, (226533/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [58, 75, 15, 86, 31, 77, 4], ⟨468, true, (44919/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 76, 16, 87, 31, 25, 18], ⟨678, true, (178917/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [59, 40, 11, 84, 33, 74, 5], ⟨478, true, (44007/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 73, 38, 81, 9, 74, 72], ⟨579, true, (16523/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [54, 72, 20, 1, 88, 11, 85], ⟨127, true, (222199/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [55, 73, 21, 2, 34, 30, 26], ⟨137, true, (242073/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [55, 23, 24, 25, 39, 14, 97], ⟨37, true, (385909/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 24, 25, 26, 30, 82, 81], ⟨367, true, (112101/1000000)⟩⟩]
def state60 : List Endpoint := [⟨367, true, (112101/1000000)⟩, ⟨37, true, (385909/1000000)⟩, ⟨137, true, (242073/1000000)⟩, ⟨127, true, (222199/1000000)⟩, ⟨579, true, (16523/125000)⟩, ⟨478, true, (44007/250000)⟩, ⟨678, true, (178917/1000000)⟩, ⟨468, true, (44919/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨367, true, (112101/1000000)⟩, ⟨37, true, (385909/1000000)⟩, ⟨137, true, (242073/1000000)⟩, ⟨127, true, (222199/1000000)⟩, ⟨579, true, (16523/125000)⟩, ⟨478, true, (44007/250000)⟩, ⟨678, true, (178917/1000000)⟩, ⟨468, true, (44919/250000)⟩, ⟨567, true, (105591/1000000)⟩, ⟨267, true, (809/8000)⟩, ⟨179, true, (100153/1000000)⟩, ⟨139, false, (237311/500000)⟩, ⟨128, true, (226533/500000)⟩, ⟨13, true, (359417/1000000)⟩, ⟨379, true, (7369/50000)⟩, ⟨148, false, (3555235847/5000000000)⟩, ⟨137, false, (426398187197/1000000000000)⟩, ⟨135, false, (434581/500000)⟩, ⟨279, false, (366019/1000000)⟩, ⟨128, false, (1607205367/1953125000)⟩, ⟨234, false, (161763651049/250000000000)⟩, ⟨17, false, (365963056649/1000000000000)⟩, ⟨58, false, (106685918383/125000000000)⟩, ⟨35, false, (434581/500000)⟩, ⟨34, false, (81699231007/100000000000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨27, false, (356380435221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115747267031/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7341993873/25000000000)⟩, ⟨345, true, (65419/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30089562017/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 18, 59, 60, 61, 63, 64, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [0, 8], ⟨35, true, (362271/500000)⟩⟩, ⟨.polynomial 61, [40, 10, 1], ⟨237, true, (153113/500000)⟩⟩, ⟨.polynomial 62, [39, 37, 9], ⟨248, true, (91419/250000)⟩⟩, ⟨.polynomial 64, [12, 38, 9], ⟨278, true, (186521/500000)⟩⟩, ⟨.polynomial 5, [51, 1, 49, 42, 23], ⟨24, true, (61341/250000)⟩⟩, ⟨.polynomial 7, [4, 37, 48, 39, 29], ⟨358, true, (31789/250000)⟩⟩, ⟨.polynomial 14, [19, 34, 47, 37, 17], ⟨15, true, (91913/500000)⟩⟩, ⟨.polynomial 76, [20, 17, 48, 9, 28], ⟨139, true, (79939/500000)⟩⟩]
def state61 : List Endpoint := [⟨139, true, (79939/500000)⟩, ⟨15, true, (91913/500000)⟩, ⟨358, true, (31789/250000)⟩, ⟨24, true, (61341/250000)⟩, ⟨278, true, (186521/500000)⟩, ⟨248, true, (91419/250000)⟩, ⟨237, true, (153113/500000)⟩, ⟨35, true, (362271/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 15, [9, 44, 50, 6, 34], ⟨357, true, (180617/1000000)⟩⟩, ⟨.polynomial 69, [12, 36, 5, 19, 27], ⟨178, true, (39633/250000)⟩⟩, ⟨.polynomial 70, [43, 20, 24, 39, 26], ⟨479, true, (25281/250000)⟩⟩, ⟨.polynomial 22, [24, 48, 41, 6, 55, 49, 31], ⟨16, true, (86709/500000)⟩⟩, ⟨.polynomial 33, [11, 22, 5, 26, 25, 16, 29], ⟨79, true, (169319/1000000)⟩⟩, ⟨.polynomial 34, [12, 40, 7, 0, 56, 17, 35], ⟨379, true, (29477/200000)⟩⟩, ⟨.polynomial 35, [52, 41, 26, 3, 11, 24, 29], ⟨279, true, (3893/20000)⟩⟩, ⟨.polynomial 40, [59, 3, 45], ⟨13, true, (179709/500000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (179709/500000)⟩, ⟨279, true, (3893/20000)⟩, ⟨379, true, (29477/200000)⟩, ⟨79, true, (169319/1000000)⟩, ⟨16, true, (86709/500000)⟩, ⟨479, true, (25281/250000)⟩, ⟨178, true, (39633/250000)⟩, ⟨357, true, (180617/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨13, true, (179709/500000)⟩, ⟨279, true, (3893/20000)⟩, ⟨379, true, (29477/200000)⟩, ⟨79, true, (169319/1000000)⟩, ⟨178, true, (39633/250000)⟩, ⟨357, true, (180617/1000000)⟩, ⟨139, true, (79939/500000)⟩, ⟨248, true, (91419/250000)⟩, ⟨37, true, (385909/1000000)⟩, ⟨478, true, (44007/250000)⟩, ⟨35, false, (434581/500000)⟩, ⟨28, false, (3661655223/7812500000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 6, 7, 8, 13, 17, 21, 39, 41, 43, 44, 45, 46, 48, 51, 53, 56, 57, 58, 59, 60, 61, 62, 63] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 55, [14, 9, 4], ⟨148, true, (10689/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [12, 18, 20, 26, 4, 2, 13], ⟨679, true, (128313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [12, 7, 23, 10, 22, 8, 15], ⟨179, true, (20031/200000)⟩⟩]
def state63 : List Endpoint := [⟨179, true, (20031/200000)⟩, ⟨679, true, (128313/1000000)⟩, ⟨148, true, (10689/25000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-179709/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-91419/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-10689/25000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-20031/200000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-3893/20000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-128313/1000000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-29477/200000),[])]
def factor18 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor24 : Polynomial := [((672777257569/875087000000),[]), (-1,[6]), (-1,[7])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (179709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((179709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨248, true, (91419/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((91419/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (10689/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((10689/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨179, true, (20031/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((20031/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (3893/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((3893/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (128313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((128313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := hb (⟨379, true, (29477/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((29477/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hh : h ≤ ((875087/1000000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,Stage0.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((875087/1000000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,Stage0.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((84523/500000),(459431/1000000)), ((66009/500000),(396729/1000000)), ((620503/1000000),(867087/1000000)), ((589017/1000000),(867087/1000000)), ((589017/1000000),(867087/1000000)), ((312543/500000),(873491/1000000)), ((391977/1000000),(305067/500000)), ((76349/500000),(35931/100000)), ((350687/1000000),(490723/1000000)), ((121517/200000),(752581/1000000)), ((800941/1000000),1), ((41937/250000),(438123/1000000)), ((66009/500000),(141943/500000)), ((816453/1000000),1)]

def box0 : Box := [((72439/500000),(92313/200000)), ((398/3125),(21519/50000)), ((619371/1000000),(13572/15625)), ((116081/200000),(434581/500000)), ((71617/125000),(434581/500000)), ((623593/1000000),(875087/1000000)), ((374237/1000000),(314137/500000)), ((4433/31250),(186183/500000)), ((160879/500000),(490723/1000000)), ((73429/125000),(381051/500000)), ((99469/125000),1), ((2017/12500),(450117/1000000)), ((398/3125),(150601/500000)), ((796329/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(72439/500000)⟩, ⟨1,1,true,(398/3125)⟩, ⟨2,11,true,(2017/12500)⟩, ⟨3,0,false,(92313/200000)⟩, ⟨4,12,true,(398/3125)⟩, ⟨5,3,true,(116081/200000)⟩, ⟨5,11,false,(450117/1000000)⟩, ⟨6,2,false,(13572/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((72439/500000),(92313/200000)), ((398/3125),(21519/50000)), ((619371/1000000),(13572/15625)), ((116081/200000),(434581/500000)), ((71617/125000),(434581/500000)), ((623593/1000000),(87463/100000)), ((374237/1000000),(621399/1000000)), ((4433/31250),(186183/500000)), ((336849/1000000),(490723/1000000)), ((73429/125000),(23763/31250)), ((398517/500000),1), ((2017/12500),(88561/200000)), ((398/3125),(150601/500000)), ((402747/500000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(398517/500000)⟩, ⟨7,11,false,(88561/200000)⟩, ⟨8,5,false,(87463/100000)⟩, ⟨9,6,false,(621399/1000000)⟩, ⟨10,13,true,(402747/500000)⟩, ⟨11,8,true,(32201/100000)⟩, ⟨12,8,true,(336849/1000000)⟩, ⟨13,9,false,(23763/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((72439/500000),(92313/200000)), ((398/3125),(414499/1000000)), ((619371/1000000),(13572/15625)), ((116081/200000),(434581/500000)), ((71617/125000),(13572/15625)), ((623593/1000000),(87463/100000)), ((383253/1000000),(621399/1000000)), ((1483/10000),(72309/200000)), ((337869/1000000),(490723/1000000)), ((297431/500000),(23763/31250)), ((398517/500000),1), ((2017/12500),(88561/200000)), ((398/3125),(72319/250000)), ((402747/500000),1)]
def cutGroup2 : List Cut := [⟨14,7,true,(1483/10000)⟩, ⟨15,7,false,(72309/200000)⟩, ⟨16,1,false,(414499/1000000)⟩, ⟨16,6,true,(383253/1000000)⟩, ⟨17,8,true,(337869/1000000)⟩, ⟨17,12,false,(72319/250000)⟩, ⟨18,9,true,(297431/500000)⟩, ⟨19,4,false,(13572/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((72439/500000),(92313/200000)), ((3983/31250),(414499/1000000)), ((619761/1000000),(13572/15625)), ((116081/200000),(13572/15625)), ((116081/200000),(13572/15625)), ((623991/1000000),(109317/125000)), ((383253/1000000),(19391/31250)), ((1483/10000),(72309/200000)), ((337869/1000000),(490723/1000000)), ((297431/500000),(23763/31250)), ((398517/500000),1), ((2017/12500),(88561/200000)), ((3983/31250),(72319/250000)), ((402747/500000),1)]
def cutGroup3 : List Cut := [⟨20,5,false,(109317/125000)⟩, ⟨21,12,true,(3983/31250)⟩, ⟨22,1,true,(3983/31250)⟩, ⟨23,2,true,(619761/1000000)⟩, ⟨23,5,true,(623991/1000000)⟩, ⟨24,6,false,(19391/31250)⟩, ⟨25,3,false,(13572/15625)⟩, ⟨25,4,true,(116081/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((40759/250000),(1843/4000)), ((130709/1000000),(414499/1000000)), ((619761/1000000),(17349/20000)), ((587651/1000000),(13572/15625)), ((116081/200000),(13572/15625)), ((623991/1000000),(109317/125000)), ((383253/1000000),(19391/31250)), ((1483/10000),(72309/200000)), ((337869/1000000),(490723/1000000)), ((297431/500000),(23763/31250)), ((79993/100000),1), ((166991/1000000),(88561/200000)), ((130709/1000000),(72319/250000)), ((402747/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(40759/250000)⟩, ⟨1,1,true,(130709/1000000)⟩, ⟨2,11,true,(166991/1000000)⟩, ⟨3,0,false,(1843/4000)⟩, ⟨4,12,true,(130709/1000000)⟩, ⟨5,3,true,(587651/1000000)⟩, ⟨6,2,false,(17349/20000)⟩, ⟨6,10,true,(79993/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((40759/250000),(1843/4000)), ((130709/1000000),(414499/1000000)), ((619761/1000000),(17349/20000)), ((587651/1000000),(13572/15625)), ((116081/200000),(13572/15625)), ((623991/1000000),(873967/1000000)), ((383253/1000000),(122769/200000)), ((75807/500000),(72131/200000)), ((171801/500000),(490723/1000000)), ((297431/500000),(151289/200000)), ((79993/100000),1), ((166991/1000000),(88447/200000)), ((130709/1000000),(72319/250000)), ((202729/250000),1)]
def cutGroup5 : List Cut := [⟨7,11,false,(88447/200000)⟩, ⟨8,5,false,(873967/1000000)⟩, ⟨9,6,false,(122769/200000)⟩, ⟨10,13,true,(202729/250000)⟩, ⟨12,8,true,(171801/500000)⟩, ⟨13,9,false,(151289/200000)⟩, ⟨14,7,true,(75807/500000)⟩, ⟨15,7,false,(72131/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((40759/250000),(1843/4000)), ((130709/1000000),(201241/500000)), ((619761/1000000),(17349/20000)), ((587651/1000000),(13572/15625)), ((116081/200000),(17349/20000)), ((623991/1000000),(873769/1000000)), ((38951/100000),(122769/200000)), ((75807/500000),(72131/200000)), ((34531/100000),(490723/1000000)), ((603477/1000000),(151289/200000)), ((79993/100000),1), ((166991/1000000),(88447/200000)), ((2617/20000),(286593/1000000)), ((202729/250000),1)]
def cutGroup6 : List Cut := [⟨16,1,false,(201241/500000)⟩, ⟨16,6,true,(38951/100000)⟩, ⟨17,8,true,(34531/100000)⟩, ⟨17,12,false,(286593/1000000)⟩, ⟨18,9,true,(603477/1000000)⟩, ⟨19,4,false,(17349/20000)⟩, ⟨20,5,false,(873769/1000000)⟩, ⟨21,12,true,(2617/20000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((84523/500000),(1843/4000)), ((65983/500000),(201241/500000)), ((124061/200000),(17349/20000)), ((587651/1000000),(17349/20000)), ((587651/1000000),(17349/20000)), ((78103/125000),(873769/1000000)), ((38951/100000),(122769/200000)), ((75807/500000),(72131/200000)), ((34531/100000),(490723/1000000)), ((603477/1000000),(151289/200000)), ((79993/100000),1), ((41937/250000),(88447/200000)), ((2617/20000),(286593/1000000)), ((202729/250000),1)]
def cutGroup7 : List Cut := [⟨22,1,true,(2617/20000)⟩, ⟨23,2,true,(124061/200000)⟩, ⟨23,5,true,(78103/125000)⟩, ⟨25,3,false,(17349/20000)⟩, ⟨25,4,true,(587651/1000000)⟩, ⟨0,0,true,(84523/500000)⟩, ⟨1,1,true,(65983/500000)⟩, ⟨2,11,true,(41937/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((84523/500000),(459431/1000000)), ((65983/500000),(201241/500000)), ((124061/200000),(867087/1000000)), ((589017/1000000),(17349/20000)), ((587651/1000000),(17349/20000)), ((78103/125000),(873553/1000000)), ((38951/100000),(305067/500000)), ((75807/500000),(72131/200000)), ((34531/100000),(490723/1000000)), ((603477/1000000),(151289/200000)), ((800941/1000000),1), ((41937/250000),(110287/250000)), ((65983/500000),(286593/1000000)), ((202729/250000),1)]
def cutGroup8 : List Cut := [⟨3,0,false,(459431/1000000)⟩, ⟨4,12,true,(65983/500000)⟩, ⟨5,3,true,(589017/1000000)⟩, ⟨6,2,false,(867087/1000000)⟩, ⟨6,10,true,(800941/1000000)⟩, ⟨7,11,false,(110287/250000)⟩, ⟨8,5,false,(873553/1000000)⟩, ⟨9,6,false,(305067/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((84523/500000),(459431/1000000)), ((65983/500000),(396729/1000000)), ((124061/200000),(867087/1000000)), ((589017/1000000),(17349/20000)), ((587651/1000000),(17349/20000)), ((78103/125000),(873553/1000000)), ((391977/1000000),(305067/500000)), ((76349/500000),(35931/100000)), ((350687/1000000),(490723/1000000)), ((603477/1000000),(752581/1000000)), ((800941/1000000),1), ((41937/250000),(110287/250000)), ((65983/500000),(286593/1000000)), ((816453/1000000),1)]
def cutGroup9 : List Cut := [⟨10,13,true,(816453/1000000)⟩, ⟨12,8,true,(34821/100000)⟩, ⟨13,9,false,(752581/1000000)⟩, ⟨14,7,true,(76349/500000)⟩, ⟨15,7,false,(35931/100000)⟩, ⟨16,1,false,(396729/1000000)⟩, ⟨16,6,true,(391977/1000000)⟩, ⟨17,8,true,(350687/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((84523/500000),(459431/1000000)), ((66009/500000),(396729/1000000)), ((620503/1000000),(867087/1000000)), ((589017/1000000),(17349/20000)), ((587651/1000000),(867087/1000000)), ((78103/125000),(873491/1000000)), ((391977/1000000),(305067/500000)), ((76349/500000),(35931/100000)), ((350687/1000000),(490723/1000000)), ((121517/200000),(752581/1000000)), ((800941/1000000),1), ((41937/250000),(438123/1000000)), ((66009/500000),(141943/500000)), ((816453/1000000),1)]
def cutGroup10 : List Cut := [⟨17,12,false,(141943/500000)⟩, ⟨18,9,true,(121517/200000)⟩, ⟨18,11,false,(438123/1000000)⟩, ⟨19,4,false,(867087/1000000)⟩, ⟨20,5,false,(873491/1000000)⟩, ⟨21,12,true,(66009/500000)⟩, ⟨22,1,true,(66009/500000)⟩, ⟨23,2,true,(620503/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,5,true,(312543/500000)⟩, ⟨25,3,false,(867087/1000000)⟩, ⟨25,4,true,(589017/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-253046480559/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9572636667/62500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12613505151/100000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-20990896607/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-43268880227/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-200829316843/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-102206107379/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-121884538377/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-126582981087/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6535671019/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-88330342689/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-53831580997/500000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((16541642019/250000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4362772791/1000000000000))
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

def seeds : List Endpoint := [⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨579, false, (57690420327/200000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨157, false, (292644511829/1000000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨379, false, (52333051889/200000000000)⟩, ⟨139, false, (251268109857/500000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨249, false, (433991/500000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨124, false, (109080694591/125000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨79, false, (8746829951/25000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨15, false, (122163020343/200000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨37, false, (588930372803/1000000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨28, false, (57077245057/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨25, false, (306413023149/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (30350424717/100000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32570266217/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (305131/1000000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨134, true, (593811038997/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨289, true, (872373219/2500000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (79804439631/250000000000)⟩, ⟨127, true, (200829316843/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279504431547/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (43268880227/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (144383298623/500000000000)⟩, ⟨69, true, (9572636667/62500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (86446391803/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (429639265413/1000000000000)⟩, ⟨29, true, (53893246077/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (7323579769/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (47236802927/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((47236802927/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (636158427799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((636158427799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,9) false (57690420327/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((57690420327/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (385732917203/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((385732917203/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,7) true (292644511829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((292644511829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (126694238553/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((126694238553/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (175153443459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((175153443459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (52333051889/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((52333051889/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (251268109857/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((251268109857/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (417293334243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((417293334243/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867087/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867087/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (160611198639/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((160611198639/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (217379324697/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((217379324697/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (71741/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((71741/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51000911711/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51000911711/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (735069/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((735069/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (197830332937/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((197830332937/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (433991/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((433991/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (303506831949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((303506831949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109080694591/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109080694591/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (642076155879/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((642076155879/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (637368774003/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((637368774003/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (8746829951/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((8746829951/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (69137472747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((69137472747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (416039739463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((416039739463/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (122163020343/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((122163020343/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (140889/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((140889/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (111552330519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((111552330519/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (588930372803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((588930372803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (122163020343/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((122163020343/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867087/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867087/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (101613027259/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((101613027259/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (57077245057/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((57077245057/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (341754464963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((341754464963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (306413023149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((306413023149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (30350424717/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-30350424717/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32570266217/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32570266217/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (305131/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-305131/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (296500131187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-296500131187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (302440739293/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-302440739293/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (593811038997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-593811038997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132913/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132913/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (872373219/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-872373219/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (79804439631/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-79804439631/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (200829316843/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-200829316843/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (279504431547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-279504431547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (43268880227/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-43268880227/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (610776381699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-610776381699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (97714846427/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-97714846427/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (144383298623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-144383298623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (9572636667/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9572636667/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (86446391803/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-86446391803/200000000000))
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
    floor_seed hs (0,3,4) true (429639265413/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-429639265413/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (53893246077/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-53893246077/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (7323579769/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-7323579769/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (1,[79]), (-1,[59]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 78, 64], ⟨25, true, (303177/1000000)⟩⟩, ⟨.polynomial 1, [85, 75, 49], ⟨39, true, (169581/500000)⟩⟩, ⟨.polynomial 2, [57, 49, 42], ⟨349, true, (12211/25000)⟩⟩, ⟨.polynomial 3, [95, 69, 92, 72, 17], ⟨24, true, (77/320)⟩⟩, ⟨.polynomial 4, [73, 64, 72, 66, 22], ⟨126, true, (142483/1000000)⟩⟩, ⟨.polynomial 5, [91, 59, 87, 62, 36], ⟨358, true, (62507/500000)⟩⟩, ⟨.polynomial 6, [93, 57, 90, 62, 35], ⟨346, true, (77913/500000)⟩⟩, ⟨.polynomial 7, [92, 61, 89, 63, 38], ⟨138, true, (235723/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (235723/1000000)⟩, ⟨346, true, (77913/500000)⟩, ⟨358, true, (62507/500000)⟩, ⟨126, true, (142483/1000000)⟩, ⟨24, true, (77/320)⟩, ⟨349, true, (12211/25000)⟩, ⟨39, true, (169581/500000)⟩, ⟨25, true, (303177/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 62, 90, 63, 39], ⟨378, true, (3393/25000)⟩⟩, ⟨.polynomial 9, [91, 6, 7, 63, 40], ⟨389, true, (206441/1000000)⟩⟩, ⟨.polynomial 10, [96, 61, 94, 63, 39], ⟨356, true, (12247/62500)⟩⟩, ⟨.polynomial 11, [96, 49, 87, 64, 19], ⟨15, true, (161373/1000000)⟩⟩, ⟨.polynomial 11, [97, 50, 88, 65, 37], ⟨139, true, (66383/500000)⟩⟩, ⟨.polynomial 12, [96, 77, 91, 84, 46], ⟨357, true, (30369/200000)⟩⟩, ⟨.polynomial 13, [69, 49, 5, 54, 21], ⟨478, true, (155729/1000000)⟩⟩, ⟨.polynomial 14, [13, 53, 91, 67, 23], ⟨59, true, (119233/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (119233/1000000)⟩, ⟨478, true, (155729/1000000)⟩, ⟨357, true, (30369/200000)⟩, ⟨139, true, (66383/500000)⟩, ⟨15, true, (161373/1000000)⟩, ⟨356, true, (12247/62500)⟩, ⟨389, true, (206441/1000000)⟩, ⟨378, true, (3393/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [3, 51, 6, 52, 23], ⟨189, true, (120559/1000000)⟩⟩, ⟨.polynomial 16, [8, 1, 52, 103, 7, 95, 41], ⟨379, true, (15011/125000)⟩⟩, ⟨.polynomial 17, [73, 94, 58, 103, 0, 98, 29], ⟨17, true, (1704/15625)⟩⟩, ⟨.polynomial 18, [104, 87, 70, 15, 103, 88, 40], ⟨16, true, (164939/1000000)⟩⟩, ⟨.polynomial 19, [104, 87, 70, 16, 103, 88, 41], ⟨67, true, (107387/1000000)⟩⟩, ⟨.polynomial 20, [105, 86, 69, 17, 19, 89, 42], ⟨69, true, (41541/250000)⟩⟩, ⟨.polynomial 21, [57, 91, 5, 89, 58, 88, 39], ⟨178, true, (15673/125000)⟩⟩, ⟨.polynomial 22, [80, 114, 104, 95, 109, 91, 54], ⟨256, true, (126521/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (126521/1000000)⟩, ⟨178, true, (15673/125000)⟩, ⟨69, true, (41541/250000)⟩, ⟨67, true, (107387/1000000)⟩, ⟨16, true, (164939/1000000)⟩, ⟨17, true, (1704/15625)⟩, ⟨379, true, (15011/125000)⟩, ⟨189, true, (120559/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [92, 16, 84, 80, 90, 75, 44], ⟨468, true, (80281/500000)⟩⟩, ⟨.polynomial 24, [84, 66, 60, 94, 83, 67, 31], ⟨279, true, (164429/1000000)⟩⟩, ⟨.polynomial 25, [17, 67, 61, 82, 16, 68, 32], ⟨379, true, (124241/1000000)⟩⟩, ⟨.polynomial 26, [21, 7, 104, 78, 109, 66, 57], ⟨168, true, (167797/1000000)⟩⟩, ⟨.polynomial 27, [85, 103, 109, 77, 114, 3, 59], ⟨568, true, (184201/1000000)⟩⟩, ⟨.polynomial 28, [116, 65, 109, 2, 114, 69, 41], ⟨79, true, (57829/500000)⟩⟩, ⟨.polynomial 29, [117, 65, 84, 0, 112, 70, 37], ⟨48, true, (36621/125000)⟩⟩, ⟨.polynomial 30, [117, 67, 19, 4, 116, 68, 41], ⟨79, true, (63741/500000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (63741/500000)⟩, ⟨48, true, (36621/125000)⟩, ⟨79, true, (57829/500000)⟩, ⟨568, true, (184201/1000000)⟩, ⟨168, true, (167797/1000000)⟩, ⟨379, true, (124241/1000000)⟩, ⟨279, true, (164429/1000000)⟩, ⟨468, true, (80281/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [118, 67, 26, 0, 114, 69, 56], ⟨379, true, (127903/1000000)⟩⟩, ⟨.polynomial 32, [32, 68, 97, 106, 111, 91, 34], ⟨27, true, (137549/1000000)⟩⟩, ⟨.polynomial 33, [90, 69, 76, 24, 89, 17, 39], ⟨137, true, (43761/250000)⟩⟩, ⟨.polynomial 34, [1, 113, 99], ⟨25, true, (323549/1000000)⟩⟩, ⟨.polynomial 35, [120, 16, 87], ⟨13, true, (350939/1000000)⟩⟩, ⟨.polynomial 36, [121, 16, 87], ⟨37, true, (293387/1000000)⟩⟩, ⟨.polynomial 37, [122, 16, 86], ⟨39, true, (88041/250000)⟩⟩, ⟨.polynomial 38, [118, 20, 81], ⟨14, true, (18441/62500)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (18441/62500)⟩, ⟨39, true, (88041/250000)⟩, ⟨37, true, (293387/1000000)⟩, ⟨13, true, (350939/1000000)⟩, ⟨25, true, (323549/1000000)⟩, ⟨137, true, (43761/250000)⟩, ⟨27, true, (137549/1000000)⟩, ⟨379, true, (127903/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨14, true, (18441/62500)⟩, ⟨39, true, (88041/250000)⟩, ⟨37, true, (293387/1000000)⟩, ⟨13, true, (350939/1000000)⟩, ⟨25, true, (323549/1000000)⟩, ⟨137, true, (43761/250000)⟩, ⟨27, true, (137549/1000000)⟩, ⟨379, true, (127903/1000000)⟩, ⟨79, true, (63741/500000)⟩, ⟨48, true, (36621/125000)⟩, ⟨568, true, (184201/1000000)⟩, ⟨168, true, (167797/1000000)⟩, ⟨279, true, (164429/1000000)⟩, ⟨468, true, (80281/500000)⟩, ⟨256, true, (126521/1000000)⟩, ⟨178, true, (15673/125000)⟩, ⟨189, true, (120559/1000000)⟩, ⟨478, true, (155729/1000000)⟩, ⟨357, true, (30369/200000)⟩, ⟨139, true, (66383/500000)⟩, ⟨15, true, (161373/1000000)⟩, ⟨356, true, (12247/62500)⟩, ⟨138, true, (235723/1000000)⟩, ⟨346, true, (77913/500000)⟩, ⟨126, true, (142483/1000000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨579, false, (57690420327/200000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨157, false, (292644511829/1000000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨124, false, (109080694591/125000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨79, false, (8746829951/25000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨37, false, (588930372803/1000000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨28, false, (57077245057/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨25, false, (306413023149/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32570266217/250000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (200829316843/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (43268880227/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (86446391803/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (429639265413/1000000000000)⟩, ⟨29, true, (53893246077/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 23, 25, 26, 27, 28, 29, 32, 33, 35, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 82, 83, 84, 85, 86, 88, 89, 91, 93, 94, 95, 97, 100, 101, 103, 104, 107, 108, 109, 110, 112, 115, 116, 117, 118, 119, 121, 122, 124, 126, 127, 128, 129, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [85, 8, 59], ⟨49, true, (156741/500000)⟩⟩, ⟨.polynomial 40, [85, 46, 30], ⟨15, false, (136333/250000)⟩⟩, ⟨.polynomial 41, [86, 46, 29], ⟨59, false, (272663/500000)⟩⟩, ⟨.polynomial 42, [83, 17, 24], ⟨235, true, (415473/1000000)⟩⟩, ⟨.polynomial 43, [81, 76, 17], ⟨248, true, (173281/500000)⟩⟩, ⟨.polynomial 44, [19, 77, 15], ⟨258, true, (201861/500000)⟩⟩, ⟨.polynomial 45, [81, 18, 63], ⟨259, true, (350429/1000000)⟩⟩, ⟨.polynomial 46, [31, 79, 18], ⟨128, true, (5041/12500)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (5041/12500)⟩, ⟨259, true, (350429/1000000)⟩, ⟨258, true, (201861/500000)⟩, ⟨248, true, (173281/500000)⟩, ⟨235, true, (415473/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨15, false, (136333/250000)⟩, ⟨49, true, (156741/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [78, 15, 67], ⟨349, true, (523343/1000000)⟩⟩, ⟨.polynomial 48, [27, 16, 66], ⟨359, true, (93187/250000)⟩⟩, ⟨.polynomial 49, [42, 17, 35], ⟨139, false, (239169/500000)⟩⟩, ⟨.polynomial 50, [71, 28, 26], ⟨148, true, (374113/1000000)⟩⟩, ⟨.polynomial 51, [29, 71, 68], ⟨489, true, (341729/1000000)⟩⟩, ⟨.polynomial 52, [16, 62], ⟨17, true, (148907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 89, 98, 20, 103, 10], ⟨357, true, (168369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 90, 99, 21, 24, 10, 77], ⟨478, true, (6473/40000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (6473/40000)⟩, ⟨357, true, (168369/1000000)⟩, ⟨17, true, (148907/1000000)⟩, ⟨489, true, (341729/1000000)⟩, ⟨148, true, (374113/1000000)⟩, ⟨139, false, (239169/500000)⟩, ⟨359, true, (93187/250000)⟩, ⟨349, true, (523343/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 91, 100, 22, 99, 10], ⟨578, true, (6343/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 89, 98, 110, 17, 95, 5], ⟨146, true, (18773/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 3, 102, 20, 38, 86], ⟨157, true, (94937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 4, 103, 21, 101, 38, 77], ⟨179, true, (19453/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [68, 86, 101, 108, 105, 90, 4], ⟨467, true, (37749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [69, 87, 102, 109, 103, 40, 37], ⟨169, true, (13379/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [69, 82, 8, 107, 115, 99, 46], ⟨267, true, (24883/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [70, 83, 9, 108, 115, 18, 15], ⟨278, true, (38711/125000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (38711/125000)⟩, ⟨267, true, (24883/250000)⟩, ⟨169, true, (13379/125000)⟩, ⟨467, true, (37749/250000)⟩, ⟨179, true, (19453/200000)⟩, ⟨157, true, (94937/1000000)⟩, ⟨146, true, (18773/50000)⟩, ⟨578, true, (6343/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [71, 84, 10, 109, 111, 93, 46], ⟨378, true, (136397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 48, 102, 105, 29, 114, 111], ⟨56, true, (70089/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [69, 49, 103, 106, 117, 27, 25], ⟨69, true, (173457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 50, 104, 107, 102, 12, 90], ⟨567, true, (103997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [70, 95, 52, 108, 23, 97, 16], ⟨468, true, (170443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 96, 53, 109, 5, 4, 44], ⟨678, true, (77261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [71, 90, 104, 106, 23, 91, 88], ⟨579, true, (60217/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [71, 2, 103, 108, 109, 23], ⟨126, true, (77681/500000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (77681/500000)⟩, ⟨579, true, (60217/500000)⟩, ⟨678, true, (77261/500000)⟩, ⟨468, true, (170443/1000000)⟩, ⟨567, true, (103997/1000000)⟩, ⟨69, true, (173457/1000000)⟩, ⟨56, true, (70089/200000)⟩, ⟨378, true, (136397/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [70, 1, 44, 107, 27, 94, 19], ⟨478, true, (41503/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 93, 38, 103, 23, 94, 91], ⟨579, true, (3073/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 93, 41, 104, 37, 34, 116], ⟨17, true, (38763/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [65, 91, 94, 2, 113, 27, 108], ⟨127, true, (214567/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 92, 95, 3, 18, 47, 14], ⟨167, true, (971/6250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 52, 20, 18, 126, 40, 124], ⟨37, true, (179139/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 53, 21, 19, 59, 105, 104], ⟨367, true, (27433/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [65, 95, 5, 22, 43, 131, 130], ⟨27, true, (172411/1000000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (172411/1000000)⟩, ⟨367, true, (27433/250000)⟩, ⟨37, true, (179139/500000)⟩, ⟨167, true, (971/6250)⟩, ⟨127, true, (214567/1000000)⟩, ⟨17, true, (38763/250000)⟩, ⟨579, true, (3073/25000)⟩, ⟨478, true, (41503/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨27, true, (172411/1000000)⟩, ⟨367, true, (27433/250000)⟩, ⟨37, true, (179139/500000)⟩, ⟨167, true, (971/6250)⟩, ⟨127, true, (214567/1000000)⟩, ⟨17, true, (38763/250000)⟩, ⟨579, true, (3073/25000)⟩, ⟨478, true, (41503/250000)⟩, ⟨126, true, (77681/500000)⟩, ⟨678, true, (77261/500000)⟩, ⟨468, true, (170443/1000000)⟩, ⟨567, true, (103997/1000000)⟩, ⟨69, true, (173457/1000000)⟩, ⟨56, true, (70089/200000)⟩, ⟨267, true, (24883/250000)⟩, ⟨467, true, (37749/250000)⟩, ⟨179, true, (19453/200000)⟩, ⟨578, true, (6343/50000)⟩, ⟨357, true, (168369/1000000)⟩, ⟨139, false, (239169/500000)⟩, ⟨349, true, (523343/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨15, false, (136333/250000)⟩, ⟨13, true, (350939/1000000)⟩, ⟨379, true, (127903/1000000)⟩, ⟨48, true, (36621/125000)⟩, ⟨168, true, (167797/1000000)⟩, ⟨139, true, (66383/500000)⟩, ⟨15, true, (161373/1000000)⟩, ⟨138, true, (235723/1000000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨124, false, (109080694591/125000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32570266217/250000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (43268880227/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (429639265413/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 19, 20, 23, 25, 29, 31, 37, 38, 43, 47, 49, 51, 59, 60, 62, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 94, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 130, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [31, 55, 6, 17, 65, 29, 27], ⟨137, true, (219941/1000000)⟩⟩, ⟨.polynomial 53, [2, 12], ⟨35, true, (720579/1000000)⟩⟩, ⟨.polynomial 0, [2, 81, 73], ⟨25, true, (358411/1000000)⟩⟩, ⟨.polynomial 1, [86, 15, 65], ⟨39, true, (359457/1000000)⟩⟩, ⟨.polynomial 54, [84, 9, 61], ⟨14, true, (85263/250000)⟩⟩, ⟨.polynomial 55, [81, 19, 6], ⟨237, true, (37783/125000)⟩⟩, ⟨.polynomial 56, [79, 75, 16], ⟨248, true, (356443/1000000)⟩⟩, ⟨.polynomial 57, [15, 76, 33], ⟨128, true, (416159/1000000)⟩⟩]
def state10 : List Endpoint := [⟨128, true, (416159/1000000)⟩, ⟨248, true, (356443/1000000)⟩, ⟨237, true, (37783/125000)⟩, ⟨14, true, (85263/250000)⟩, ⟨39, true, (359457/1000000)⟩, ⟨25, true, (358411/1000000)⟩, ⟨35, true, (720579/1000000)⟩, ⟨137, true, (219941/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [22, 77, 17], ⟨278, true, (173527/500000)⟩⟩, ⟨.polynomial 59, [76, 8, 66], ⟨134, true, (615381/1000000)⟩⟩, ⟨.polynomial 60, [28, 34, 16], ⟨359, true, (52399/125000)⟩⟩, ⟨.polynomial 61, [68, 26, 14], ⟨146, true, (99839/250000)⟩⟩, ⟨.polynomial 3, [99, 5, 97, 86, 52], ⟨24, true, (249451/1000000)⟩⟩, ⟨.polynomial 4, [87, 82, 86, 5, 56], ⟨126, true, (31467/200000)⟩⟩, ⟨.polynomial 5, [12, 80, 96, 82, 67], ⟨358, true, (25611/200000)⟩⟩, ⟨.polynomial 6, [99, 79, 98, 5, 66], ⟨346, true, (15911/100000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (15911/100000)⟩, ⟨358, true, (25611/200000)⟩, ⟨126, true, (31467/200000)⟩, ⟨24, true, (249451/1000000)⟩, ⟨146, true, (99839/250000)⟩, ⟨359, true, (52399/125000)⟩, ⟨134, true, (615381/1000000)⟩, ⟨278, true, (173527/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [39, 82, 98, 6, 69], ⟨138, true, (62839/250000)⟩⟩, ⟨.polynomial 8, [19, 83, 99, 84, 70], ⟨378, true, (14479/100000)⟩⟩, ⟨.polynomial 9, [100, 38, 14, 84, 71], ⟨389, true, (110371/500000)⟩⟩, ⟨.polynomial 10, [17, 83, 102, 84, 70], ⟨356, true, (199999/1000000)⟩⟩, ⟨.polynomial 62, [18, 76, 48, 9, 56], ⟨59, true, (155301/1000000)⟩⟩, ⟨.polynomial 11, [44, 77, 99, 86, 40], ⟨15, true, (183523/1000000)⟩⟩, ⟨.polynomial 11, [45, 78, 100, 87, 44], ⟨139, true, (160977/1000000)⟩⟩, ⟨.polynomial 12, [25, 94, 102, 17, 77], ⟨357, true, (719/4000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (719/4000)⟩, ⟨139, true, (160977/1000000)⟩, ⟨15, true, (183523/1000000)⟩, ⟨59, true, (155301/1000000)⟩, ⟨356, true, (199999/1000000)⟩, ⟨389, true, (110371/500000)⟩, ⟨378, true, (14479/100000)⟩, ⟨138, true, (62839/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [95, 79, 15, 30, 63], ⟨578, true, (143039/1000000)⟩⟩, ⟨.polynomial 64, [29, 80, 16, 41, 64], ⟨178, true, (29947/200000)⟩⟩, ⟨.polynomial 65, [93, 42, 50, 83, 61], ⟨479, true, (98999/1000000)⟩⟩, ⟨.polynomial 16, [9, 6, 82, 25, 8, 106, 75], ⟨379, true, (132233/1000000)⟩⟩, ⟨.polynomial 66, [103, 105, 87, 114, 21, 41, 70], ⟨46, true, (23969/125000)⟩⟩, ⟨.polynomial 18, [52, 102, 93, 16, 112, 103, 75], ⟨16, true, (44181/250000)⟩⟩, ⟨.polynomial 23, [103, 13, 99, 20, 23, 94, 75], ⟨468, true, (11073/62500)⟩⟩, ⟨.polynomial 67, [97, 1, 56, 95, 113, 19, 84], ⟨168, true, (190799/1000000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (190799/1000000)⟩, ⟨468, true, (11073/62500)⟩, ⟨16, true, (44181/250000)⟩, ⟨46, true, (23969/125000)⟩, ⟨379, true, (132233/1000000)⟩, ⟨479, true, (98999/1000000)⟩, ⟨178, true, (29947/200000)⟩, ⟨578, true, (143039/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [30, 48, 10, 4, 55, 38, 68], ⟨79, true, (19821/125000)⟩⟩, ⟨.polynomial 31, [31, 88, 18, 0, 115, 39, 81], ⟨379, true, (36539/250000)⟩⟩, ⟨.polynomial 68, [108, 89, 26, 7, 27, 50, 68], ⟨279, true, (189363/1000000)⟩⟩, ⟨.polynomial 69, [118, 6, 19], ⟨34, true, (221931/500000)⟩⟩, ⟨.polynomial 35, [119, 6, 100], ⟨13, true, (90681/250000)⟩⟩, ⟨.polynomial 43, [110, 106, 6], ⟨248, true, (11349/31250)⟩⟩, ⟨.polynomial 45, [109, 3, 44], ⟨259, true, (405283/1000000)⟩⟩, ⟨.polynomial 46, [25, 108, 7], ⟨128, true, (220567/500000)⟩⟩]
def state14 : List Endpoint := [⟨128, true, (220567/500000)⟩, ⟨259, true, (405283/1000000)⟩, ⟨248, true, (11349/31250)⟩, ⟨13, true, (90681/250000)⟩, ⟨34, true, (221931/500000)⟩, ⟨279, true, (189363/1000000)⟩, ⟨379, true, (36539/250000)⟩, ⟨79, true, (19821/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨128, true, (220567/500000)⟩, ⟨259, true, (405283/1000000)⟩, ⟨248, true, (11349/31250)⟩, ⟨13, true, (90681/250000)⟩, ⟨34, true, (221931/500000)⟩, ⟨279, true, (189363/1000000)⟩, ⟨379, true, (36539/250000)⟩, ⟨168, true, (190799/1000000)⟩, ⟨16, true, (44181/250000)⟩, ⟨46, true, (23969/125000)⟩, ⟨479, true, (98999/1000000)⟩, ⟨178, true, (29947/200000)⟩, ⟨578, true, (143039/1000000)⟩, ⟨357, true, (719/4000)⟩, ⟨139, true, (160977/1000000)⟩, ⟨15, true, (183523/1000000)⟩, ⟨356, true, (199999/1000000)⟩, ⟨378, true, (14479/100000)⟩, ⟨138, true, (62839/250000)⟩, ⟨126, true, (31467/200000)⟩, ⟨134, true, (615381/1000000)⟩, ⟨278, true, (173527/500000)⟩, ⟨14, true, (85263/250000)⟩, ⟨25, true, (358411/1000000)⟩, ⟨35, true, (720579/1000000)⟩, ⟨137, true, (219941/1000000)⟩, ⟨27, true, (172411/1000000)⟩, ⟨37, true, (179139/500000)⟩, ⟨127, true, (214567/1000000)⟩, ⟨17, true, (38763/250000)⟩, ⟨579, true, (3073/25000)⟩, ⟨478, true, (41503/250000)⟩, ⟨56, true, (70089/200000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨124, false, (109080694591/125000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32570266217/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (43268880227/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 26, 30, 31, 35, 37, 38, 39, 40, 42, 44, 45, 46, 47, 53, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [13, 6, 30], ⟨359, true, (224413/500000)⟩⟩, ⟨.polynomial 49, [40, 7, 35], ⟨139, false, (92017/200000)⟩⟩, ⟨.polynomial 50, [63, 33, 13], ⟨148, true, (408747/1000000)⟩⟩, ⟨.polynomial 51, [34, 13, 62], ⟨489, true, (358011/1000000)⟩⟩, ⟨.polynomial 70, [30, 47], ⟨29, true, (27989/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 21, 37, 91, 86, 19, 65], ⟨169, true, (120473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [62, 19, 88, 33, 21, 74], ⟨157, true, (101647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 20, 89, 34, 88, 21, 67], ⟨179, true, (10029/100000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (10029/100000)⟩, ⟨157, true, (101647/1000000)⟩, ⟨169, true, (120473/1000000)⟩, ⟨29, true, (27989/250000)⟩, ⟨489, true, (358011/1000000)⟩, ⟨148, true, (408747/1000000)⟩, ⟨139, false, (92017/200000)⟩, ⟨359, true, (224413/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 75, 16, 94, 12, 28], ⟨346, true, (6451/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 75, 89, 95, 31, 29, 6], ⟨146, true, (412337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [63, 71, 39, 93, 98, 86, 29], ⟨267, true, (101493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 2, 87, 90, 34, 35, 95], ⟨56, true, (14541/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 3, 88, 91, 86, 25, 76], ⟨567, true, (105657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 80, 32, 92, 15, 82, 10], ⟨468, true, (35573/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 81, 33, 93, 35, 31, 25], ⟨678, true, (87401/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 76, 43, 90, 16, 77, 75], ⟨579, true, (3157/25000)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (3157/25000)⟩, ⟨678, true, (87401/500000)⟩, ⟨468, true, (35573/200000)⟩, ⟨567, true, (105657/1000000)⟩, ⟨56, true, (14541/40000)⟩, ⟨267, true, (101493/1000000)⟩, ⟨146, true, (412337/1000000)⟩, ⟨346, true, (6451/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 2, 88, 92, 93, 16], ⟨126, true, (80581/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [62, 1, 22, 91, 19, 80, 13], ⟨478, true, (172941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 79, 43, 88, 17, 80, 78], ⟨579, true, (131057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 29, 25, 89, 22, 41, 100], ⟨17, true, (42849/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [57, 79, 30, 2, 97, 20, 93], ⟨127, true, (223421/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 80, 31, 3, 11, 28, 15], ⟨167, true, (21789/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [58, 33, 34, 15, 46, 25, 107], ⟨37, true, (38023/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 34, 35, 16, 39, 90, 89], ⟨367, true, (113767/1000000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (113767/1000000)⟩, ⟨37, true, (38023/100000)⟩, ⟨167, true, (21789/125000)⟩, ⟨127, true, (223421/1000000)⟩, ⟨17, true, (42849/250000)⟩, ⟨579, true, (131057/1000000)⟩, ⟨478, true, (172941/1000000)⟩, ⟨126, true, (80581/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨367, true, (113767/1000000)⟩, ⟨37, true, (38023/100000)⟩, ⟨167, true, (21789/125000)⟩, ⟨127, true, (223421/1000000)⟩, ⟨17, true, (42849/250000)⟩, ⟨579, true, (131057/1000000)⟩, ⟨478, true, (172941/1000000)⟩, ⟨126, true, (80581/500000)⟩, ⟨678, true, (87401/500000)⟩, ⟨468, true, (35573/200000)⟩, ⟨567, true, (105657/1000000)⟩, ⟨56, true, (14541/40000)⟩, ⟨267, true, (101493/1000000)⟩, ⟨346, true, (6451/40000)⟩, ⟨179, true, (10029/100000)⟩, ⟨157, true, (101647/1000000)⟩, ⟨29, true, (27989/250000)⟩, ⟨139, false, (92017/200000)⟩, ⟨13, true, (90681/250000)⟩, ⟨379, true, (36539/250000)⟩, ⟨168, true, (190799/1000000)⟩, ⟨46, true, (23969/125000)⟩, ⟨578, true, (143039/1000000)⟩, ⟨139, true, (160977/1000000)⟩, ⟨138, true, (62839/250000)⟩, ⟨25, true, (358411/1000000)⟩, ⟨35, true, (720579/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32570266217/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 22, 27, 30, 31, 33, 36, 38, 42, 47, 48, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [29, 52, 5, 22, 25, 79, 16], ⟨27, true, (91199/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [30, 53, 6, 23, 62, 25, 24], ⟨137, true, (242753/1000000)⟩⟩, ⟨.polynomial 71, [28, 49], ⟨58, true, (471427/1000000)⟩⟩, ⟨.polynomial 53, [3, 13], ⟨35, true, (363137/500000)⟩⟩, ⟨.polynomial 0, [3, 78, 71], ⟨25, true, (184199/500000)⟩⟩, ⟨.polynomial 72, [83, 26, 18], ⟨34, true, (446027/1000000)⟩⟩, ⟨.polynomial 54, [81, 10, 60], ⟨14, true, (89349/250000)⟩⟩, ⟨.polynomial 55, [78, 19, 7], ⟨237, true, (15413/50000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (15413/50000)⟩, ⟨14, true, (89349/250000)⟩, ⟨34, true, (446027/1000000)⟩, ⟨25, true, (184199/500000)⟩, ⟨35, true, (363137/500000)⟩, ⟨58, true, (471427/1000000)⟩, ⟨137, true, (242753/1000000)⟩, ⟨27, true, (91199/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [76, 73, 17], ⟨248, true, (72773/200000)⟩⟩, ⟨.polynomial 57, [16, 74, 29], ⟨128, true, (444961/1000000)⟩⟩, ⟨.polynomial 58, [22, 75, 18], ⟨278, true, (73859/200000)⟩⟩, ⟨.polynomial 59, [74, 9, 65], ⟨134, true, (638193/1000000)⟩⟩, ⟨.polynomial 73, [27, 22, 14], ⟨156, true, (23851/62500)⟩⟩, ⟨.polynomial 3, [94, 4, 92, 82, 51], ⟨24, true, (250297/1000000)⟩⟩, ⟨.polynomial 4, [83, 79, 82, 4, 55], ⟨126, true, (40437/250000)⟩⟩, ⟨.polynomial 5, [11, 77, 92, 79, 65], ⟨358, true, (64353/500000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (64353/500000)⟩, ⟨126, true, (40437/250000)⟩, ⟨24, true, (250297/1000000)⟩, ⟨156, true, (23851/62500)⟩, ⟨134, true, (638193/1000000)⟩, ⟨278, true, (73859/200000)⟩, ⟨128, true, (444961/1000000)⟩, ⟨248, true, (72773/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [10, 76, 94, 4, 64], ⟨346, true, (82539/500000)⟩⟩, ⟨.polynomial 7, [35, 79, 94, 5, 67], ⟨138, true, (260533/1000000)⟩⟩, ⟨.polynomial 8, [19, 80, 95, 81, 68], ⟨378, true, (147301/1000000)⟩⟩, ⟨.polynomial 10, [15, 79, 97, 80, 67], ⟨356, true, (100433/500000)⟩⟩, ⟨.polynomial 11, [38, 73, 93, 81, 37], ⟨15, true, (96593/500000)⟩⟩, ⟨.polynomial 74, [39, 35, 94, 19, 65], ⟨139, true, (8527/50000)⟩⟩, ⟨.polynomial 75, [10, 75, 0, 80, 56], ⟨149, true, (94073/1000000)⟩⟩, ⟨.polynomial 12, [24, 90, 97, 15, 74], ⟨357, true, (37471/200000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (37471/200000)⟩, ⟨149, true, (94073/1000000)⟩, ⟨139, true, (8527/50000)⟩, ⟨15, true, (96593/500000)⟩, ⟨356, true, (100433/500000)⟩, ⟨378, true, (147301/1000000)⟩, ⟨138, true, (260533/1000000)⟩, ⟨346, true, (82539/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 76, [98, 27, 28, 91, 75], ⟨157, true, (107439/1000000)⟩⟩, ⟨.polynomial 63, [92, 77, 14, 30, 62], ⟨578, true, (159037/1000000)⟩⟩, ⟨.polynomial 64, [29, 78, 15, 40, 63], ⟨178, true, (20147/125000)⟩⟩, ⟨.polynomial 65, [90, 41, 46, 81, 60], ⟨479, true, (105259/1000000)⟩⟩, ⟨.polynomial 66, [98, 100, 84, 108, 19, 39, 68], ⟨46, true, (201053/1000000)⟩⟩, ⟨.polynomial 18, [47, 97, 89, 15, 107, 98, 72], ⟨16, true, (178567/1000000)⟩⟩, ⟨.polynomial 23, [98, 12, 95, 18, 21, 90, 72], ⟨468, true, (182877/1000000)⟩⟩, ⟨.polynomial 26, [15, 1, 28, 91, 108, 18, 80], ⟨168, true, (9993/50000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (9993/50000)⟩, ⟨468, true, (182877/1000000)⟩, ⟨16, true, (178567/1000000)⟩, ⟨46, true, (201053/1000000)⟩, ⟨479, true, (105259/1000000)⟩, ⟨178, true, (20147/125000)⟩, ⟨578, true, (159037/1000000)⟩, ⟨157, true, (107439/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 77, [28, 5, 11, 13, 50, 6, 66], ⟨78, true, (58587/250000)⟩⟩, ⟨.polynomial 30, [29, 47, 12, 52, 51, 38, 67], ⟨79, true, (17139/100000)⟩⟩, ⟨.polynomial 31, [30, 86, 18, 0, 111, 39, 79], ⟨379, true, (37907/250000)⟩⟩, ⟨.polynomial 68, [104, 87, 25, 7, 26, 49, 67], ⟨279, true, (20001/100000)⟩⟩, ⟨.polynomial 69, [114, 7, 19], ⟨34, true, (459131/1000000)⟩⟩, ⟨.polynomial 35, [115, 7, 97], ⟨13, true, (364567/1000000)⟩⟩, ⟨.polynomial 78, [112, 5, 12], ⟨58, true, (97277/200000)⟩⟩, ⟨.polynomial 43, [107, 104, 8], ⟨248, true, (368877/1000000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (368877/1000000)⟩, ⟨58, true, (97277/200000)⟩, ⟨13, true, (364567/1000000)⟩, ⟨34, true, (459131/1000000)⟩, ⟨279, true, (20001/100000)⟩, ⟨379, true, (37907/250000)⟩, ⟨79, true, (17139/100000)⟩, ⟨78, true, (58587/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨248, true, (368877/1000000)⟩, ⟨58, true, (97277/200000)⟩, ⟨13, true, (364567/1000000)⟩, ⟨34, true, (459131/1000000)⟩, ⟨279, true, (20001/100000)⟩, ⟨379, true, (37907/250000)⟩, ⟨78, true, (58587/250000)⟩, ⟨168, true, (9993/50000)⟩, ⟨468, true, (182877/1000000)⟩, ⟨16, true, (178567/1000000)⟩, ⟨46, true, (201053/1000000)⟩, ⟨479, true, (105259/1000000)⟩, ⟨178, true, (20147/125000)⟩, ⟨578, true, (159037/1000000)⟩, ⟨157, true, (107439/1000000)⟩, ⟨357, true, (37471/200000)⟩, ⟨149, true, (94073/1000000)⟩, ⟨139, true, (8527/50000)⟩, ⟨356, true, (100433/500000)⟩, ⟨378, true, (147301/1000000)⟩, ⟨138, true, (260533/1000000)⟩, ⟨126, true, (40437/250000)⟩, ⟨134, true, (638193/1000000)⟩, ⟨278, true, (73859/200000)⟩, ⟨14, true, (89349/250000)⟩, ⟨25, true, (184199/500000)⟩, ⟨35, true, (363137/500000)⟩, ⟨137, true, (242753/1000000)⟩, ⟨27, true, (91199/500000)⟩, ⟨37, true, (38023/100000)⟩, ⟨17, true, (42849/250000)⟩, ⟨579, true, (131057/1000000)⟩, ⟨478, true, (172941/1000000)⟩, ⟨56, true, (14541/40000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 28, 29, 33, 35, 36, 38, 39, 41, 44, 45, 46, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 46, [21, 71, 7], ⟨128, true, (28413/62500)⟩⟩, ⟨.polynomial 48, [16, 6, 32], ⟨359, true, (11751/25000)⟩⟩, ⟨.polynomial 49, [42, 7, 37], ⟨139, false, (454613/1000000)⟩⟩, ⟨.polynomial 50, [64, 35, 15], ⟨148, true, (427117/1000000)⟩⟩, ⟨.polynomial 51, [36, 15, 63], ⟨489, true, (232/625)⟩⟩, ⟨.polynomial 70, [33, 49], ⟨29, true, (118441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 24, 39, 90, 85, 23, 66], ⟨169, true, (31377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 22, 87, 36, 86, 24, 67], ⟨179, true, (25329/250000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (25329/250000)⟩, ⟨169, true, (31377/250000)⟩, ⟨29, true, (118441/1000000)⟩, ⟨489, true, (232/625)⟩, ⟨148, true, (427117/1000000)⟩, ⟨139, false, (454613/1000000)⟩, ⟨359, true, (11751/25000)⟩, ⟨128, true, (28413/62500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 74, 17, 92, 11, 30], ⟨346, true, (167073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 74, 87, 93, 33, 31, 5], ⟨146, true, (430451/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [63, 71, 40, 91, 96, 84, 31], ⟨267, true, (25519/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 2, 85, 88, 36, 37, 93], ⟨56, true, (22981/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 3, 86, 89, 85, 27, 76], ⟨567, true, (106767/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 79, 34, 90, 36, 32, 25], ⟨678, true, (22683/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [62, 22, 85, 88, 89, 13], ⟨126, true, (81613/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [61, 46, 19, 88, 15, 78, 10], ⟨478, true, (22173/125000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (22173/125000)⟩, ⟨126, true, (81613/500000)⟩, ⟨678, true, (22683/125000)⟩, ⟨567, true, (106767/1000000)⟩, ⟨56, true, (22981/62500)⟩, ⟨267, true, (25519/250000)⟩, ⟨146, true, (430451/1000000)⟩, ⟨346, true, (167073/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 77, 43, 85, 14, 78, 76], ⟨579, true, (66663/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [59, 28, 22, 86, 19, 41, 96], ⟨17, true, (44629/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [56, 77, 29, 2, 93, 17, 90], ⟨127, true, (2291/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [57, 78, 30, 3, 41, 39, 36], ⟨137, true, (254149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 79, 31, 4, 10, 27, 13], ⟨167, true, (182631/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [58, 33, 34, 35, 47, 23, 104], ⟨37, true, (97521/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 34, 35, 36, 10, 31, 100], ⟨67, true, (168029/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 35, 36, 37, 41, 89, 88], ⟨367, true, (23107/200000)⟩⟩]
def state25 : List Endpoint := [⟨367, true, (23107/200000)⟩, ⟨67, true, (168029/1000000)⟩, ⟨37, true, (97521/250000)⟩, ⟨167, true, (182631/1000000)⟩, ⟨137, true, (254149/1000000)⟩, ⟨127, true, (2291/10000)⟩, ⟨17, true, (44629/250000)⟩, ⟨579, true, (66663/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [60, 83, 7, 37, 49, 109, 18], ⟨27, true, (23579/125000)⟩⟩, ⟨.polynomial 53, [1, 12], ⟨35, true, (11393/15625)⟩⟩, ⟨.polynomial 0, [1, 106, 99], ⟨25, true, (46829/125000)⟩⟩, ⟨.polynomial 72, [111, 37, 18], ⟨34, true, (230563/500000)⟩⟩, ⟨.polynomial 54, [109, 10, 89], ⟨14, true, (91129/250000)⟩⟩, ⟨.polynomial 79, [109, 6, 16], ⟨56, true, (91949/250000)⟩⟩, ⟨.polynomial 55, [107, 19, 6], ⟨237, true, (310611/1000000)⟩⟩, ⟨.polynomial 57, [16, 102, 38], ⟨128, true, (228043/500000)⟩⟩]
def state26 : List Endpoint := [⟨128, true, (228043/500000)⟩, ⟨237, true, (310611/1000000)⟩, ⟨56, true, (91949/250000)⟩, ⟨14, true, (91129/250000)⟩, ⟨34, true, (230563/500000)⟩, ⟨25, true, (46829/125000)⟩, ⟨35, true, (11393/15625)⟩, ⟨27, true, (23579/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨128, true, (228043/500000)⟩, ⟨237, true, (310611/1000000)⟩, ⟨56, true, (91949/250000)⟩, ⟨14, true, (91129/250000)⟩, ⟨34, true, (230563/500000)⟩, ⟨25, true, (46829/125000)⟩, ⟨35, true, (11393/15625)⟩, ⟨27, true, (23579/125000)⟩, ⟨37, true, (97521/250000)⟩, ⟨167, true, (182631/1000000)⟩, ⟨137, true, (254149/1000000)⟩, ⟨127, true, (2291/10000)⟩, ⟨17, true, (44629/250000)⟩, ⟨579, true, (66663/500000)⟩, ⟨478, true, (22173/125000)⟩, ⟨678, true, (22683/125000)⟩, ⟨567, true, (106767/1000000)⟩, ⟨267, true, (25519/250000)⟩, ⟨179, true, (25329/250000)⟩, ⟨139, false, (454613/1000000)⟩, ⟨248, true, (368877/1000000)⟩, ⟨58, true, (97277/200000)⟩, ⟨13, true, (364567/1000000)⟩, ⟨379, true, (37907/250000)⟩, ⟨78, true, (58587/250000)⟩, ⟨157, true, (107439/1000000)⟩, ⟨149, true, (94073/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨245, true, (97714846427/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 29, 32, 33, 34, 37, 38, 46, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [17, 64, 15], ⟨278, true, (18827/50000)⟩⟩, ⟨.polynomial 59, [63, 11, 55], ⟨134, true, (649589/1000000)⟩⟩, ⟨.polynomial 73, [27, 18, 11], ⟨156, true, (396837/1000000)⟩⟩, ⟨.polynomial 3, [82, 23, 80, 70, 41], ⟨24, true, (62717/250000)⟩⟩, ⟨.polynomial 4, [71, 68, 70, 4, 45], ⟨126, true, (40863/250000)⟩⟩, ⟨.polynomial 5, [11, 66, 80, 68, 55], ⟨358, true, (25807/200000)⟩⟩, ⟨.polynomial 6, [10, 65, 82, 4, 54], ⟨346, true, (21139/125000)⟩⟩, ⟨.polynomial 7, [29, 68, 82, 5, 57], ⟨138, true, (16541/62500)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (16541/62500)⟩, ⟨346, true, (21139/125000)⟩, ⟨358, true, (25807/200000)⟩, ⟨126, true, (40863/250000)⟩, ⟨24, true, (62717/250000)⟩, ⟨156, true, (396837/1000000)⟩, ⟨134, true, (649589/1000000)⟩, ⟨278, true, (18827/50000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [16, 69, 83, 70, 58], ⟨378, true, (148429/1000000)⟩⟩, ⟨.polynomial 10, [15, 68, 85, 69, 57], ⟨356, true, (40261/200000)⟩⟩, ⟨.polynomial 80, [89, 36, 81, 77, 56], ⟨129, true, (93053/1000000)⟩⟩, ⟨.polynomial 11, [33, 64, 82, 71, 30], ⟨15, true, (195889/1000000)⟩⟩, ⟨.polynomial 74, [34, 30, 83, 22, 56], ⟨139, true, (87611/500000)⟩⟩, ⟨.polynomial 12, [21, 78, 85, 14, 64], ⟨357, true, (47669/250000)⟩⟩, ⟨.polynomial 76, [86, 25, 26, 79, 65], ⟨157, true, (55461/500000)⟩⟩, ⟨.polynomial 81, [87, 14, 39, 80, 66], ⟨578, true, (83119/500000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (83119/500000)⟩, ⟨157, true, (55461/500000)⟩, ⟨357, true, (47669/250000)⟩, ⟨139, true, (87611/500000)⟩, ⟨15, true, (195889/1000000)⟩, ⟨129, true, (93053/1000000)⟩, ⟨356, true, (40261/200000)⟩, ⟨378, true, (148429/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [27, 68, 15, 34, 53], ⟨178, true, (165751/1000000)⟩⟩, ⟨.polynomial 65, [79, 35, 40, 71, 50], ⟨479, true, (107223/1000000)⟩⟩, ⟨.polynomial 66, [86, 88, 74, 96, 38, 20, 58], ⟨46, true, (102673/500000)⟩⟩, ⟨.polynomial 18, [41, 85, 78, 15, 95, 86, 62], ⟨16, true, (178919/1000000)⟩⟩, ⟨.polynomial 22, [83, 98, 94, 89, 26, 86, 70], ⟨256, true, (130543/1000000)⟩⟩, ⟨.polynomial 23, [87, 13, 85, 19, 41, 80, 63], ⟨468, true, (3717/20000)⟩⟩, ⟨.polynomial 26, [16, 2, 43, 81, 97, 19, 71], ⟨168, true, (103241/500000)⟩⟩, ⟨.polynomial 77, [29, 6, 11, 14, 45, 7, 57], ⟨78, true, (24281/100000)⟩⟩]
def state29 : List Endpoint := [⟨78, true, (24281/100000)⟩, ⟨168, true, (103241/500000)⟩, ⟨468, true, (3717/20000)⟩, ⟨256, true, (130543/1000000)⟩, ⟨16, true, (178919/1000000)⟩, ⟨46, true, (102673/500000)⟩, ⟨479, true, (107223/1000000)⟩, ⟨178, true, (165751/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [30, 42, 12, 47, 46, 37, 58], ⟨79, true, (17551/100000)⟩⟩, ⟨.polynomial 31, [31, 77, 19, 0, 100, 38, 70], ⟨379, true, (76709/500000)⟩⟩, ⟨.polynomial 68, [93, 78, 26, 8, 46, 44, 58], ⟨279, true, (102109/500000)⟩⟩, ⟨.polynomial 69, [103, 8, 20], ⟨34, true, (233729/500000)⟩⟩, ⟨.polynomial 35, [104, 8, 87], ⟨13, true, (364919/1000000)⟩⟩, ⟨.polynomial 78, [101, 5, 13], ⟨58, true, (15689/31250)⟩⟩, ⟨.polynomial 43, [96, 94, 8], ⟨248, true, (7437/20000)⟩⟩, ⟨.polynomial 46, [26, 95, 8], ⟨128, true, (231467/500000)⟩⟩]
def state30 : List Endpoint := [⟨128, true, (231467/500000)⟩, ⟨248, true, (7437/20000)⟩, ⟨58, true, (15689/31250)⟩, ⟨13, true, (364919/1000000)⟩, ⟨34, true, (233729/500000)⟩, ⟨279, true, (102109/500000)⟩, ⟨379, true, (76709/500000)⟩, ⟨79, true, (17551/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [18, 6, 45], ⟨359, true, (23871/50000)⟩⟩, ⟨.polynomial 49, [66, 7, 61], ⟨139, false, (452823/1000000)⟩⟩, ⟨.polynomial 50, [88, 48, 17], ⟨148, true, (87227/200000)⟩⟩, ⟨.polynomial 51, [49, 17, 87], ⟨489, true, (377607/1000000)⟩⟩, ⟨.polynomial 82, [21, 20, 19], ⟨158, true, (442911/1000000)⟩⟩, ⟨.polynomial 70, [44, 74], ⟨29, true, (12249/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 28, 40, 114, 109, 25, 91], ⟨169, true, (31969/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 25, 111, 47, 110, 26, 92], ⟨179, true, (50909/500000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (50909/500000)⟩, ⟨169, true, (31969/250000)⟩, ⟨29, true, (12249/100000)⟩, ⟨158, true, (442911/1000000)⟩, ⟨489, true, (377607/1000000)⟩, ⟨148, true, (87227/200000)⟩, ⟨139, false, (452823/1000000)⟩, ⟨359, true, (23871/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [88, 99, 20, 116, 12, 38], ⟨346, true, (42519/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [89, 100, 21, 117, 11, 35, 4], ⟨568, true, (233617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [89, 100, 112, 118, 45, 40, 7], ⟨146, true, (219429/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [89, 97, 55, 116, 121, 109, 38], ⟨267, true, (1023/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [87, 3, 110, 113, 49, 50, 118], ⟨56, true, (370201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [88, 4, 111, 114, 110, 31, 102], ⟨567, true, (26813/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [88, 105, 41, 115, 45, 37, 29], ⟨678, true, (91989/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [88, 25, 111, 113, 114, 15], ⟨126, true, (82251/500000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (82251/500000)⟩, ⟨678, true, (91989/500000)⟩, ⟨567, true, (26813/250000)⟩, ⟨56, true, (370201/1000000)⟩, ⟨267, true, (1023/10000)⟩, ⟨146, true, (219429/500000)⟩, ⟨568, true, (233617/1000000)⟩, ⟨346, true, (42519/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨126, true, (82251/500000)⟩, ⟨678, true, (91989/500000)⟩, ⟨567, true, (26813/250000)⟩, ⟨56, true, (370201/1000000)⟩, ⟨267, true, (1023/10000)⟩, ⟨146, true, (219429/500000)⟩, ⟨568, true, (233617/1000000)⟩, ⟨346, true, (42519/250000)⟩, ⟨179, true, (50909/500000)⟩, ⟨169, true, (31969/250000)⟩, ⟨29, true, (12249/100000)⟩, ⟨489, true, (377607/1000000)⟩, ⟨139, false, (452823/1000000)⟩, ⟨359, true, (23871/50000)⟩, ⟨128, true, (231467/500000)⟩, ⟨248, true, (7437/20000)⟩, ⟨58, true, (15689/31250)⟩, ⟨13, true, (364919/1000000)⟩, ⟨279, true, (102109/500000)⟩, ⟨379, true, (76709/500000)⟩, ⟨78, true, (24281/100000)⟩, ⟨168, true, (103241/500000)⟩, ⟨256, true, (130543/1000000)⟩, ⟨16, true, (178919/1000000)⟩, ⟨46, true, (102673/500000)⟩, ⟨479, true, (107223/1000000)⟩, ⟨178, true, (165751/1000000)⟩, ⟨578, true, (83119/500000)⟩, ⟨157, true, (55461/500000)⟩, ⟨139, true, (87611/500000)⟩, ⟨129, true, (93053/1000000)⟩, ⟨356, true, (40261/200000)⟩, ⟨138, true, (16541/62500)⟩, ⟨134, true, (649589/1000000)⟩, ⟨14, true, (91129/250000)⟩, ⟨25, true, (46829/125000)⟩, ⟨35, true, (11393/15625)⟩, ⟨137, true, (254149/1000000)⟩, ⟨579, true, (66663/500000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨128, false, (51000911711/62500000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 46, 51, 53, 54, 58, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [51, 38, 18, 77, 15, 68, 11], ⟨478, true, (35917/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 67, 38, 75, 14, 68, 66], ⟨579, true, (26823/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 27, 21, 76, 19, 36, 84], ⟨17, true, (181177/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [46, 67, 28, 2, 82, 17, 33], ⟨127, true, (231667/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [47, 68, 29, 3, 37, 36, 33], ⟨137, true, (260001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [48, 69, 30, 4, 10, 26, 14], ⟨167, true, (46709/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [48, 32, 33, 34, 42, 23, 92], ⟨37, true, (39423/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 33, 34, 35, 10, 30, 88], ⟨67, true, (171071/1000000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (171071/1000000)⟩, ⟨37, true, (39423/100000)⟩, ⟨167, true, (46709/250000)⟩, ⟨137, true, (260001/1000000)⟩, ⟨127, true, (231667/1000000)⟩, ⟨17, true, (181177/1000000)⟩, ⟨579, true, (26823/200000)⟩, ⟨478, true, (35917/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 34, 35, 36, 39, 79, 78], ⟨367, true, (116269/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [50, 73, 7, 36, 44, 97, 19], ⟨27, true, (96173/500000)⟩⟩, ⟨.polynomial 53, [1, 12], ⟨35, true, (730371/1000000)⟩⟩, ⟨.polynomial 0, [1, 94, 88], ⟨25, true, (189173/500000)⟩⟩, ⟨.polynomial 72, [99, 36, 19], ⟨34, true, (234211/500000)⟩⟩, ⟨.polynomial 54, [97, 10, 79], ⟨14, true, (367177/1000000)⟩⟩, ⟨.polynomial 79, [97, 6, 16], ⟨56, true, (371323/1000000)⟩⟩, ⟨.polynomial 55, [95, 19, 6], ⟨237, true, (311569/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (311569/1000000)⟩, ⟨56, true, (371323/1000000)⟩, ⟨14, true, (367177/1000000)⟩, ⟨34, true, (234211/500000)⟩, ⟨25, true, (189173/500000)⟩, ⟨35, true, (730371/1000000)⟩, ⟨27, true, (96173/500000)⟩, ⟨367, true, (116269/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 83, [38, 92, 22], ⟨258, true, (11429/25000)⟩⟩, ⟨.polynomial 84, [94, 35, 15], ⟨259, true, (431333/1000000)⟩⟩, ⟨.polynomial 57, [18, 94, 39], ⟨128, true, (28999/62500)⟩⟩, ⟨.polynomial 58, [23, 95, 20], ⟨278, true, (189639/500000)⟩⟩, ⟨.polynomial 59, [94, 15, 86], ⟨134, true, (655441/1000000)⟩⟩, ⟨.polynomial 85, [87, 20, 47], ⟨148, true, (6849/15625)⟩⟩, ⟨.polynomial 73, [50, 24, 16], ⟨156, true, (40501/100000)⟩⟩, ⟨.polynomial 3, [113, 38, 111, 102, 73], ⟨24, true, (251207/1000000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (251207/1000000)⟩, ⟨156, true, (40501/100000)⟩, ⟨148, true, (6849/15625)⟩, ⟨134, true, (655441/1000000)⟩, ⟨278, true, (189639/500000)⟩, ⟨128, true, (28999/62500)⟩, ⟨259, true, (431333/1000000)⟩, ⟨258, true, (11429/25000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨24, true, (251207/1000000)⟩, ⟨156, true, (40501/100000)⟩, ⟨148, true, (6849/15625)⟩, ⟨134, true, (655441/1000000)⟩, ⟨278, true, (189639/500000)⟩, ⟨128, true, (28999/62500)⟩, ⟨259, true, (431333/1000000)⟩, ⟨258, true, (11429/25000)⟩, ⟨237, true, (311569/1000000)⟩, ⟨56, true, (371323/1000000)⟩, ⟨14, true, (367177/1000000)⟩, ⟨34, true, (234211/500000)⟩, ⟨25, true, (189173/500000)⟩, ⟨35, true, (730371/1000000)⟩, ⟨27, true, (96173/500000)⟩, ⟨37, true, (39423/100000)⟩, ⟨137, true, (260001/1000000)⟩, ⟨127, true, (231667/1000000)⟩, ⟨17, true, (181177/1000000)⟩, ⟨579, true, (26823/200000)⟩, ⟨478, true, (35917/200000)⟩, ⟨179, true, (50909/500000)⟩, ⟨29, true, (12249/100000)⟩, ⟨139, false, (452823/1000000)⟩, ⟨248, true, (7437/20000)⟩, ⟨58, true, (15689/31250)⟩, ⟨13, true, (364919/1000000)⟩, ⟨379, true, (76709/500000)⟩, ⟨78, true, (24281/100000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 32, 34, 36, 39, 40, 41, 43, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [68, 65, 67, 5, 42], ⟨126, true, (164663/1000000)⟩⟩, ⟨.polynomial 5, [14, 63, 76, 65, 52], ⟨358, true, (5167/40000)⟩⟩, ⟨.polynomial 6, [13, 62, 78, 5, 51], ⟨346, true, (85557/500000)⟩⟩, ⟨.polynomial 7, [29, 65, 78, 6, 54], ⟨138, true, (16669/62500)⟩⟩, ⟨.polynomial 8, [19, 66, 79, 67, 55], ⟨378, true, (148903/1000000)⟩⟩, ⟨.polynomial 10, [18, 65, 81, 66, 54], ⟨356, true, (20149/100000)⟩⟩, ⟨.polynomial 86, [18, 63, 80, 13, 52], ⟨245, true, (97787/500000)⟩⟩, ⟨.polynomial 11, [33, 61, 78, 68, 30], ⟨15, true, (39347/200000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (39347/200000)⟩, ⟨245, true, (97787/500000)⟩, ⟨356, true, (20149/100000)⟩, ⟨378, true, (148903/1000000)⟩, ⟨138, true, (16669/62500)⟩, ⟨346, true, (85557/500000)⟩, ⟨358, true, (5167/40000)⟩, ⟨126, true, (164663/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [34, 29, 79, 24, 53], ⟨139, true, (17743/100000)⟩⟩, ⟨.polynomial 12, [24, 75, 81, 17, 61], ⟨357, true, (38413/200000)⟩⟩, ⟨.polynomial 76, [82, 27, 28, 76, 62], ⟨157, true, (22469/200000)⟩⟩, ⟨.polynomial 81, [83, 15, 39, 77, 63], ⟨578, true, (33857/200000)⟩⟩, ⟨.polynomial 64, [29, 65, 16, 33, 51], ⟨178, true, (4193/25000)⟩⟩, ⟨.polynomial 65, [76, 34, 40, 68, 48], ⟨479, true, (21597/200000)⟩⟩, ⟨.polynomial 87, [36, 68, 85, 20, 43], ⟨129, true, (94449/1000000)⟩⟩, ⟨.polynomial 66, [8, 85, 72, 93, 39, 24, 56], ⟨46, true, (208403/1000000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (208403/1000000)⟩, ⟨129, true, (94449/1000000)⟩, ⟨479, true, (21597/200000)⟩, ⟨178, true, (4193/25000)⟩, ⟨578, true, (33857/200000)⟩, ⟨157, true, (22469/200000)⟩, ⟨357, true, (38413/200000)⟩, ⟨139, true, (17743/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 88, [18, 31, 12, 89, 78, 34, 54], ⟨78, true, (3083/12500)⟩⟩, ⟨.polynomial 18, [43, 84, 77, 17, 93, 85, 61], ⟨16, true, (8951/50000)⟩⟩, ⟨.polynomial 22, [82, 96, 92, 87, 31, 85, 69], ⟨256, true, (65341/500000)⟩⟩, ⟨.polynomial 23, [86, 15, 84, 22, 43, 79, 62], ⟨468, true, (7497/40000)⟩⟩, ⟨.polynomial 26, [18, 2, 45, 80, 95, 21, 70], ⟨168, true, (52709/250000)⟩⟩, ⟨.polynomial 30, [34, 42, 13, 48, 47, 40, 57], ⟨79, true, (22127/125000)⟩⟩, ⟨.polynomial 31, [35, 75, 20, 0, 97, 41, 68], ⟨379, true, (77041/500000)⟩⟩, ⟨.polynomial 68, [91, 76, 28, 9, 47, 44, 57], ⟨279, true, (51657/250000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (51657/250000)⟩, ⟨379, true, (77041/500000)⟩, ⟨79, true, (22127/125000)⟩, ⟨168, true, (52709/250000)⟩, ⟨468, true, (7497/40000)⟩, ⟨256, true, (65341/500000)⟩, ⟨16, true, (8951/50000)⟩, ⟨78, true, (3083/12500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [100, 8, 21], ⟨34, true, (472517/1000000)⟩⟩, ⟨.polynomial 35, [101, 7, 85], ⟨13, true, (18251/50000)⟩⟩, ⟨.polynomial 78, [98, 9, 14], ⟨58, true, (20357/40000)⟩⟩, ⟨.polynomial 43, [94, 92, 7], ⟨248, true, (14937/40000)⟩⟩, ⟨.polynomial 46, [27, 93, 7], ⟨128, true, (468499/1000000)⟩⟩, ⟨.polynomial 48, [19, 6, 48], ⟨359, true, (240131/500000)⟩⟩, ⟨.polynomial 49, [65, 7, 60], ⟨139, false, (452159/1000000)⟩⟩, ⟨.polynomial 51, [51, 17, 84], ⟨489, true, (38057/100000)⟩⟩]
def state39 : List Endpoint := [⟨489, true, (38057/100000)⟩, ⟨139, false, (452159/1000000)⟩, ⟨359, true, (240131/500000)⟩, ⟨128, true, (468499/1000000)⟩, ⟨248, true, (14937/40000)⟩, ⟨58, true, (20357/40000)⟩, ⟨13, true, (18251/50000)⟩, ⟨34, true, (472517/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 82, [21, 20, 19], ⟨158, true, (8987/20000)⟩⟩, ⟨.polynomial 70, [47, 72], ⟨29, true, (124901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 24, 106, 49, 105, 25, 88], ⟨179, true, (20411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [84, 95, 17, 111, 10, 38], ⟨346, true, (171737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [85, 96, 18, 112, 9, 34, 3], ⟨568, true, (117871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 96, 107, 113, 55, 53, 24], ⟨167, true, (94879/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [85, 93, 56, 111, 116, 105, 37], ⟨267, true, (5123/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [83, 3, 106, 108, 51, 52, 113], ⟨56, true, (371629/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (371629/1000000)⟩, ⟨267, true, (5123/50000)⟩, ⟨167, true, (94879/500000)⟩, ⟨568, true, (117871/500000)⟩, ⟨346, true, (171737/1000000)⟩, ⟨179, true, (20411/200000)⟩, ⟨29, true, (124901/1000000)⟩, ⟨158, true, (8987/20000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [84, 4, 107, 109, 106, 30, 98], ⟨567, true, (53727/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [84, 101, 40, 110, 45, 36, 28], ⟨678, true, (46249/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [84, 22, 107, 109, 110, 13], ⟨126, true, (82677/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [83, 62, 19, 109, 15, 100, 11], ⟨478, true, (180547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [82, 99, 60, 107, 14, 100, 98], ⟨579, true, (134419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [82, 31, 22, 108, 19, 55, 116], ⟨17, true, (22773/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [79, 99, 32, 2, 114, 17, 31], ⟨127, true, (234013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [80, 100, 33, 3, 50, 43, 38], ⟨137, true, (10513/40000)⟩⟩]
def state41 : List Endpoint := [⟨137, true, (10513/40000)⟩, ⟨127, true, (234013/1000000)⟩, ⟨17, true, (22773/125000)⟩, ⟨579, true, (134419/1000000)⟩, ⟨478, true, (180547/1000000)⟩, ⟨126, true, (82677/500000)⟩, ⟨678, true, (46249/250000)⟩, ⟨567, true, (53727/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨137, true, (10513/40000)⟩, ⟨127, true, (234013/1000000)⟩, ⟨17, true, (22773/125000)⟩, ⟨579, true, (134419/1000000)⟩, ⟨478, true, (180547/1000000)⟩, ⟨126, true, (82677/500000)⟩, ⟨678, true, (46249/250000)⟩, ⟨567, true, (53727/500000)⟩, ⟨56, true, (371629/1000000)⟩, ⟨267, true, (5123/50000)⟩, ⟨167, true, (94879/500000)⟩, ⟨568, true, (117871/500000)⟩, ⟨346, true, (171737/1000000)⟩, ⟨179, true, (20411/200000)⟩, ⟨29, true, (124901/1000000)⟩, ⟨139, false, (452159/1000000)⟩, ⟨248, true, (14937/40000)⟩, ⟨58, true, (20357/40000)⟩, ⟨13, true, (18251/50000)⟩, ⟨279, true, (51657/250000)⟩, ⟨379, true, (77041/500000)⟩, ⟨168, true, (52709/250000)⟩, ⟨256, true, (65341/500000)⟩, ⟨16, true, (8951/50000)⟩, ⟨78, true, (3083/12500)⟩, ⟨46, true, (208403/1000000)⟩, ⟨178, true, (4193/25000)⟩, ⟨578, true, (33857/200000)⟩, ⟨157, true, (22469/200000)⟩, ⟨356, true, (20149/100000)⟩, ⟨25, true, (189173/500000)⟩, ⟨35, true, (730371/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 35, 36, 37, 42, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [35, 26, 27, 28, 31, 18, 78], ⟨37, true, (79201/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [36, 27, 28, 29, 9, 24, 74], ⟨67, true, (3449/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 28, 29, 30, 31, 65, 64], ⟨367, true, (58293/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [37, 59, 6, 30, 33, 83, 17], ⟨27, true, (12157/62500)⟩⟩, ⟨.polynomial 53, [1, 11], ⟨35, true, (73089/100000)⟩⟩, ⟨.polynomial 0, [1, 80, 74], ⟨25, true, (11891/31250)⟩⟩, ⟨.polynomial 72, [85, 31, 18], ⟨34, true, (23657/50000)⟩⟩, ⟨.polynomial 89, [60, 86, 15], ⟨356, false, (201229/500000)⟩⟩]
def state42 : List Endpoint := [⟨356, false, (201229/500000)⟩, ⟨34, true, (23657/50000)⟩, ⟨25, true, (11891/31250)⟩, ⟨35, true, (73089/100000)⟩, ⟨27, true, (12157/62500)⟩, ⟨367, true, (58293/500000)⟩, ⟨67, true, (3449/20000)⟩, ⟨37, true, (79201/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [84, 10, 66], ⟨14, true, (46023/125000)⟩⟩, ⟨.polynomial 79, [84, 7, 16], ⟨56, true, (46613/125000)⟩⟩, ⟨.polynomial 55, [82, 19, 7], ⟨237, true, (156023/500000)⟩⟩, ⟨.polynomial 83, [33, 79, 22], ⟨258, true, (14357/31250)⟩⟩, ⟨.polynomial 84, [81, 31, 15], ⟨259, true, (434047/1000000)⟩⟩, ⟨.polynomial 57, [18, 81, 34], ⟨128, true, (46919/100000)⟩⟩, ⟨.polynomial 58, [23, 82, 20], ⟨278, true, (47557/125000)⟩⟩, ⟨.polynomial 59, [81, 15, 73], ⟨134, true, (131653/200000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (131653/200000)⟩, ⟨278, true, (47557/125000)⟩, ⟨128, true, (46919/100000)⟩, ⟨259, true, (434047/1000000)⟩, ⟨258, true, (14357/31250)⟩, ⟨237, true, (156023/500000)⟩, ⟨56, true, (46613/125000)⟩, ⟨14, true, (46023/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 85, [74, 20, 42], ⟨148, true, (441267/1000000)⟩⟩, ⟨.polynomial 73, [45, 24, 27], ⟨156, true, (409557/1000000)⟩⟩, ⟨.polynomial 4, [89, 86, 88, 4, 63], ⟨126, true, (8273/50000)⟩⟩, ⟨.polynomial 5, [14, 84, 97, 86, 73], ⟨358, true, (64617/500000)⟩⟩, ⟨.polynomial 6, [13, 83, 99, 4, 72], ⟨346, true, (86131/500000)⟩⟩, ⟨.polynomial 7, [39, 86, 99, 5, 75], ⟨138, true, (53537/200000)⟩⟩, ⟨.polynomial 8, [21, 87, 100, 88, 76], ⟨378, true, (74553/500000)⟩⟩, ⟨.polynomial 10, [18, 86, 102, 87, 75], ⟨356, true, (201569/1000000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (201569/1000000)⟩, ⟨378, true, (74553/500000)⟩, ⟨138, true, (53537/200000)⟩, ⟨346, true, (86131/500000)⟩, ⟨358, true, (64617/500000)⟩, ⟨126, true, (8273/50000)⟩, ⟨156, true, (409557/1000000)⟩, ⟨148, true, (441267/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 86, [18, 84, 101, 12, 73], ⟨245, true, (6143/31250)⟩⟩, ⟨.polynomial 11, [43, 82, 99, 89, 40], ⟨15, true, (39409/200000)⟩⟩, ⟨.polynomial 74, [44, 39, 100, 26, 74], ⟨139, true, (17847/100000)⟩⟩, ⟨.polynomial 90, [106, 9, 17, 90, 19], ⟨16, true, (180811/1000000)⟩⟩, ⟨.polynomial 12, [27, 97, 103, 17, 83], ⟨357, true, (96339/500000)⟩⟩, ⟨.polynomial 76, [104, 30, 31, 98, 84], ⟨157, true, (113257/1000000)⟩⟩, ⟨.polynomial 81, [105, 15, 54, 99, 85], ⟨578, true, (21331/125000)⟩⟩, ⟨.polynomial 64, [32, 87, 16, 44, 73], ⟨178, true, (84457/500000)⟩⟩]
def state45 : List Endpoint := [⟨178, true, (84457/500000)⟩, ⟨578, true, (21331/125000)⟩, ⟨157, true, (113257/1000000)⟩, ⟨357, true, (96339/500000)⟩, ⟨16, true, (180811/1000000)⟩, ⟨139, true, (17847/100000)⟩, ⟨15, true, (39409/200000)⟩, ⟨245, true, (6143/31250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [98, 45, 52, 90, 70], ⟨479, true, (21661/200000)⟩⟩, ⟨.polynomial 87, [47, 90, 107, 20, 65], ⟨129, true, (95323/1000000)⟩⟩, ⟨.polynomial 66, [9, 107, 94, 115, 50, 24, 78], ⟨46, true, (105003/500000)⟩⟩, ⟨.polynomial 88, [18, 34, 13, 111, 100, 37, 76], ⟨78, true, (124541/500000)⟩⟩, ⟨.polynomial 22, [103, 117, 113, 108, 31, 106, 90], ⟨256, true, (130741/1000000)⟩⟩, ⟨.polynomial 23, [107, 15, 105, 21, 53, 100, 83], ⟨468, true, (47051/250000)⟩⟩, ⟨.polynomial 26, [18, 10, 55, 101, 116, 20, 91], ⟨168, true, (42663/200000)⟩⟩, ⟨.polynomial 30, [34, 52, 13, 59, 57, 42, 78], ⟨79, true, (88813/500000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (88813/500000)⟩, ⟨168, true, (42663/200000)⟩, ⟨468, true, (47051/250000)⟩, ⟨256, true, (130741/1000000)⟩, ⟨78, true, (124541/500000)⟩, ⟨46, true, (105003/500000)⟩, ⟨129, true, (95323/1000000)⟩, ⟨479, true, (21661/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨79, true, (88813/500000)⟩, ⟨168, true, (42663/200000)⟩, ⟨468, true, (47051/250000)⟩, ⟨256, true, (130741/1000000)⟩, ⟨78, true, (124541/500000)⟩, ⟨46, true, (105003/500000)⟩, ⟨129, true, (95323/1000000)⟩, ⟨479, true, (21661/200000)⟩, ⟨178, true, (84457/500000)⟩, ⟨578, true, (21331/125000)⟩, ⟨157, true, (113257/1000000)⟩, ⟨357, true, (96339/500000)⟩, ⟨16, true, (180811/1000000)⟩, ⟨139, true, (17847/100000)⟩, ⟨356, true, (201569/1000000)⟩, ⟨378, true, (74553/500000)⟩, ⟨138, true, (53537/200000)⟩, ⟨346, true, (86131/500000)⟩, ⟨358, true, (64617/500000)⟩, ⟨126, true, (8273/50000)⟩, ⟨134, true, (131653/200000)⟩, ⟨278, true, (47557/125000)⟩, ⟨128, true, (46919/100000)⟩, ⟨56, true, (46613/125000)⟩, ⟨14, true, (46023/125000)⟩, ⟨25, true, (11891/31250)⟩, ⟨35, true, (73089/100000)⟩, ⟨27, true, (12157/62500)⟩, ⟨37, true, (79201/200000)⟩, ⟨137, true, (10513/40000)⟩, ⟨17, true, (22773/125000)⟩, ⟨579, true, (134419/1000000)⟩, ⟨478, true, (180547/1000000)⟩, ⟨179, true, (20411/200000)⟩, ⟨248, true, (14937/40000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 26, 30, 31, 34, 35, 36, 39, 40, 42, 43, 44, 53, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 31, [26, 59, 18, 0, 81, 31, 52], ⟨379, true, (154349/1000000)⟩⟩, ⟨.polynomial 68, [75, 60, 23, 8, 35, 34, 41], ⟨279, true, (26/125)⟩⟩, ⟨.polynomial 69, [84, 7, 19], ⟨34, true, (118817/250000)⟩⟩, ⟨.polynomial 91, [59, 85, 26], ⟨356, false, (401183/1000000)⟩⟩, ⟨.polynomial 35, [86, 16, 70], ⟨13, true, (366811/1000000)⟩⟩, ⟨.polynomial 78, [83, 9, 14], ⟨58, true, (51273/100000)⟩⟩, ⟨.polynomial 43, [79, 77, 8], ⟨248, true, (93551/250000)⟩⟩, ⟨.polynomial 46, [26, 78, 8], ⟨128, true, (18871/40000)⟩⟩]
def state47 : List Endpoint := [⟨128, true, (18871/40000)⟩, ⟨248, true, (93551/250000)⟩, ⟨58, true, (51273/100000)⟩, ⟨13, true, (366811/1000000)⟩, ⟨356, false, (401183/1000000)⟩, ⟨34, true, (118817/250000)⟩, ⟨279, true, (26/125)⟩, ⟨379, true, (154349/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [19, 7, 39], ⟨359, true, (240723/500000)⟩⟩, ⟨.polynomial 49, [50, 8, 45], ⟨139, false, (112973/250000)⟩⟩, ⟨.polynomial 51, [42, 17, 69], ⟨489, true, (95463/250000)⟩⟩, ⟨.polynomial 82, [21, 20, 19], ⟨158, true, (452819/1000000)⟩⟩, ⟨.polynomial 70, [39, 57], ⟨29, true, (31577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 24, 91, 41, 90, 26, 73], ⟨179, true, (102167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 80, 26, 96, 11, 34], ⟨346, true, (86293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 81, 27, 97, 9, 33, 3], ⟨568, true, (236891/1000000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (236891/1000000)⟩, ⟨346, true, (86293/500000)⟩, ⟨179, true, (102167/1000000)⟩, ⟨29, true, (31577/250000)⟩, ⟨158, true, (452819/1000000)⟩, ⟨489, true, (95463/250000)⟩, ⟨139, false, (112973/250000)⟩, ⟨359, true, (240723/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 81, 92, 98, 46, 45, 24], ⟨167, true, (47813/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [70, 78, 47, 96, 101, 90, 36], ⟨267, true, (51283/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 3, 91, 93, 90, 29, 82], ⟨567, true, (13443/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 85, 38, 94, 40, 34, 27], ⟨678, true, (46371/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [68, 22, 91, 93, 94, 12], ⟨126, true, (5183/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [67, 52, 19, 93, 14, 84, 10], ⟨478, true, (180967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 83, 51, 91, 13, 84, 82], ⟨579, true, (67273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 30, 22, 92, 18, 47, 100], ⟨17, true, (91409/500000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (91409/500000)⟩, ⟨579, true, (67273/500000)⟩, ⟨478, true, (180967/1000000)⟩, ⟨126, true, (5183/31250)⟩, ⟨678, true, (46371/250000)⟩, ⟨567, true, (13443/125000)⟩, ⟨267, true, (51283/500000)⟩, ⟨167, true, (47813/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [63, 83, 31, 2, 98, 16, 30], ⟨127, true, (235359/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [64, 84, 32, 3, 45, 41, 38], ⟨137, true, (264161/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 34, 35, 36, 52, 21, 107], ⟨37, true, (79473/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 35, 36, 37, 50, 39, 103], ⟨67, true, (173709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 36, 37, 38, 42, 94, 93], ⟨367, true, (116771/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 88, 6, 38, 54, 112, 16], ⟨27, true, (48941/250000)⟩⟩, ⟨.polynomial 53, [1, 11], ⟨35, true, (146233/200000)⟩⟩, ⟨.polynomial 0, [1, 109, 103], ⟨25, true, (95441/250000)⟩⟩]
def state50 : List Endpoint := [⟨25, true, (95441/250000)⟩, ⟨35, true, (146233/200000)⟩, ⟨27, true, (48941/250000)⟩, ⟨367, true, (116771/1000000)⟩, ⟨67, true, (173709/1000000)⟩, ⟨37, true, (79473/200000)⟩, ⟨137, true, (264161/1000000)⟩, ⟨127, true, (235359/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨25, true, (95441/250000)⟩, ⟨35, true, (146233/200000)⟩, ⟨27, true, (48941/250000)⟩, ⟨367, true, (116771/1000000)⟩, ⟨67, true, (173709/1000000)⟩, ⟨37, true, (79473/200000)⟩, ⟨137, true, (264161/1000000)⟩, ⟨127, true, (235359/1000000)⟩, ⟨17, true, (91409/500000)⟩, ⟨579, true, (67273/500000)⟩, ⟨478, true, (180967/1000000)⟩, ⟨126, true, (5183/31250)⟩, ⟨678, true, (46371/250000)⟩, ⟨567, true, (13443/125000)⟩, ⟨267, true, (51283/500000)⟩, ⟨167, true, (47813/250000)⟩, ⟨568, true, (236891/1000000)⟩, ⟨346, true, (86293/500000)⟩, ⟨179, true, (102167/1000000)⟩, ⟨29, true, (31577/250000)⟩, ⟨139, false, (112973/250000)⟩, ⟨248, true, (93551/250000)⟩, ⟨58, true, (51273/100000)⟩, ⟨13, true, (366811/1000000)⟩, ⟨356, false, (401183/1000000)⟩, ⟨279, true, (26/125)⟩, ⟨379, true, (154349/1000000)⟩, ⟨168, true, (42663/200000)⟩, ⟨256, true, (130741/1000000)⟩, ⟨78, true, (124541/500000)⟩, ⟨46, true, (105003/500000)⟩, ⟨178, true, (84457/500000)⟩, ⟨157, true, (113257/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 26, 27, 28, 30, 31, 33, 35, 36, 37, 40, 42, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 72, [80, 30, 17], ⟨34, true, (59449/125000)⟩⟩, ⟨.polynomial 54, [78, 9, 60], ⟨14, true, (184409/500000)⟩⟩, ⟨.polynomial 79, [78, 6, 15], ⟨56, true, (374253/1000000)⟩⟩, ⟨.polynomial 55, [76, 17, 6], ⟨237, true, (312337/1000000)⟩⟩, ⟨.polynomial 83, [32, 73, 20], ⟨258, true, (57579/125000)⟩⟩, ⟨.polynomial 84, [75, 30, 14], ⟨259, true, (217773/500000)⟩⟩, ⟨.polynomial 57, [17, 75, 33], ⟨128, true, (472171/1000000)⟩⟩, ⟨.polynomial 58, [21, 76, 19], ⟨278, true, (7621/20000)⟩⟩]
def state51 : List Endpoint := [⟨278, true, (7621/20000)⟩, ⟨128, true, (472171/1000000)⟩, ⟨259, true, (217773/500000)⟩, ⟨258, true, (57579/125000)⟩, ⟨237, true, (312337/1000000)⟩, ⟨56, true, (374253/1000000)⟩, ⟨14, true, (184409/500000)⟩, ⟨34, true, (59449/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [75, 14, 67], ⟨134, true, (659601/1000000)⟩⟩, ⟨.polynomial 85, [68, 19, 40], ⟨148, true, (442881/1000000)⟩⟩, ⟨.polynomial 73, [42, 23, 25], ⟨156, true, (412053/1000000)⟩⟩, ⟨.polynomial 4, [83, 80, 82, 4, 57], ⟨126, true, (165917/1000000)⟩⟩, ⟨.polynomial 5, [13, 78, 91, 80, 67], ⟨358, true, (64633/500000)⟩⟩, ⟨.polynomial 6, [12, 77, 93, 4, 66], ⟨346, true, (172839/1000000)⟩⟩, ⟨.polynomial 7, [37, 80, 93, 5, 69], ⟨138, true, (268349/1000000)⟩⟩, ⟨.polynomial 8, [20, 81, 94, 82, 70], ⟨378, true, (74631/500000)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (74631/500000)⟩, ⟨138, true, (268349/1000000)⟩, ⟨346, true, (172839/1000000)⟩, ⟨358, true, (64633/500000)⟩, ⟨126, true, (165917/1000000)⟩, ⟨156, true, (412053/1000000)⟩, ⟨148, true, (442881/1000000)⟩, ⟨134, true, (659601/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 10, [17, 80, 96, 81, 69], ⟨356, true, (201611/1000000)⟩⟩, ⟨.polynomial 86, [17, 78, 95, 12, 67], ⟨245, true, (197121/1000000)⟩⟩, ⟨.polynomial 11, [41, 76, 93, 83, 38], ⟨15, true, (19753/100000)⟩⟩, ⟨.polynomial 74, [42, 37, 94, 25, 68], ⟨139, true, (179477/1000000)⟩⟩, ⟨.polynomial 90, [100, 9, 17, 84, 44], ⟨16, true, (182277/1000000)⟩⟩, ⟨.polynomial 12, [26, 91, 97, 17, 77], ⟨357, true, (193127/1000000)⟩⟩, ⟨.polynomial 76, [98, 29, 30, 92, 78], ⟨157, true, (28449/250000)⟩⟩, ⟨.polynomial 81, [99, 15, 52, 93, 79], ⟨578, true, (85737/500000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (85737/500000)⟩, ⟨157, true, (28449/250000)⟩, ⟨357, true, (193127/1000000)⟩, ⟨16, true, (182277/1000000)⟩, ⟨139, true, (179477/1000000)⟩, ⟨15, true, (19753/100000)⟩, ⟨245, true, (197121/1000000)⟩, ⟨356, true, (201611/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [31, 81, 16, 42, 67], ⟨178, true, (169551/1000000)⟩⟩, ⟨.polynomial 65, [92, 43, 51, 84, 64], ⟨479, true, (54223/500000)⟩⟩, ⟨.polynomial 87, [45, 84, 101, 20, 59], ⟨129, true, (47909/500000)⟩⟩, ⟨.polynomial 66, [9, 101, 88, 109, 48, 24, 72], ⟨46, true, (8443/40000)⟩⟩, ⟨.polynomial 88, [18, 33, 13, 105, 94, 36, 70], ⟨78, true, (250649/1000000)⟩⟩, ⟨.polynomial 22, [97, 111, 107, 102, 30, 100, 84], ⟨256, true, (130773/1000000)⟩⟩, ⟨.polynomial 23, [101, 15, 99, 21, 51, 94, 77], ⟨468, true, (188607/1000000)⟩⟩, ⟨.polynomial 26, [18, 10, 53, 95, 110, 20, 85], ⟨168, true, (6711/31250)⟩⟩]
def state54 : List Endpoint := [⟨168, true, (6711/31250)⟩, ⟨468, true, (188607/1000000)⟩, ⟨256, true, (130773/1000000)⟩, ⟨78, true, (250649/1000000)⟩, ⟨46, true, (8443/40000)⟩, ⟨129, true, (47909/500000)⟩, ⟨479, true, (54223/500000)⟩, ⟨178, true, (169551/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 30, [33, 50, 13, 58, 55, 41, 72], ⟨79, true, (178231/1000000)⟩⟩, ⟨.polynomial 31, [34, 90, 20, 0, 112, 42, 83], ⟨379, true, (154523/1000000)⟩⟩, ⟨.polynomial 68, [106, 91, 27, 8, 55, 52, 72], ⟨279, true, (208729/1000000)⟩⟩, ⟨.polynomial 69, [115, 7, 21], ⟨34, true, (238457/500000)⟩⟩, ⟨.polynomial 91, [90, 116, 33], ⟨356, false, (199917/500000)⟩⟩, ⟨.polynomial 35, [117, 16, 101], ⟨13, true, (368277/1000000)⟩⟩, ⟨.polynomial 78, [114, 9, 14], ⟨58, true, (515123/1000000)⟩⟩, ⟨.polynomial 43, [110, 108, 8], ⟨248, true, (374607/1000000)⟩⟩]
def state55 : List Endpoint := [⟨248, true, (374607/1000000)⟩, ⟨58, true, (515123/1000000)⟩, ⟨13, true, (368277/1000000)⟩, ⟨356, false, (199917/500000)⟩, ⟨34, true, (238457/500000)⟩, ⟨279, true, (208729/1000000)⟩, ⟨379, true, (154523/1000000)⟩, ⟨79, true, (178231/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨248, true, (374607/1000000)⟩, ⟨58, true, (515123/1000000)⟩, ⟨13, true, (368277/1000000)⟩, ⟨356, false, (199917/500000)⟩, ⟨34, true, (238457/500000)⟩, ⟨279, true, (208729/1000000)⟩, ⟨379, true, (154523/1000000)⟩, ⟨168, true, (6711/31250)⟩, ⟨468, true, (188607/1000000)⟩, ⟨256, true, (130773/1000000)⟩, ⟨78, true, (250649/1000000)⟩, ⟨46, true, (8443/40000)⟩, ⟨129, true, (47909/500000)⟩, ⟨479, true, (54223/500000)⟩, ⟨178, true, (169551/1000000)⟩, ⟨578, true, (85737/500000)⟩, ⟨157, true, (28449/250000)⟩, ⟨357, true, (193127/1000000)⟩, ⟨16, true, (182277/1000000)⟩, ⟨139, true, (179477/1000000)⟩, ⟨356, true, (201611/1000000)⟩, ⟨378, true, (74631/500000)⟩, ⟨138, true, (268349/1000000)⟩, ⟨358, true, (64633/500000)⟩, ⟨126, true, (165917/1000000)⟩, ⟨134, true, (659601/1000000)⟩, ⟨278, true, (7621/20000)⟩, ⟨56, true, (374253/1000000)⟩, ⟨14, true, (184409/500000)⟩, ⟨25, true, (95441/250000)⟩, ⟨35, true, (146233/200000)⟩, ⟨27, true, (48941/250000)⟩, ⟨37, true, (79473/200000)⟩, ⟨137, true, (264161/1000000)⟩, ⟨17, true, (91409/500000)⟩, ⟨579, true, (67273/500000)⟩, ⟨478, true, (180967/1000000)⟩, ⟨59, false, (272663/500000)⟩, ⟨179, false, (47236802927/250000000000)⟩, ⟨589, false, (636158427799/1000000000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 31, 32, 37, 38, 40, 41, 42, 45, 46, 48, 49, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 46, [24, 73, 7], ⟨128, true, (473669/1000000)⟩⟩, ⟨.polynomial 48, [18, 7, 36], ⟨359, true, (120549/250000)⟩⟩, ⟨.polynomial 49, [45, 8, 40], ⟨139, false, (225859/500000)⟩⟩, ⟨.polynomial 51, [39, 16, 64], ⟨489, true, (382413/1000000)⟩⟩, ⟨.polynomial 82, [20, 19, 18], ⟨158, true, (454821/1000000)⟩⟩, ⟨.polynomial 70, [36, 52], ⟨29, true, (127121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 23, 86, 38, 85, 25, 68], ⟨179, true, (4091/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 75, 25, 91, 11, 32], ⟨346, true, (2163/12500)⟩⟩]
def state56 : List Endpoint := [⟨346, true, (2163/12500)⟩, ⟨179, true, (4091/40000)⟩, ⟨29, true, (127121/1000000)⟩, ⟨158, true, (454821/1000000)⟩, ⟨489, true, (382413/1000000)⟩, ⟨139, false, (225859/500000)⟩, ⟨359, true, (120549/250000)⟩, ⟨128, true, (473669/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 76, 26, 92, 9, 31, 3], ⟨568, true, (118791/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 76, 87, 93, 43, 42, 23], ⟨167, true, (96017/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 73, 44, 91, 96, 85, 34], ⟨267, true, (51313/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 3, 86, 88, 85, 28, 77], ⟨567, true, (107609/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 80, 36, 89, 38, 33, 26], ⟨678, true, (185773/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 21, 86, 88, 89, 12], ⟨126, true, (83073/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [62, 49, 19, 88, 14, 79, 10], ⟨478, true, (181161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 78, 48, 86, 13, 79, 77], ⟨579, true, (67313/500000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (67313/500000)⟩, ⟨478, true, (181161/1000000)⟩, ⟨126, true, (83073/500000)⟩, ⟨678, true, (185773/1000000)⟩, ⟨567, true, (107609/1000000)⟩, ⟨267, true, (51313/500000)⟩, ⟨167, true, (96017/500000)⟩, ⟨568, true, (118791/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 29, 22, 87, 18, 44, 95], ⟨17, true, (91623/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [58, 78, 30, 2, 93, 16, 29], ⟨127, true, (29513/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [59, 79, 31, 3, 43, 40, 37], ⟨137, true, (132589/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 33, 34, 35, 49, 21, 102], ⟨37, true, (398219/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [60, 34, 35, 36, 47, 38, 98], ⟨67, true, (2729/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 35, 36, 37, 41, 89, 88], ⟨367, true, (11687/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [61, 83, 6, 37, 51, 107, 16], ⟨27, true, (24561/125000)⟩⟩, ⟨.polynomial 53, [1, 11], ⟨35, true, (731329/1000000)⟩⟩]
def state58 : List Endpoint := [⟨35, true, (731329/1000000)⟩, ⟨27, true, (24561/125000)⟩, ⟨367, true, (11687/100000)⟩, ⟨67, true, (2729/15625)⟩, ⟨37, true, (398219/1000000)⟩, ⟨137, true, (132589/500000)⟩, ⟨127, true, (29513/125000)⟩, ⟨17, true, (91623/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨35, true, (731329/1000000)⟩, ⟨27, true, (24561/125000)⟩, ⟨367, true, (11687/100000)⟩, ⟨67, true, (2729/15625)⟩, ⟨37, true, (398219/1000000)⟩, ⟨137, true, (132589/500000)⟩, ⟨127, true, (29513/125000)⟩, ⟨17, true, (91623/500000)⟩, ⟨579, true, (67313/500000)⟩, ⟨478, true, (181161/1000000)⟩, ⟨126, true, (83073/500000)⟩, ⟨678, true, (185773/1000000)⟩, ⟨567, true, (107609/1000000)⟩, ⟨267, true, (51313/500000)⟩, ⟨167, true, (96017/500000)⟩, ⟨568, true, (118791/500000)⟩, ⟨346, true, (2163/12500)⟩, ⟨179, true, (4091/40000)⟩, ⟨29, true, (127121/1000000)⟩, ⟨139, false, (225859/500000)⟩, ⟨248, true, (374607/1000000)⟩, ⟨58, true, (515123/1000000)⟩, ⟨13, true, (368277/1000000)⟩, ⟨356, false, (199917/500000)⟩, ⟨279, true, (208729/1000000)⟩, ⟨379, true, (154523/1000000)⟩, ⟨168, true, (6711/31250)⟩, ⟨256, true, (130773/1000000)⟩, ⟨78, true, (250649/1000000)⟩, ⟨46, true, (8443/40000)⟩, ⟨178, true, (169551/1000000)⟩, ⟨157, true, (28449/250000)⟩, ⟨59, false, (272663/500000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨258, false, (197830332937/250000000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨345, true, (132913/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 38, 40, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 0, [1, 73, 67], ⟨25, true, (47811/125000)⟩⟩, ⟨.polynomial 72, [78, 30, 17], ⟨34, true, (95423/200000)⟩⟩, ⟨.polynomial 54, [76, 9, 58], ⟨14, true, (184623/500000)⟩⟩, ⟨.polynomial 79, [76, 6, 15], ⟨56, true, (75053/200000)⟩⟩, ⟨.polynomial 55, [74, 17, 6], ⟨237, true, (19531/62500)⟩⟩, ⟨.polynomial 83, [32, 71, 20], ⟨258, true, (92271/200000)⟩⟩, ⟨.polynomial 84, [73, 30, 14], ⟨259, true, (87271/200000)⟩⟩, ⟨.polynomial 57, [17, 73, 33], ⟨128, true, (236949/500000)⟩⟩]
def state59 : List Endpoint := [⟨128, true, (236949/500000)⟩, ⟨259, true, (87271/200000)⟩, ⟨258, true, (92271/200000)⟩, ⟨237, true, (19531/62500)⟩, ⟨56, true, (75053/200000)⟩, ⟨14, true, (184623/500000)⟩, ⟨34, true, (95423/200000)⟩, ⟨25, true, (47811/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [21, 74, 19], ⟨278, true, (381399/1000000)⟩⟩, ⟨.polynomial 59, [73, 14, 65], ⟨134, true, (330309/500000)⟩⟩, ⟨.polynomial 85, [66, 19, 40], ⟨148, true, (6933/15625)⟩⟩, ⟨.polynomial 73, [42, 23, 25], ⟨156, true, (413439/1000000)⟩⟩, ⟨.polynomial 4, [81, 78, 80, 4, 55], ⟨126, true, (166181/1000000)⟩⟩, ⟨.polynomial 5, [13, 76, 89, 78, 65], ⟨358, true, (25857/200000)⟩⟩, ⟨.polynomial 6, [12, 75, 91, 4, 64], ⟨346, true, (86613/500000)⟩⟩, ⟨.polynomial 7, [37, 78, 91, 5, 67], ⟨138, true, (53773/200000)⟩⟩]
def state60 : List Endpoint := [⟨138, true, (53773/200000)⟩, ⟨346, true, (86613/500000)⟩, ⟨358, true, (25857/200000)⟩, ⟨126, true, (166181/1000000)⟩, ⟨156, true, (413439/1000000)⟩, ⟨148, true, (6933/15625)⟩, ⟨134, true, (330309/500000)⟩, ⟨278, true, (381399/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 8, [20, 79, 92, 80, 68], ⟨378, true, (149359/1000000)⟩⟩, ⟨.polynomial 10, [17, 78, 94, 79, 67], ⟨356, true, (50409/250000)⟩⟩, ⟨.polynomial 86, [17, 76, 93, 12, 65], ⟨245, true, (49361/250000)⟩⟩, ⟨.polynomial 11, [41, 74, 91, 81, 38], ⟨15, true, (49477/250000)⟩⟩, ⟨.polynomial 74, [42, 37, 92, 25, 66], ⟨139, true, (90149/500000)⟩⟩, ⟨.polynomial 90, [98, 9, 17, 82, 44], ⟨16, true, (183449/1000000)⟩⟩, ⟨.polynomial 12, [26, 89, 95, 17, 75], ⟨357, true, (193403/1000000)⟩⟩, ⟨.polynomial 76, [96, 29, 30, 90, 76], ⟨157, true, (22823/200000)⟩⟩]
def state61 : List Endpoint := [⟨157, true, (22823/200000)⟩, ⟨357, true, (193403/1000000)⟩, ⟨16, true, (183449/1000000)⟩, ⟨139, true, (90149/500000)⟩, ⟨15, true, (49477/250000)⟩, ⟨245, true, (49361/250000)⟩, ⟨356, true, (50409/250000)⟩, ⟨378, true, (149359/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 81, [97, 15, 52, 91, 77], ⟨578, true, (42999/250000)⟩⟩, ⟨.polynomial 64, [31, 79, 16, 42, 65], ⟨178, true, (169959/1000000)⟩⟩, ⟨.polynomial 65, [90, 43, 51, 82, 62], ⟨479, true, (108563/1000000)⟩⟩, ⟨.polynomial 87, [45, 82, 99, 20, 59], ⟨129, true, (19219/200000)⟩⟩, ⟨.polynomial 66, [9, 99, 86, 106, 48, 24, 70], ⟨46, true, (105891/500000)⟩⟩, ⟨.polynomial 88, [18, 33, 13, 103, 92, 36, 68], ⟨78, true, (50313/200000)⟩⟩, ⟨.polynomial 23, [98, 14, 96, 20, 50, 91, 74], ⟨468, true, (188887/1000000)⟩⟩, ⟨.polynomial 26, [17, 9, 52, 92, 107, 19, 82], ⟨168, true, (215633/1000000)⟩⟩]
def state62 : List Endpoint := [⟨168, true, (215633/1000000)⟩, ⟨468, true, (188887/1000000)⟩, ⟨78, true, (50313/200000)⟩, ⟨46, true, (105891/500000)⟩, ⟨129, true, (19219/200000)⟩, ⟨479, true, (108563/1000000)⟩, ⟨178, true, (169959/1000000)⟩, ⟨578, true, (42999/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨168, true, (215633/1000000)⟩, ⟨468, true, (188887/1000000)⟩, ⟨78, true, (50313/200000)⟩, ⟨46, true, (105891/500000)⟩, ⟨129, true, (19219/200000)⟩, ⟨479, true, (108563/1000000)⟩, ⟨178, true, (169959/1000000)⟩, ⟨578, true, (42999/250000)⟩, ⟨157, true, (22823/200000)⟩, ⟨357, true, (193403/1000000)⟩, ⟨16, true, (183449/1000000)⟩, ⟨139, true, (90149/500000)⟩, ⟨15, true, (49477/250000)⟩, ⟨356, true, (50409/250000)⟩, ⟨378, true, (149359/1000000)⟩, ⟨138, true, (53773/200000)⟩, ⟨346, true, (86613/500000)⟩, ⟨358, true, (25857/200000)⟩, ⟨126, true, (166181/1000000)⟩, ⟨134, true, (330309/500000)⟩, ⟨278, true, (381399/1000000)⟩, ⟨128, true, (236949/500000)⟩, ⟨56, true, (75053/200000)⟩, ⟨14, true, (184623/500000)⟩, ⟨35, true, (731329/1000000)⟩, ⟨37, true, (398219/1000000)⟩, ⟨137, true, (132589/500000)⟩, ⟨17, true, (91623/500000)⟩, ⟨579, true, (67313/500000)⟩, ⟨478, true, (181161/1000000)⟩, ⟨179, true, (4091/40000)⟩, ⟨248, true, (374607/1000000)⟩, ⟨13, true, (368277/1000000)⟩, ⟨379, true, (154523/1000000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨135, false, (867087/1000000)⟩, ⟨349, false, (160611198639/200000000000)⟩, ⟨134, false, (217379324697/250000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨234, false, (637368774003/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨58, false, (416039739463/500000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨38, false, (111552330519/250000000000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 24, 28, 29, 32, 36, 37, 39, 40, 41, 49, 52, 54, 57, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 30, [24, 30, 12, 33, 32, 28, 38], ⟨79, true, (17871/100000)⟩⟩, ⟨.polynomial 31, [25, 55, 18, 0, 75, 29, 48], ⟨379, true, (154647/1000000)⟩⟩, ⟨.polynomial 68, [70, 56, 23, 7, 33, 32, 38], ⟨279, true, (26149/125000)⟩⟩, ⟨.polynomial 69, [78, 6, 19], ⟨34, true, (59751/125000)⟩⟩, ⟨.polynomial 91, [55, 79, 26], ⟨356, false, (199411/500000)⟩⟩, ⟨.polynomial 35, [80, 15, 66], ⟨13, true, (369449/1000000)⟩⟩, ⟨.polynomial 43, [73, 71, 7], ⟨248, true, (374887/1000000)⟩⟩, ⟨.polynomial 46, [25, 72, 7], ⟨128, true, (237407/500000)⟩⟩]
def state63 : List Endpoint := [⟨128, true, (237407/500000)⟩, ⟨248, true, (374887/1000000)⟩, ⟨13, true, (369449/1000000)⟩, ⟨356, false, (199411/500000)⟩, ⟨34, true, (59751/125000)⟩, ⟨279, true, (26149/125000)⟩, ⟨379, true, (154647/1000000)⟩, ⟨79, true, (17871/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 48, [17, 6, 36], ⟨359, true, (120669/250000)⟩⟩, ⟨.polynomial 51, [38, 14, 63], ⟨489, true, (95681/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 19, 82, 35, 81, 21, 65], ⟨179, true, (102363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [61, 72, 21, 86, 7, 30], ⟨346, true, (86681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 72, 82, 87, 39, 38, 18], ⟨167, true, (96287/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 69, 40, 86, 89, 80, 31], ⟨267, true, (102661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 2, 81, 83, 80, 23, 73], ⟨567, true, (2153/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 76, 33, 84, 35, 29, 21], ⟨678, true, (5811/31250)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (5811/31250)⟩, ⟨567, true, (2153/20000)⟩, ⟨267, true, (102661/1000000)⟩, ⟨167, true, (96287/500000)⟩, ⟨346, true, (86681/500000)⟩, ⟨179, true, (102363/1000000)⟩, ⟨489, true, (95681/250000)⟩, ⟨359, true, (120669/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [59, 17, 81, 83, 84, 8], ⟨126, true, (83161/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [59, 45, 14, 83, 10, 75, 7], ⟨478, true, (90641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 74, 44, 82, 9, 75, 73], ⟨579, true, (67339/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 24, 17, 83, 13, 42, 90], ⟨17, true, (183569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [55, 74, 25, 2, 88, 12, 24], ⟨127, true, (236559/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [56, 75, 26, 3, 40, 36, 32], ⟨137, true, (33249/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 28, 29, 30, 46, 16, 96], ⟨37, true, (12463/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 29, 30, 31, 45, 33, 93], ⟨67, true, (3507/20000)⟩⟩]
def state65 : List Endpoint := [⟨67, true, (3507/20000)⟩, ⟨37, true, (12463/31250)⟩, ⟨137, true, (33249/125000)⟩, ⟨127, true, (236559/1000000)⟩, ⟨17, true, (183569/1000000)⟩, ⟨579, true, (67339/500000)⟩, ⟨478, true, (90641/500000)⟩, ⟨126, true, (83161/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨67, true, (3507/20000)⟩, ⟨37, true, (12463/31250)⟩, ⟨137, true, (33249/125000)⟩, ⟨127, true, (236559/1000000)⟩, ⟨17, true, (183569/1000000)⟩, ⟨579, true, (67339/500000)⟩, ⟨478, true, (90641/500000)⟩, ⟨126, true, (83161/500000)⟩, ⟨678, true, (5811/31250)⟩, ⟨567, true, (2153/20000)⟩, ⟨267, true, (102661/1000000)⟩, ⟨167, true, (96287/500000)⟩, ⟨179, true, (102363/1000000)⟩, ⟨248, true, (374887/1000000)⟩, ⟨13, true, (369449/1000000)⟩, ⟨356, false, (199411/500000)⟩, ⟨379, true, (154647/1000000)⟩, ⟨168, true, (215633/1000000)⟩, ⟨78, true, (50313/200000)⟩, ⟨178, true, (169959/1000000)⟩, ⟨578, true, (42999/250000)⟩, ⟨157, true, (22823/200000)⟩, ⟨356, true, (50409/250000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨148, false, (175153443459/250000000000)⟩, ⟨137, false, (417293334243/1000000000000)⟩, ⟨279, false, (71741/200000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨248, false, (303506831949/500000000000)⟩, ⟨123, false, (642076155879/1000000000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨13, false, (122163020343/200000000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨34, false, (101613027259/125000000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (296500131187/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (302440739293/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (610776381699/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 22, 24, 26, 30, 31, 32, 37, 58, 59, 60, 61, 65, 66, 67, 68, 70, 72, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [23, 19, 20, 21, 22, 42, 41], ⟨367, true, (116933/1000000)⟩⟩, ⟨.polynomial 53, [0, 10], ⟨35, true, (731433/1000000)⟩⟩, ⟨.polynomial 79, [55, 2, 11], ⟨56, true, (47/125)⟩⟩, ⟨.polynomial 55, [53, 13, 2], ⟨237, true, (156297/500000)⟩⟩, ⟨.polynomial 57, [11, 50, 21], ⟨128, true, (94991/200000)⟩⟩, ⟨.polynomial 58, [15, 51, 13], ⟨278, true, (381613/1000000)⟩⟩, ⟨.polynomial 59, [51, 8, 45], ⟨134, true, (82679/125000)⟩⟩, ⟨.polynomial 73, [28, 16, 18], ⟨156, true, (414339/1000000)⟩⟩]
def state66 : List Endpoint := [⟨156, true, (414339/1000000)⟩, ⟨134, true, (82679/125000)⟩, ⟨278, true, (381613/1000000)⟩, ⟨128, true, (94991/200000)⟩, ⟨237, true, (156297/500000)⟩, ⟨56, true, (47/125)⟩, ⟨35, true, (731433/1000000)⟩, ⟨367, true, (116933/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 4, [57, 54, 56, 3, 37], ⟨126, true, (166343/1000000)⟩⟩, ⟨.polynomial 7, [23, 53, 64, 2, 44], ⟨138, true, (269279/1000000)⟩⟩, ⟨.polynomial 10, [8, 52, 66, 53, 43], ⟨356, true, (50413/250000)⟩⟩, ⟨.polynomial 74, [25, 23, 63, 13, 42], ⟨139, true, (90479/500000)⟩⟩, ⟨.polynomial 90, [68, 4, 9, 54, 27], ⟨16, true, (23037/125000)⟩⟩, ⟨.polynomial 12, [14, 60, 66, 9, 49], ⟨357, true, (24199/125000)⟩⟩, ⟨.polynomial 76, [67, 17, 18, 61, 50], ⟨157, true, (114327/1000000)⟩⟩, ⟨.polynomial 81, [68, 9, 33, 62, 51], ⟨578, true, (172303/1000000)⟩⟩]
def state67 : List Endpoint := [⟨578, true, (172303/1000000)⟩, ⟨157, true, (114327/1000000)⟩, ⟨357, true, (24199/125000)⟩, ⟨16, true, (23037/125000)⟩, ⟨139, true, (90479/500000)⟩, ⟨356, true, (50413/250000)⟩, ⟨138, true, (269279/1000000)⟩, ⟨126, true, (166343/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 64, [19, 53, 10, 28, 43], ⟨178, true, (170231/1000000)⟩⟩, ⟨.polynomial 65, [62, 29, 33, 56, 43], ⟨479, true, (54327/500000)⟩⟩, ⟨.polynomial 23, [66, 8, 64, 11, 31, 60, 48], ⟨468, true, (94553/500000)⟩⟩, ⟨.polynomial 68, [68, 56, 14, 1, 32, 31, 44], ⟨279, true, (41901/200000)⟩⟩, ⟨.polynomial 35, [76, 7, 62], ⟨13, true, (46287/125000)⟩⟩, ⟨.polynomial 43, [69, 67, 2], ⟨248, true, (187553/500000)⟩⟩, ⟨.polynomial 51, [28, 4, 59], ⟨489, true, (47867/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 9, 76, 24, 75, 11, 61], ⟨179, true, (102433/1000000)⟩⟩]
def state68 : List Endpoint := [⟨179, true, (102433/1000000)⟩, ⟨489, true, (47867/125000)⟩, ⟨248, true, (187553/500000)⟩, ⟨13, true, (46287/125000)⟩, ⟨279, true, (41901/200000)⟩, ⟨468, true, (94553/500000)⟩, ⟨479, true, (54327/500000)⟩, ⟨178, true, (170231/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨179, true, (102433/1000000)⟩, ⟨489, true, (47867/125000)⟩, ⟨248, true, (187553/500000)⟩, ⟨13, true, (46287/125000)⟩, ⟨279, true, (41901/200000)⟩, ⟨479, true, (54327/500000)⟩, ⟨178, true, (170231/1000000)⟩, ⟨578, true, (172303/1000000)⟩, ⟨157, true, (114327/1000000)⟩, ⟨139, true, (90479/500000)⟩, ⟨356, true, (50413/250000)⟩, ⟨138, true, (269279/1000000)⟩, ⟨126, true, (166343/1000000)⟩, ⟨134, true, (82679/125000)⟩, ⟨35, true, (731433/1000000)⟩, ⟨17, true, (183569/1000000)⟩, ⟨579, true, (67339/500000)⟩, ⟨158, false, (385732917203/500000000000)⟩, ⟨489, false, (126694238553/200000000000)⟩, ⟨259, false, (735069/1000000)⟩, ⟨17, false, (69137472747/200000000000)⟩, ⟨14, false, (140889/200000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨27, false, (341754464963/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 15, 17, 22, 28, 29, 47, 48, 52, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [21, 26, 15, 38, 41, 33, 12], ⟨267, true, (51341/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [20, 17, 5, 33, 3, 28, 2], ⟨478, true, (181369/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [20, 26, 7, 0, 15, 13, 11], ⟨137, true, (53329/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [20, 9, 10, 11, 17, 6, 42], ⟨37, true, (399223/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [21, 10, 11, 12, 14, 33, 32], ⟨367, true, (4679/40000)⟩⟩, ⟨.polynomial 55, [39, 4, 0], ⟨237, true, (312657/1000000)⟩⟩, ⟨.polynomial 74, [9, 6, 42, 3, 26], ⟨139, true, (9073/50000)⟩⟩, ⟨.polynomial 12, [3, 39, 44, 1, 30], ⟨357, true, (4843/25000)⟩⟩]
def state69 : List Endpoint := [⟨357, true, (4843/25000)⟩, ⟨139, true, (9073/50000)⟩, ⟨237, true, (312657/1000000)⟩, ⟨367, true, (4679/40000)⟩, ⟨37, true, (399223/1000000)⟩, ⟨137, true, (53329/200000)⟩, ⟨478, true, (181369/1000000)⟩, ⟨267, true, (51341/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨357, true, (4843/25000)⟩, ⟨139, true, (9073/50000)⟩, ⟨37, true, (399223/1000000)⟩, ⟨35, false, (867087/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 4, 30, 32, 33, 34, 37, 38, 39, 41, 43, 44, 45, 47, 48, 50] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [3, 0, 13, 2, 12, 1, 5], ⟨179, true, (102487/1000000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (102487/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[4]),(-1,[3])]
def factor3 : Polynomial := [(1,[5]),(-1,[3])]
def factor4 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-102487/1000000),[])]
def factor15 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[0]), ((-84523/500000),[])]
def factor17 : Polynomial := [(1,[1]), ((-66009/500000),[])]
def factor18 : Polynomial := [(-1,[0]), ((459431/1000000),[])]
def factor19 : Polynomial := [(-1,[2]), ((867087/1000000),[])]
def factor20 : Polynomial := [(1,[3]), ((-589017/1000000),[])]
def factor21 : Polynomial := [(-1,[4]), ((867087/1000000),[])]
def factor22 : Polynomial := [(-1,[5]), ((873491/1000000),[])]
def factor23 : Polynomial := [(1,[6]), ((-391977/1000000),[])]
def factor24 : Polynomial := [(-1,[8]), ((490723/1000000),[])]
def factor25 : Polynomial := [(-1,[11]), ((438123/1000000),[])]
def factor26 : Polynomial := [(-1,[10]), (1,[])]
def factor27 : Polynomial := [(-1,[3]), ((867087/1000000),[])]
def factor28 : Polynomial := [(1,[7]), ((-76349/500000),[])]
def factor29 : Polynomial := [(1,[11]), ((-41937/250000),[])]
def factor30 : Polynomial := [(-1,[9]), ((752581/1000000),[])]
def factor31 : Polynomial := [(1,[12]), ((-66009/500000),[])]
def factor32 : Polynomial := [(1,[9]), ((-121517/200000),[])]
def factor33 : Polynomial := [(1,[13]), ((-816453/1000000),[])]
def factor34 : Polynomial := [(-1,[13]), (1,[])]
def factor35 : Polynomial := [(-1,[12]), ((141943/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35], [(7,[16, 17]), (63,[18, 19]), (31,[17, 20]), (27,[16, 21]), (7,[17, 22]), (17,[18, 23]), (14,[18, 24]), (31,[17, 25]), (46,[16, 26]), (19,[19, 27]), (36,[19, 28]), (35,[19, 29]), (31,[27, 23]), (19,[20, 26]), (27,[21, 30]), (64,[22, 24]), (51,[22, 31]), (49,[24, 25]), (49,[32, 26]), (100,[24, 33]), (100,[32, 31]), (49,[26, 34]), (19,[29, 35]), (30,[25, 31]), (13,[0, 24]), (34,[1, 16]), (46,[1, 22]), (16,[2]), (1,[3]), (7,[4]), (82,[5]), (15,[6]), (27,[7]), (31,[8]), (31,[9]), (31,[10]), (19,[11]), (46,[12]), (13,[13]), (51,[14]), (49,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (102487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((102487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (84523/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (66009/500000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (459431/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (867087/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (589017/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (867087/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (873491/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (391977/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (490723/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (438123/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (867087/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (76349/500000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (41937/250000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (752581/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (66009/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (121517/200000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (816453/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (141943/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  exact weighted_false p hbox hs hstate70


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(490723/1000000),true⟩)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmppmpmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmml
