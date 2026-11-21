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

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpmpmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmmh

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

def splitBox : Box := [((61869/500000),(2369/5000)), ((4943/40000),(463247/1000000)), ((283861/500000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(438131/500000)), ((353757/1000000),(645403/1000000)), ((61869/500000),(75801/200000)), ((490723/1000000),(138551/200000)), ((213497/500000),(156589/200000)), ((184613/250000),1), ((13051/100000),(117181/250000)), ((4943/40000),(226163/500000)), ((141689/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9577207937/50000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11078772513/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4937724587/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-106278450121/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2119768291/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3669381011/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,4) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨378, false, (187270588993/500000000000)⟩, ⟨139, false, (632906791/976562500)⟩, ⟨359, false, (150307/200000)⟩, ⟨357, false, (384387/1000000)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨248, false, (130517211/200000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨235, false, (150307/200000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨45, false, (654388766761/1000000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (155100847569/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨349, true, (157745571033/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (106278450121/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (66641124303/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨245, true, (17632757007/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (86294181991/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (179163487671/500000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (6898644711/10000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,7,8) false (187270588993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((187270588993/500000000000))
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
    cap_seed hs (3,5,9) true (150307/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((150307/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (384387/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((384387/1000000))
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
    cap_seed hs (0,2,5) true (3291938447/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((3291938447/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (155100847569/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-155100847569/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,9) true (157745571033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-157745571033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (106278450121/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-106278450121/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,4,5) true (17632757007/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-17632757007/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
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
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (-1,[179, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 59, 36], ⟨125, true, (99639/250000)⟩⟩, ⟨.polynomial 1, [85, 72, 84, 73, 24], ⟨15, true, (109977/1000000)⟩⟩, ⟨.polynomial 2, [91, 64, 89, 66, 13], ⟨24, true, (42561/200000)⟩⟩, ⟨.polynomial 3, [87, 57, 83, 59, 30], ⟨358, true, (120469/1000000)⟩⟩, ⟨.polynomial 4, [89, 54, 86, 59, 29], ⟨346, true, (126431/1000000)⟩⟩, ⟨.polynomial 5, [88, 59, 85, 60, 32], ⟨138, true, (213039/1000000)⟩⟩, ⟨.polynomial 6, [86, 59, 85, 60, 33], ⟨389, true, (27629/200000)⟩⟩, ⟨.polynomial 7, [91, 57, 89, 59, 32], ⟨356, true, (174373/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (174373/1000000)⟩, ⟨389, true, (27629/200000)⟩, ⟨138, true, (213039/1000000)⟩, ⟨346, true, (126431/1000000)⟩, ⟨358, true, (120469/1000000)⟩, ⟨24, true, (42561/200000)⟩, ⟨15, true, (109977/1000000)⟩, ⟨125, true, (99639/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 68, 82, 77, 37], ⟨357, true, (859/6250)⟩⟩, ⟨.polynomial 9, [93, 43, 7, 60, 17], ⟨59, true, (21763/200000)⟩⟩, ⟨.polynomial 10, [93, 44, 81, 62, 15], ⟨15, true, (1838/15625)⟩⟩, ⟨.polynomial 10, [94, 45, 82, 63, 31], ⟨139, true, (115767/1000000)⟩⟩, ⟨.polynomial 11, [93, 72, 86, 79, 19], ⟨27, true, (33751/250000)⟩⟩, ⟨.polynomial 12, [78, 93, 57, 103, 75, 97, 40], ⟨258, true, (19051/62500)⟩⟩, ⟨.polynomial 13, [78, 96, 56, 104, 77, 97, 41], ⟨126, true, (15429/125000)⟩⟩, ⟨.polynomial 14, [79, 95, 55, 105, 77, 98, 42], ⟨128, true, (307393/1000000)⟩⟩]
def state1 : List Endpoint := [⟨128, true, (307393/1000000)⟩, ⟨126, true, (15429/125000)⟩, ⟨258, true, (19051/62500)⟩, ⟨27, true, (33751/250000)⟩, ⟨139, true, (115767/1000000)⟩, ⟨15, true, (1838/15625)⟩, ⟨59, true, (21763/200000)⟩, ⟨357, true, (859/6250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [63, 6, 46, 100, 9, 90, 35], ⟨379, true, (50141/500000)⟩⟩, ⟨.polynomial 16, [100, 80, 67, 14, 99, 81, 35], ⟨16, true, (145473/1000000)⟩⟩, ⟨.polynomial 17, [100, 79, 66, 15, 97, 81, 36], ⟨69, true, (58331/500000)⟩⟩, ⟨.polynomial 18, [49, 84, 57, 79, 58, 5, 31], ⟨478, true, (18813/200000)⟩⟩, ⟨.polynomial 19, [76, 108, 98, 88, 104, 83, 47], ⟨256, true, (123763/1000000)⟩⟩, ⟨.polynomial 20, [106, 81, 77, 8, 99, 88, 47], ⟨247, true, (146297/1000000)⟩⟩, ⟨.polynomial 21, [19, 14, 85, 106, 110, 78, 39], ⟨46, true, (15071/100000)⟩⟩, ⟨.polynomial 22, [53, 75, 54, 14, 55, 19, 29], ⟨178, true, (6177/62500)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (6177/62500)⟩, ⟨46, true, (15071/100000)⟩, ⟨247, true, (146297/1000000)⟩, ⟨256, true, (123763/1000000)⟩, ⟨478, true, (18813/200000)⟩, ⟨69, true, (58331/500000)⟩, ⟨16, true, (145473/1000000)⟩, ⟨379, true, (50141/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [87, 18, 81, 79, 86, 74, 40], ⟨468, true, (72657/500000)⟩⟩, ⟨.polynomial 24, [21, 7, 98, 75, 105, 62, 51], ⟨168, true, (72829/500000)⟩⟩, ⟨.polynomial 25, [82, 96, 104, 75, 110, 1, 53], ⟨568, true, (167771/1000000)⟩⟩, ⟨.polynomial 26, [111, 59, 16, 10, 110, 60, 35], ⟨79, true, (58441/500000)⟩⟩, ⟨.polynomial 27, [112, 58, 24, 0, 108, 61, 47], ⟨379, true, (119833/1000000)⟩⟩, ⟨.polynomial 28, [93, 59, 13, 68, 91, 61, 32], ⟨279, true, (140247/1000000)⟩⟩, ⟨.polynomial 29, [17, 104, 90], ⟨25, true, (80251/250000)⟩⟩, ⟨.polynomial 30, [113, 8, 26], ⟨34, true, (370141/1000000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (370141/1000000)⟩, ⟨25, true, (80251/250000)⟩, ⟨279, true, (140247/1000000)⟩, ⟨379, true, (119833/1000000)⟩, ⟨79, true, (58441/500000)⟩, ⟨568, true, (167771/1000000)⟩, ⟨168, true, (72829/500000)⟩, ⟨468, true, (72657/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [58, 106, 23], ⟨37, false, (64467/100000)⟩⟩, ⟨.polynomial 32, [115, 15, 83], ⟨13, true, (331473/1000000)⟩⟩, ⟨.polynomial 33, [116, 15, 82], ⟨39, true, (151331/500000)⟩⟩, ⟨.polynomial 34, [111, 7, 74], ⟨49, true, (151441/500000)⟩⟩, ⟨.polynomial 35, [104, 99, 31], ⟨234, true, (312431/1000000)⟩⟩, ⟨.polynomial 36, [105, 16, 29], ⟨235, true, (12223/31250)⟩⟩, ⟨.polynomial 37, [101, 95, 13], ⟨248, true, (165657/500000)⟩⟩, ⟨.polynomial 38, [18, 96, 12], ⟨258, true, (192267/500000)⟩⟩]
def state4 : List Endpoint := [⟨258, true, (192267/500000)⟩, ⟨248, true, (165657/500000)⟩, ⟨235, true, (12223/31250)⟩, ⟨234, true, (312431/1000000)⟩, ⟨49, true, (151441/500000)⟩, ⟨39, true, (151331/500000)⟩, ⟨13, true, (331473/1000000)⟩, ⟨37, false, (64467/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨258, true, (192267/500000)⟩, ⟨248, true, (165657/500000)⟩, ⟨235, true, (12223/31250)⟩, ⟨234, true, (312431/1000000)⟩, ⟨49, true, (151441/500000)⟩, ⟨39, true, (151331/500000)⟩, ⟨13, true, (331473/1000000)⟩, ⟨37, false, (64467/100000)⟩, ⟨34, true, (370141/1000000)⟩, ⟨25, true, (80251/250000)⟩, ⟨279, true, (140247/1000000)⟩, ⟨379, true, (119833/1000000)⟩, ⟨79, true, (58441/500000)⟩, ⟨168, true, (72829/500000)⟩, ⟨178, true, (6177/62500)⟩, ⟨46, true, (15071/100000)⟩, ⟨247, true, (146297/1000000)⟩, ⟨256, true, (123763/1000000)⟩, ⟨478, true, (18813/200000)⟩, ⟨16, true, (145473/1000000)⟩, ⟨126, true, (15429/125000)⟩, ⟨27, true, (33751/250000)⟩, ⟨139, true, (115767/1000000)⟩, ⟨357, true, (859/6250)⟩, ⟨356, true, (174373/1000000)⟩, ⟨138, true, (213039/1000000)⟩, ⟨358, true, (120469/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨378, false, (187270588993/500000000000)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨248, false, (130517211/200000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨45, false, (654388766761/1000000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (155100847569/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (106278450121/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 25, 27, 28, 31, 32, 34, 36, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 79, 81, 83, 84, 85, 86, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 103, 104, 106, 108, 110, 111, 114, 115, 116, 117, 118, 120, 121, 122, 124, 126, 127, 128, 129, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [76, 10, 56], ⟨259, true, (326247/1000000)⟩⟩, ⟨.polynomial 40, [21, 74, 14], ⟨128, true, (36209/100000)⟩⟩, ⟨.polynomial 41, [25, 13, 58], ⟨359, true, (350273/1000000)⟩⟩, ⟨.polynomial 42, [64, 21, 17], ⟨148, true, (285897/1000000)⟩⟩, ⟨.polynomial 43, [22, 64, 58], ⟨489, true, (56013/200000)⟩⟩, ⟨.polynomial 44, [4, 58], ⟨59, true, (116279/1000000)⟩⟩, ⟨.polynomial 45, [97, 54], ⟨58, true, (37453/100000)⟩⟩, ⟨.polynomial 46, [13, 14], ⟨17, true, (61293/500000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (61293/500000)⟩, ⟨58, true, (37453/100000)⟩, ⟨59, true, (116279/1000000)⟩, ⟨489, true, (56013/200000)⟩, ⟨148, true, (285897/1000000)⟩, ⟨359, true, (350273/1000000)⟩, ⟨128, true, (36209/100000)⟩, ⟨259, true, (326247/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [33, 40], ⟨137, true, (135041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 85, 92, 30, 100, 11], ⟨357, true, (153279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 86, 93, 31, 3, 10], ⟨578, true, (5361/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 84, 92, 105, 23, 21, 65], ⟨679, true, (5349/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 36, 96, 102, 94, 34, 69], ⟨169, true, (50129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 3, 96, 102, 95, 35, 70], ⟨179, true, (95419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 82, 33, 104, 22, 85], ⟨346, true, (1281/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 83, 34, 105, 102, 87, 80], ⟨456, true, (146313/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (146313/1000000)⟩, ⟨346, true, (1281/10000)⟩, ⟨179, true, (95419/1000000)⟩, ⟨169, true, (50129/500000)⟩, ⟨679, true, (5349/50000)⟩, ⟨578, true, (5361/50000)⟩, ⟨357, true, (153279/1000000)⟩, ⟨137, true, (135041/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 83, 97, 106, 102, 87, 12], ⟨146, true, (331303/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [63, 81, 100, 102, 111, 94, 34], ⟨267, true, (97371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [64, 82, 101, 103, 111, 19, 18], ⟨278, true, (37679/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [64, 80, 11, 104, 107, 89, 44], ⟨378, true, (130821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [62, 5, 97, 100, 29, 111, 107], ⟨56, true, (69173/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 6, 98, 101, 116, 27, 107], ⟨16, true, (153023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [64, 7, 99, 102, 114, 27, 26], ⟨69, true, (76163/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 8, 100, 103, 99, 13, 87], ⟨567, true, (101523/1000000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (101523/1000000)⟩, ⟨69, true, (76163/500000)⟩, ⟨16, true, (153023/1000000)⟩, ⟨56, true, (69173/200000)⟩, ⟨378, true, (130821/1000000)⟩, ⟨278, true, (37679/125000)⟩, ⟨267, true, (97371/1000000)⟩, ⟨146, true, (331303/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 92, 44, 104, 25, 94, 20], ⟨468, true, (19237/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [66, 93, 45, 105, 25, 51, 83], ⟨568, true, (92277/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 94, 46, 106, 7, 6, 40], ⟨678, true, (133439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [67, 88, 102, 43, 26, 89, 84], ⟨579, true, (117759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [67, 3, 101, 105, 106, 26], ⟨126, true, (128121/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [67, 88, 104, 105, 32, 101, 100], ⟨347, true, (192551/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 89, 105, 106, 107, 14, 13], ⟨467, true, (133641/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [68, 3, 41, 107, 32, 94, 26], ⟨478, true, (15349/100000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (15349/100000)⟩, ⟨467, true, (133641/1000000)⟩, ⟨347, true, (192551/1000000)⟩, ⟨126, true, (128121/1000000)⟩, ⟨579, true, (117759/1000000)⟩, ⟨678, true, (133439/1000000)⟩, ⟨568, true, (92277/500000)⟩, ⟨468, true, (19237/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (15349/100000)⟩, ⟨467, true, (133641/1000000)⟩, ⟨347, true, (192551/1000000)⟩, ⟨126, true, (128121/1000000)⟩, ⟨678, true, (133439/1000000)⟩, ⟨568, true, (92277/500000)⟩, ⟨468, true, (19237/125000)⟩, ⟨567, true, (101523/1000000)⟩, ⟨69, true, (76163/500000)⟩, ⟨16, true, (153023/1000000)⟩, ⟨56, true, (69173/200000)⟩, ⟨267, true, (97371/1000000)⟩, ⟨146, true, (331303/1000000)⟩, ⟨346, true, (1281/10000)⟩, ⟨179, true, (95419/1000000)⟩, ⟨169, true, (50129/500000)⟩, ⟨679, true, (5349/50000)⟩, ⟨578, true, (5361/50000)⟩, ⟨137, true, (135041/1000000)⟩, ⟨59, true, (116279/1000000)⟩, ⟨359, true, (350273/1000000)⟩, ⟨235, true, (12223/31250)⟩, ⟨39, true, (151331/500000)⟩, ⟨13, true, (331473/1000000)⟩, ⟨25, true, (80251/250000)⟩, ⟨379, true, (119833/1000000)⟩, ⟨168, true, (72829/500000)⟩, ⟨178, true, (6177/62500)⟩, ⟨46, true, (15071/100000)⟩, ⟨256, true, (123763/1000000)⟩, ⟨139, true, (115767/1000000)⟩, ⟨356, true, (174373/1000000)⟩, ⟨138, true, (213039/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (106278450121/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 23, 26, 29, 34, 37, 38, 41, 43, 45, 46, 47, 49, 54, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 62, 18, 2, 20, 63, 59], ⟨579, true, (4813/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 62, 26, 3, 24, 87, 84], ⟨17, true, (36791/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [38, 59, 63, 2, 14, 28, 17], ⟨167, true, (8611/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [37, 60, 2, 20, 27, 95, 94], ⟨27, true, (78089/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [38, 61, 3, 21, 94, 92, 26], ⟨37, true, (338623/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 62, 4, 22, 75, 37, 35], ⟨137, true, (7601/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [40, 63, 5, 23, 37, 74, 73], ⟨367, true, (103969/1000000)⟩⟩, ⟨.polynomial 48, [97, 58], ⟨58, true, (1763/4000)⟩⟩]
def state9 : List Endpoint := [⟨58, true, (1763/4000)⟩, ⟨367, true, (103969/1000000)⟩, ⟨137, true, (7601/40000)⟩, ⟨37, true, (338623/1000000)⟩, ⟨27, true, (78089/500000)⟩, ⟨167, true, (8611/62500)⟩, ⟨17, true, (36791/250000)⟩, ⟨579, true, (4813/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [1, 15], ⟨35, true, (356171/500000)⟩⟩, ⟨.polynomial 50, [5, 93, 86], ⟨25, true, (171089/500000)⟩⟩, ⟨.polynomial 51, [99, 38, 23], ⟨34, true, (37181/100000)⟩⟩, ⟨.polynomial 52, [100, 20, 80], ⟨13, true, (339023/1000000)⟩⟩, ⟨.polynomial 53, [101, 20, 79], ⟨39, true, (169163/500000)⟩⟩, ⟨.polynomial 54, [98, 11, 75], ⟨14, true, (83291/250000)⟩⟩, ⟨.polynomial 55, [95, 25, 7], ⟨237, true, (14717/50000)⟩⟩, ⟨.polynomial 56, [93, 89, 21], ⟨248, true, (42487/125000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (42487/125000)⟩, ⟨237, true, (14717/50000)⟩, ⟨14, true, (83291/250000)⟩, ⟨39, true, (169163/500000)⟩, ⟨13, true, (339023/1000000)⟩, ⟨34, true, (37181/100000)⟩, ⟨25, true, (171089/500000)⟩, ⟨35, true, (356171/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [45, 90, 21], ⟨258, true, (401317/1000000)⟩⟩, ⟨.polynomial 58, [20, 91, 43], ⟨128, true, (366779/1000000)⟩⟩, ⟨.polynomial 59, [29, 92, 22], ⟨278, true, (32381/100000)⟩⟩, ⟨.polynomial 60, [81, 20, 16], ⟨146, true, (364417/1000000)⟩⟩, ⟨.polynomial 61, [82, 20, 47], ⟨148, true, (172661/500000)⟩⟩, ⟨.polynomial 62, [21, 82, 78], ⟨489, true, (33949/100000)⟩⟩, ⟨.polynomial 63, [82, 29, 19], ⟨156, true, (332299/1000000)⟩⟩, ⟨.polynomial 64, [30, 22, 39], ⟨569, true, (82207/250000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (82207/250000)⟩, ⟨156, true, (332299/1000000)⟩, ⟨489, true, (33949/100000)⟩, ⟨148, true, (172661/500000)⟩, ⟨146, true, (364417/1000000)⟩, ⟨278, true, (32381/100000)⟩, ⟨128, true, (366779/1000000)⟩, ⟨258, true, (401317/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [15, 107, 12, 43, 74], ⟨15, true, (64213/500000)⟩⟩, ⟨.polynomial 2, [119, 9, 117, 104, 66], ⟨24, true, (109831/500000)⟩⟩, ⟨.polynomial 3, [17, 97, 114, 99, 80], ⟨358, true, (122537/1000000)⟩⟩, ⟨.polynomial 7, [18, 96, 116, 97, 79], ⟨356, true, (44241/250000)⟩⟩, ⟨.polynomial 65, [16, 1, 116, 98, 81], ⟨138, true, (109937/500000)⟩⟩, ⟨.polynomial 8, [20, 106, 113, 50, 85], ⟨357, true, (15587/100000)⟩⟩, ⟨.polynomial 10, [18, 89, 113, 100, 78], ⟨139, true, (124243/1000000)⟩⟩, ⟨.polynomial 13, [110, 120, 11, 126, 109, 19, 85], ⟨126, true, (139827/1000000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (139827/1000000)⟩, ⟨139, true, (124243/1000000)⟩, ⟨357, true, (15587/100000)⟩, ⟨138, true, (109937/500000)⟩, ⟨356, true, (44241/250000)⟩, ⟨358, true, (122537/1000000)⟩, ⟨24, true, (109831/500000)⟩, ⟨15, true, (64213/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨126, true, (139827/1000000)⟩, ⟨139, true, (124243/1000000)⟩, ⟨357, true, (15587/100000)⟩, ⟨138, true, (109937/500000)⟩, ⟨356, true, (44241/250000)⟩, ⟨358, true, (122537/1000000)⟩, ⟨24, true, (109831/500000)⟩, ⟨15, true, (64213/500000)⟩, ⟨569, true, (82207/250000)⟩, ⟨156, true, (332299/1000000)⟩, ⟨489, true, (33949/100000)⟩, ⟨148, true, (172661/500000)⟩, ⟨146, true, (364417/1000000)⟩, ⟨278, true, (32381/100000)⟩, ⟨128, true, (366779/1000000)⟩, ⟨258, true, (401317/1000000)⟩, ⟨248, true, (42487/125000)⟩, ⟨237, true, (14717/50000)⟩, ⟨14, true, (83291/250000)⟩, ⟨39, true, (169163/500000)⟩, ⟨13, true, (339023/1000000)⟩, ⟨34, true, (37181/100000)⟩, ⟨25, true, (171089/500000)⟩, ⟨35, true, (356171/500000)⟩, ⟨58, true, (1763/4000)⟩, ⟨137, true, (7601/40000)⟩, ⟨37, true, (338623/1000000)⟩, ⟨27, true, (78089/500000)⟩, ⟨17, true, (36791/250000)⟩, ⟨579, true, (4813/40000)⟩, ⟨478, true, (15349/100000)⟩, ⟨347, true, (192551/1000000)⟩, ⟨56, true, (69173/200000)⟩, ⟨179, true, (95419/1000000)⟩, ⟨379, true, (119833/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (106278450121/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 42, 46, 57, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 16, [20, 80, 71, 6, 90, 81, 48], ⟨16, true, (15493/100000)⟩⟩, ⟨.polynomial 66, [60, 36, 61, 80, 34, 16, 45], ⟨178, true, (111781/1000000)⟩⟩, ⟨.polynomial 19, [77, 95, 90, 85, 25, 82, 58], ⟨256, true, (125831/1000000)⟩⟩, ⟨.polynomial 20, [24, 82, 78, 30, 91, 20, 58], ⟨247, true, (77821/500000)⟩⟩, ⟨.polynomial 67, [78, 80, 16, 86, 75, 20, 47], ⟨346, true, (139771/1000000)⟩⟩, ⟨.polynomial 23, [85, 8, 81, 79, 21, 76, 52], ⟨468, true, (154879/1000000)⟩⟩, ⟨.polynomial 68, [85, 17, 19, 74, 21, 70, 52], ⟨578, true, (125217/1000000)⟩⟩, ⟨.polynomial 24, [12, 6, 31, 78, 96, 16, 62], ⟨168, true, (43619/250000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (43619/250000)⟩, ⟨578, true, (125217/1000000)⟩, ⟨468, true, (154879/1000000)⟩, ⟨346, true, (139771/1000000)⟩, ⟨247, true, (77821/500000)⟩, ⟨256, true, (125831/1000000)⟩, ⟨178, true, (111781/1000000)⟩, ⟨16, true, (15493/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [31, 41, 15, 42, 28, 37, 48], ⟨79, true, (141871/1000000)⟩⟩, ⟨.polynomial 27, [32, 68, 14, 0, 98, 38, 58], ⟨379, true, (13431/100000)⟩⟩, ⟨.polynomial 28, [91, 69, 24, 73, 26, 43, 49], ⟨279, true, (9773/62500)⟩⟩, ⟨.polynomial 69, [66, 101, 15], ⟨56, false, (302573/500000)⟩⟩, ⟨.polynomial 32, [102, 11, 83], ⟨13, true, (34093/100000)⟩⟩, ⟨.polynomial 34, [100, 4, 76], ⟨49, true, (327871/1000000)⟩⟩, ⟨.polynomial 35, [97, 94, 9], ⟨234, true, (325771/1000000)⟩⟩, ⟨.polynomial 36, [98, 12, 19], ⟨235, true, (79159/200000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (79159/200000)⟩, ⟨234, true, (325771/1000000)⟩, ⟨49, true, (327871/1000000)⟩, ⟨13, true, (34093/100000)⟩, ⟨56, false, (302573/500000)⟩, ⟨279, true, (9773/62500)⟩, ⟨379, true, (13431/100000)⟩, ⟨79, true, (141871/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [96, 92, 10], ⟨248, true, (340879/1000000)⟩⟩, ⟨.polynomial 39, [96, 6, 46], ⟨259, true, (369693/1000000)⟩⟩, ⟨.polynomial 40, [18, 94, 10], ⟨128, true, (407303/1000000)⟩⟩, ⟨.polynomial 70, [50, 9, 82], ⟨349, true, (419861/1000000)⟩⟩, ⟨.polynomial 41, [22, 10, 49], ⟨359, true, (82101/200000)⟩⟩, ⟨.polynomial 42, [85, 51, 19], ⟨148, true, (358271/1000000)⟩⟩, ⟨.polynomial 71, [84, 15, 20], ⟨158, true, (164999/500000)⟩⟩, ⟨.polynomial 72, [31, 11], ⟨59, true, (16789/125000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (16789/125000)⟩, ⟨158, true, (164999/500000)⟩, ⟨148, true, (358271/1000000)⟩, ⟨359, true, (82101/200000)⟩, ⟨349, true, (419861/1000000)⟩, ⟨128, true, (407303/1000000)⟩, ⟨259, true, (369693/1000000)⟩, ⟨248, true, (340879/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 103, 110, 51, 47, 8], ⟨357, true, (9783/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 101, 109, 118, 16, 14, 84], ⟨679, true, (5753/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 30, 58, 116, 111, 27, 87], ⟨169, true, (26337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 2, 113, 53, 112, 28, 88], ⟨179, true, (301/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [82, 99, 27, 118, 116, 103, 96], ⟨456, true, (1829/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [83, 100, 28, 119, 53, 34, 6], ⟨568, true, (196773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [83, 100, 114, 120, 48, 104, 8], ⟨146, true, (378367/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [82, 95, 59, 118, 124, 111, 31], ⟨267, true, (98787/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (98787/1000000)⟩, ⟨146, true, (378367/1000000)⟩, ⟨568, true, (196773/1000000)⟩, ⟨456, true, (1829/12500)⟩, ⟨179, true, (301/3125)⟩, ⟨169, true, (26337/250000)⟩, ⟨679, true, (5753/50000)⟩, ⟨357, true, (9783/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [83, 96, 60, 119, 121, 105, 35], ⟨378, true, (65833/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [81, 28, 113, 116, 55, 56, 121], ⟨56, true, (44213/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [82, 29, 114, 117, 128, 21, 52], ⟨16, true, (162019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [83, 30, 115, 118, 126, 54, 21], ⟨69, true, (160903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [84, 31, 116, 119, 115, 11, 103], ⟨567, true, (101983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [84, 108, 37, 120, 20, 110, 15], ⟨468, true, (165467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [85, 109, 38, 121, 51, 5, 36], ⟨678, true, (72973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [85, 103, 117, 35, 21, 104, 100], ⟨579, true, (12237/100000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (12237/100000)⟩, ⟨678, true, (72973/500000)⟩, ⟨468, true, (165467/1000000)⟩, ⟨567, true, (101983/1000000)⟩, ⟨69, true, (160903/1000000)⟩, ⟨16, true, (162019/1000000)⟩, ⟨56, true, (44213/125000)⟩, ⟨378, true, (65833/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨579, true, (12237/100000)⟩, ⟨678, true, (72973/500000)⟩, ⟨468, true, (165467/1000000)⟩, ⟨567, true, (101983/1000000)⟩, ⟨69, true, (160903/1000000)⟩, ⟨16, true, (162019/1000000)⟩, ⟨56, true, (44213/125000)⟩, ⟨267, true, (98787/1000000)⟩, ⟨146, true, (378367/1000000)⟩, ⟨568, true, (196773/1000000)⟩, ⟨456, true, (1829/12500)⟩, ⟨179, true, (301/3125)⟩, ⟨169, true, (26337/250000)⟩, ⟨679, true, (5753/50000)⟩, ⟨357, true, (9783/62500)⟩, ⟨59, true, (16789/125000)⟩, ⟨359, true, (82101/200000)⟩, ⟨349, true, (419861/1000000)⟩, ⟨128, true, (407303/1000000)⟩, ⟨248, true, (340879/1000000)⟩, ⟨235, true, (79159/200000)⟩, ⟨234, true, (325771/1000000)⟩, ⟨13, true, (34093/100000)⟩, ⟨279, true, (9773/62500)⟩, ⟨379, true, (13431/100000)⟩, ⟨168, true, (43619/250000)⟩, ⟨578, true, (125217/1000000)⟩, ⟨256, true, (125831/1000000)⟩, ⟨178, true, (111781/1000000)⟩, ⟨139, true, (124243/1000000)⟩, ⟨138, true, (109937/500000)⟩, ⟨356, true, (44241/250000)⟩, ⟨489, true, (33949/100000)⟩, ⟨14, true, (83291/250000)⟩, ⟨39, true, (169163/500000)⟩, ⟨25, true, (171089/500000)⟩, ⟨35, true, (356171/500000)⟩, ⟨137, true, (7601/40000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨125, false, (412073448053/500000000000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (106278450121/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 27, 29, 30, 32, 33, 37, 38, 41, 43, 44, 50, 58, 59, 62, 63, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 65, 81, 82, 83, 10, 8], ⟨467, true, (138953/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [48, 1, 24, 83, 22, 79, 18], ⟨347, true, (1941/10000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [49, 2, 25, 84, 21, 71, 34], ⟨478, true, (163863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [48, 70, 40, 1, 19, 71, 67], ⟨579, true, (63361/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 70, 28, 2, 26, 37, 92], ⟨17, true, (160377/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [46, 67, 71, 2, 13, 30, 17], ⟨167, true, (151783/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 34, 32, 71, 37, 80, 79], ⟨367, true, (104463/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [46, 69, 3, 33, 42, 102, 101], ⟨27, true, (80379/500000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (80379/500000)⟩, ⟨367, true, (104463/1000000)⟩, ⟨167, true, (151783/1000000)⟩, ⟨17, true, (160377/1000000)⟩, ⟨579, true, (63361/500000)⟩, ⟨478, true, (163863/1000000)⟩, ⟨347, true, (1941/10000)⟩, ⟨467, true, (138953/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [47, 70, 4, 34, 44, 100, 42], ⟨37, true, (174093/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 71, 5, 35, 84, 39, 38], ⟨137, true, (197959/1000000)⟩⟩, ⟨.polynomial 48, [46, 66], ⟨58, true, (452399/1000000)⟩⟩, ⟨.polynomial 49, [4, 14], ⟨35, true, (44581/62500)⟩⟩, ⟨.polynomial 50, [4, 101, 94], ⟨25, true, (173379/500000)⟩⟩, ⟨.polynomial 52, [106, 18, 87], ⟨13, true, (348019/1000000)⟩⟩, ⟨.polynomial 53, [107, 18, 86], ⟨39, true, (346903/1000000)⟩⟩, ⟨.polynomial 54, [105, 10, 82], ⟨14, true, (346377/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (346377/1000000)⟩, ⟨39, true, (346903/1000000)⟩, ⟨13, true, (348019/1000000)⟩, ⟨25, true, (173379/500000)⟩, ⟨35, true, (44581/62500)⟩, ⟨58, true, (452399/1000000)⟩, ⟨137, true, (197959/1000000)⟩, ⟨37, true, (174093/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [99, 95, 18], ⟨248, true, (351467/1000000)⟩⟩, ⟨.polynomial 57, [44, 96, 26], ⟨258, true, (103901/250000)⟩⟩, ⟨.polynomial 73, [100, 41, 14], ⟨259, true, (37609/100000)⟩⟩, ⟨.polynomial 59, [26, 98, 20], ⟨278, true, (337733/1000000)⟩⟩, ⟨.polynomial 74, [34, 44, 16], ⟨359, true, (10439/25000)⟩⟩, ⟨.polynomial 60, [88, 20, 15], ⟨146, true, (47967/125000)⟩⟩, ⟨.polynomial 61, [89, 19, 50], ⟨148, true, (92161/250000)⟩⟩, ⟨.polynomial 62, [20, 89, 85], ⟨489, true, (349863/1000000)⟩⟩]
def state20 : List Endpoint := [⟨489, true, (349863/1000000)⟩, ⟨148, true, (92161/250000)⟩, ⟨146, true, (47967/125000)⟩, ⟨359, true, (10439/25000)⟩, ⟨278, true, (337733/1000000)⟩, ⟨259, true, (37609/100000)⟩, ⟨258, true, (103901/250000)⟩, ⟨248, true, (351467/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [89, 27, 18], ⟨156, true, (173383/500000)⟩⟩, ⟨.polynomial 64, [28, 21, 38], ⟨569, true, (68753/200000)⟩⟩, ⟨.polynomial 1, [14, 114, 12, 41, 81], ⟨15, true, (137433/1000000)⟩⟩, ⟨.polynomial 3, [15, 103, 119, 105, 86], ⟨358, true, (30661/250000)⟩⟩, ⟨.polynomial 7, [16, 102, 121, 103, 85], ⟨356, true, (88549/500000)⟩⟩, ⟨.polynomial 65, [15, 1, 121, 104, 87], ⟨138, true, (27647/125000)⟩⟩, ⟨.polynomial 8, [18, 112, 119, 50, 91], ⟨357, true, (156663/1000000)⟩⟩, ⟨.polynomial 9, [19, 95, 4, 10, 74], ⟨59, true, (141379/1000000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (141379/1000000)⟩, ⟨357, true, (156663/1000000)⟩, ⟨138, true, (27647/125000)⟩, ⟨356, true, (88549/500000)⟩, ⟨358, true, (30661/250000)⟩, ⟨15, true, (137433/1000000)⟩, ⟨569, true, (68753/200000)⟩, ⟨156, true, (173383/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨59, true, (141379/1000000)⟩, ⟨357, true, (156663/1000000)⟩, ⟨138, true, (27647/125000)⟩, ⟨356, true, (88549/500000)⟩, ⟨358, true, (30661/250000)⟩, ⟨15, true, (137433/1000000)⟩, ⟨569, true, (68753/200000)⟩, ⟨156, true, (173383/500000)⟩, ⟨489, true, (349863/1000000)⟩, ⟨148, true, (92161/250000)⟩, ⟨146, true, (47967/125000)⟩, ⟨278, true, (337733/1000000)⟩, ⟨259, true, (37609/100000)⟩, ⟨258, true, (103901/250000)⟩, ⟨248, true, (351467/1000000)⟩, ⟨14, true, (346377/1000000)⟩, ⟨39, true, (346903/1000000)⟩, ⟨13, true, (348019/1000000)⟩, ⟨25, true, (173379/500000)⟩, ⟨35, true, (44581/62500)⟩, ⟨58, true, (452399/1000000)⟩, ⟨137, true, (197959/1000000)⟩, ⟨37, true, (174093/500000)⟩, ⟨27, true, (80379/500000)⟩, ⟨17, true, (160377/1000000)⟩, ⟨579, true, (63361/500000)⟩, ⟨478, true, (163863/1000000)⟩, ⟨347, true, (1941/10000)⟩, ⟨69, true, (160903/1000000)⟩, ⟨16, true, (162019/1000000)⟩, ⟨56, true, (44213/125000)⟩, ⟨179, true, (301/3125)⟩, ⟨128, true, (407303/1000000)⟩, ⟨379, true, (13431/100000)⟩, ⟨256, true, (125831/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 36, 37, 38, 43, 50, 56, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 10, [17, 60, 83, 71, 49], ⟨139, true, (125513/1000000)⟩⟩, ⟨.polynomial 13, [80, 89, 11, 94, 79, 18, 56], ⟨126, true, (143019/1000000)⟩⟩, ⟨.polynomial 75, [36, 18, 8, 95, 14, 90, 56], ⟨269, true, (126381/1000000)⟩⟩, ⟨.polynomial 66, [61, 38, 62, 80, 34, 16, 47], ⟨178, true, (57047/500000)⟩⟩, ⟨.polynomial 19, [78, 95, 90, 85, 23, 82, 59], ⟨256, true, (62969/500000)⟩⟩, ⟨.polynomial 67, [78, 80, 15, 85, 75, 19, 48], ⟨346, true, (143249/1000000)⟩⟩, ⟨.polynomial 68, [83, 15, 17, 73, 19, 69, 51], ⟨578, true, (26237/200000)⟩⟩, ⟨.polynomial 24, [11, 36, 27, 77, 94, 14, 61], ⟨168, true, (90669/500000)⟩⟩]
def state22 : List Endpoint := [⟨168, true, (90669/500000)⟩, ⟨578, true, (26237/200000)⟩, ⟨346, true, (143249/1000000)⟩, ⟨256, true, (62969/500000)⟩, ⟨178, true, (57047/500000)⟩, ⟨269, true, (126381/1000000)⟩, ⟨126, true, (143019/1000000)⟩, ⟨139, true, (125513/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 76, [12, 36, 28, 76, 95, 14, 62], ⟨689, true, (7209/40000)⟩⟩, ⟨.polynomial 26, [28, 40, 14, 42, 26, 34, 49], ⟨79, true, (74999/500000)⟩⟩, ⟨.polynomial 27, [29, 68, 14, 0, 97, 35, 58], ⟨379, true, (137617/1000000)⟩⟩, ⟨.polynomial 28, [90, 69, 43, 73, 25, 42, 50], ⟨279, true, (32667/200000)⟩⟩, ⟨.polynomial 34, [97, 2, 74], ⟨49, true, (167999/500000)⟩⟩, ⟨.polynomial 35, [94, 91, 7], ⟨234, true, (329249/1000000)⟩⟩, ⟨.polynomial 36, [95, 9, 17], ⟨235, true, (99009/250000)⟩⟩, ⟨.polynomial 40, [13, 90, 7], ⟨128, true, (417357/1000000)⟩⟩]
def state23 : List Endpoint := [⟨128, true, (417357/1000000)⟩, ⟨235, true, (99009/250000)⟩, ⟨234, true, (329249/1000000)⟩, ⟨49, true, (167999/500000)⟩, ⟨279, true, (32667/200000)⟩, ⟨379, true, (137617/1000000)⟩, ⟨79, true, (74999/500000)⟩, ⟨689, true, (7209/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 77, [91, 13, 7], ⟨289, true, (199803/500000)⟩⟩, ⟨.polynomial 70, [44, 6, 79], ⟨349, true, (424717/1000000)⟩⟩, ⟨.polynomial 41, [19, 7, 43], ⟨359, true, (210501/500000)⟩⟩, ⟨.polynomial 42, [82, 45, 15], ⟨148, true, (370957/1000000)⟩⟩, ⟨.polynomial 71, [81, 13, 16], ⟨158, true, (338279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 98, 105, 44, 40, 6], ⟨357, true, (156697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [78, 97, 104, 113, 12, 10, 80], ⟨679, true, (59013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 26, 53, 111, 106, 22, 83], ⟨169, true, (106141/1000000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (106141/1000000)⟩, ⟨679, true, (59013/500000)⟩, ⟨357, true, (156697/1000000)⟩, ⟨158, true, (338279/1000000)⟩, ⟨148, true, (370957/1000000)⟩, ⟨359, true, (210501/500000)⟩, ⟨349, true, (424717/1000000)⟩, ⟨289, true, (199803/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 2, 108, 46, 107, 23, 84], ⟨179, true, (19291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 95, 54, 113, 45, 29, 4], ⟨568, true, (12479/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 95, 108, 114, 41, 99, 6], ⟨146, true, (194433/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [77, 90, 51, 112, 118, 105, 25], ⟨267, true, (99181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [78, 91, 52, 113, 115, 100, 30], ⟨378, true, (131827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 23, 107, 110, 47, 48, 115], ⟨56, true, (35517/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 24, 108, 111, 122, 47, 45], ⟨16, true, (16489/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [78, 25, 109, 112, 120, 47, 18], ⟨69, true, (32653/200000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (32653/200000)⟩, ⟨16, true, (16489/100000)⟩, ⟨56, true, (35517/100000)⟩, ⟨378, true, (131827/1000000)⟩, ⟨267, true, (99181/1000000)⟩, ⟨146, true, (194433/500000)⟩, ⟨568, true, (12479/62500)⟩, ⟨179, true, (19291/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [79, 26, 110, 113, 109, 10, 98], ⟨567, true, (102007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [79, 103, 31, 114, 47, 105, 13], ⟨468, true, (84377/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 104, 32, 115, 45, 5, 30], ⟨678, true, (149527/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [79, 60, 23, 112, 21, 109, 17], ⟨347, true, (196451/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [80, 61, 24, 113, 50, 101, 44], ⟨478, true, (10523/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [79, 100, 58, 1, 18, 101, 97], ⟨579, true, (127837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [79, 100, 27, 2, 55, 53, 121], ⟨17, true, (82181/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [77, 97, 101, 2, 12, 31, 15], ⟨167, true, (154717/1000000)⟩⟩]
def state26 : List Endpoint := [⟨167, true, (154717/1000000)⟩, ⟨17, true, (82181/500000)⟩, ⟨579, true, (127837/1000000)⟩, ⟨478, true, (10523/62500)⟩, ⟨347, true, (196451/1000000)⟩, ⟨678, true, (149527/1000000)⟩, ⟨468, true, (84377/500000)⟩, ⟨567, true, (102007/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨167, true, (154717/1000000)⟩, ⟨17, true, (82181/500000)⟩, ⟨579, true, (127837/1000000)⟩, ⟨478, true, (10523/62500)⟩, ⟨347, true, (196451/1000000)⟩, ⟨678, true, (149527/1000000)⟩, ⟨468, true, (84377/500000)⟩, ⟨567, true, (102007/1000000)⟩, ⟨69, true, (32653/200000)⟩, ⟨16, true, (16489/100000)⟩, ⟨56, true, (35517/100000)⟩, ⟨267, true, (99181/1000000)⟩, ⟨146, true, (194433/500000)⟩, ⟨568, true, (12479/62500)⟩, ⟨179, true, (19291/200000)⟩, ⟨679, true, (59013/500000)⟩, ⟨357, true, (156697/1000000)⟩, ⟨289, true, (199803/500000)⟩, ⟨128, true, (417357/1000000)⟩, ⟨235, true, (99009/250000)⟩, ⟨279, true, (32667/200000)⟩, ⟨379, true, (137617/1000000)⟩, ⟨578, true, (26237/200000)⟩, ⟨256, true, (62969/500000)⟩, ⟨178, true, (57047/500000)⟩, ⟨139, true, (125513/1000000)⟩, ⟨59, true, (141379/1000000)⟩, ⟨138, true, (27647/125000)⟩, ⟨356, true, (88549/500000)⟩, ⟨13, true, (348019/1000000)⟩, ⟨25, true, (173379/500000)⟩, ⟨35, true, (44581/62500)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 23, 24, 25, 28, 29, 33, 35, 36, 39, 40, 42, 43, 57, 58, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 24, 22, 57, 31, 29, 83], ⟨37, true, (17529/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 25, 23, 58, 29, 67, 66], ⟨367, true, (104719/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [35, 57, 4, 24, 32, 88, 87], ⟨27, true, (40419/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [36, 58, 5, 25, 70, 30, 28], ⟨137, true, (99609/500000)⟩⟩, ⟨.polynomial 48, [35, 53], ⟨58, true, (90601/200000)⟩⟩, ⟨.polynomial 49, [3, 12], ⟨35, true, (89197/125000)⟩⟩, ⟨.polynomial 50, [3, 86, 79], ⟨25, true, (86919/250000)⟩⟩, ⟨.polynomial 52, [91, 16, 73], ⟨13, true, (35089/100000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (35089/100000)⟩, ⟨25, true, (86919/250000)⟩, ⟨35, true, (89197/125000)⟩, ⟨58, true, (90601/200000)⟩, ⟨137, true, (99609/500000)⟩, ⟨27, true, (40419/250000)⟩, ⟨367, true, (104719/1000000)⟩, ⟨37, true, (17529/50000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [92, 16, 72], ⟨39, true, (69853/200000)⟩⟩, ⟨.polynomial 54, [90, 10, 68], ⟨14, true, (175181/500000)⟩⟩, ⟨.polynomial 56, [84, 81, 16], ⟨248, true, (177377/500000)⟩⟩, ⟨.polynomial 57, [34, 82, 24], ⟨258, true, (209301/500000)⟩⟩, ⟨.polynomial 73, [85, 32, 14], ⟨259, true, (96043/250000)⟩⟩, ⟨.polynomial 59, [24, 84, 18], ⟨278, true, (85427/250000)⟩⟩, ⟨.polynomial 74, [30, 35, 16], ⟨359, true, (422151/1000000)⟩⟩, ⟨.polynomial 61, [74, 18, 39], ⟨148, true, (187731/500000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (187731/500000)⟩, ⟨359, true, (422151/1000000)⟩, ⟨278, true, (85427/250000)⟩, ⟨259, true, (96043/250000)⟩, ⟨258, true, (209301/500000)⟩, ⟨248, true, (177377/500000)⟩, ⟨14, true, (175181/500000)⟩, ⟨39, true, (69853/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [19, 74, 71], ⟨489, true, (5537/15625)⟩⟩, ⟨.polynomial 63, [74, 24, 17], ⟨156, true, (87431/250000)⟩⟩, ⟨.polynomial 64, [25, 20, 33], ⟨569, true, (34787/100000)⟩⟩, ⟨.polynomial 78, [41, 21, 74], ⟨589, true, (176011/500000)⟩⟩, ⟨.polynomial 1, [14, 99, 12, 46, 68], ⟨15, true, (140947/1000000)⟩⟩, ⟨.polynomial 3, [15, 89, 104, 91, 73], ⟨358, true, (30669/250000)⟩⟩, ⟨.polynomial 7, [16, 88, 106, 89, 72], ⟨356, true, (88569/500000)⟩⟩, ⟨.polynomial 65, [15, 1, 106, 90, 74], ⟨138, true, (221591/1000000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (221591/1000000)⟩, ⟨356, true, (88569/500000)⟩, ⟨358, true, (30669/250000)⟩, ⟨15, true, (140947/1000000)⟩, ⟨589, true, (176011/500000)⟩, ⟨569, true, (34787/100000)⟩, ⟨156, true, (87431/250000)⟩, ⟨489, true, (5537/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [18, 97, 104, 43, 78], ⟨357, true, (156737/1000000)⟩⟩, ⟨.polynomial 9, [19, 81, 4, 10, 62], ⟨59, true, (5753/40000)⟩⟩, ⟨.polynomial 10, [18, 82, 105, 93, 72], ⟨139, true, (125919/1000000)⟩⟩, ⟨.polynomial 79, [99, 7, 44, 83, 68], ⟨189, true, (93011/1000000)⟩⟩, ⟨.polynomial 13, [103, 112, 40, 117, 102, 20, 80], ⟨126, true, (143921/1000000)⟩⟩, ⟨.polynomial 75, [52, 20, 10, 118, 16, 113, 80], ⟨269, true, (64029/500000)⟩⟩, ⟨.polynomial 66, [85, 62, 2, 103, 44, 18, 71], ⟨178, true, (57277/500000)⟩⟩, ⟨.polynomial 19, [101, 118, 113, 108, 25, 105, 83], ⟨256, true, (12597/100000)⟩⟩]
def state30 : List Endpoint := [⟨256, true, (12597/100000)⟩, ⟨178, true, (57277/500000)⟩, ⟨269, true, (64029/500000)⟩, ⟨126, true, (143921/1000000)⟩, ⟨189, true, (93011/1000000)⟩, ⟨139, true, (125919/1000000)⟩, ⟨59, true, (5753/40000)⟩, ⟨357, true, (156737/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 67, [101, 103, 44, 108, 98, 21, 72], ⟨346, true, (144197/1000000)⟩⟩, ⟨.polynomial 68, [106, 17, 19, 96, 21, 92, 75], ⟨578, true, (132791/1000000)⟩⟩, ⟨.polynomial 24, [12, 43, 29, 100, 117, 16, 85], ⟨168, true, (91377/500000)⟩⟩, ⟨.polynomial 76, [13, 43, 30, 99, 118, 16, 86], ⟨689, true, (36387/200000)⟩⟩, ⟨.polynomial 26, [30, 50, 15, 57, 28, 38, 73], ⟨79, true, (152073/1000000)⟩⟩, ⟨.polynomial 27, [31, 92, 15, 0, 120, 39, 82], ⟨379, true, (1383/10000)⟩⟩, ⟨.polynomial 28, [113, 93, 56, 96, 27, 52, 74], ⟨279, true, (165079/1000000)⟩⟩, ⟨.polynomial 34, [120, 2, 97], ⟨49, true, (338073/1000000)⟩⟩]
def state31 : List Endpoint := [⟨49, true, (338073/1000000)⟩, ⟨279, true, (165079/1000000)⟩, ⟨379, true, (1383/10000)⟩, ⟨79, true, (152073/1000000)⟩, ⟨689, true, (36387/200000)⟩, ⟨168, true, (91377/500000)⟩, ⟨578, true, (132791/1000000)⟩, ⟨346, true, (144197/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨49, true, (338073/1000000)⟩, ⟨279, true, (165079/1000000)⟩, ⟨379, true, (1383/10000)⟩, ⟨79, true, (152073/1000000)⟩, ⟨689, true, (36387/200000)⟩, ⟨168, true, (91377/500000)⟩, ⟨578, true, (132791/1000000)⟩, ⟨346, true, (144197/1000000)⟩, ⟨256, true, (12597/100000)⟩, ⟨178, true, (57277/500000)⟩, ⟨269, true, (64029/500000)⟩, ⟨126, true, (143921/1000000)⟩, ⟨139, true, (125919/1000000)⟩, ⟨59, true, (5753/40000)⟩, ⟨357, true, (156737/1000000)⟩, ⟨138, true, (221591/1000000)⟩, ⟨356, true, (88569/500000)⟩, ⟨358, true, (30669/250000)⟩, ⟨489, true, (5537/15625)⟩, ⟨278, true, (85427/250000)⟩, ⟨248, true, (177377/500000)⟩, ⟨14, true, (175181/500000)⟩, ⟨39, true, (69853/200000)⟩, ⟨13, true, (35089/100000)⟩, ⟨25, true, (86919/250000)⟩, ⟨35, true, (89197/125000)⟩, ⟨58, true, (90601/200000)⟩, ⟨137, true, (99609/500000)⟩, ⟨27, true, (40419/250000)⟩, ⟨37, true, (17529/50000)⟩, ⟨17, true, (82181/500000)⟩, ⟨579, true, (127837/1000000)⟩, ⟨478, true, (10523/62500)⟩, ⟨347, true, (196451/1000000)⟩, ⟨16, true, (16489/100000)⟩, ⟨56, true, (35517/100000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 23, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 49, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [81, 78, 7], ⟨234, true, (330197/1000000)⟩⟩, ⟨.polynomial 36, [82, 9, 17], ⟨235, true, (99027/250000)⟩⟩, ⟨.polynomial 40, [13, 77, 7], ⟨128, true, (16787/40000)⟩⟩, ⟨.polynomial 77, [78, 13, 7], ⟨289, true, (402993/1000000)⟩⟩, ⟨.polynomial 70, [37, 6, 66], ⟨349, true, (427751/1000000)⟩⟩, ⟨.polynomial 41, [19, 7, 36], ⟨359, true, (211437/500000)⟩⟩, ⟨.polynomial 42, [69, 38, 15], ⟨148, true, (187961/500000)⟩⟩, ⟨.polynomial 71, [68, 13, 16], ⟨158, true, (68069/200000)⟩⟩]
def state32 : List Endpoint := [⟨158, true, (68069/200000)⟩, ⟨148, true, (187961/500000)⟩, ⟨359, true, (211437/500000)⟩, ⟨349, true, (427751/1000000)⟩, ⟨289, true, (402993/1000000)⟩, ⟨128, true, (16787/40000)⟩, ⟨235, true, (99027/250000)⟩, ⟨234, true, (330197/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 85, 92, 36, 33, 6], ⟨357, true, (156747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [66, 84, 91, 100, 12, 10, 68], ⟨679, true, (118777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 26, 45, 98, 93, 22, 70], ⟨169, true, (2659/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 95, 40, 94, 23, 71], ⟨179, true, (48249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 82, 46, 100, 38, 29, 4], ⟨568, true, (3126/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 82, 95, 101, 34, 86, 6], ⟨146, true, (196129/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 77, 44, 99, 105, 92, 25], ⟨267, true, (99293/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 78, 45, 100, 102, 87, 30], ⟨378, true, (65939/500000)⟩⟩]
def state33 : List Endpoint := [⟨378, true, (65939/500000)⟩, ⟨267, true, (99293/1000000)⟩, ⟨146, true, (196129/500000)⟩, ⟨568, true, (3126/15625)⟩, ⟨179, true, (48249/500000)⟩, ⟨169, true, (2659/25000)⟩, ⟨679, true, (118777/1000000)⟩, ⟨357, true, (156747/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 23, 94, 97, 40, 41, 102], ⟨56, true, (355509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 24, 95, 98, 109, 40, 38], ⟨16, true, (8293/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [66, 25, 96, 99, 107, 40, 18], ⟨69, true, (40973/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 26, 97, 100, 96, 10, 85], ⟨567, true, (51007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 90, 31, 101, 40, 92, 13], ⟨468, true, (169919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 91, 32, 102, 40, 5, 30], ⟨678, true, (150419/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [67, 53, 23, 99, 21, 96, 17], ⟨347, true, (197291/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [68, 54, 24, 100, 43, 88, 41], ⟨478, true, (42467/250000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (42467/250000)⟩, ⟨347, true, (197291/1000000)⟩, ⟨678, true, (150419/1000000)⟩, ⟨468, true, (169919/1000000)⟩, ⟨567, true, (51007/500000)⟩, ⟨69, true, (40973/250000)⟩, ⟨16, true, (8293/50000)⟩, ⟨56, true, (355509/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 87, 51, 1, 18, 88, 84], ⟨579, true, (32009/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 87, 27, 2, 48, 46, 108], ⟨17, true, (16557/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [65, 85, 88, 2, 12, 31, 15], ⟨167, true, (155529/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 36, 33, 88, 52, 50, 114], ⟨37, true, (43933/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 37, 34, 89, 44, 98, 97], ⟨367, true, (26193/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 88, 4, 35, 53, 119, 118], ⟨27, true, (161853/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 89, 5, 36, 101, 45, 42], ⟨137, true, (199599/1000000)⟩⟩, ⟨.polynomial 48, [56, 84], ⟨58, true, (453183/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (453183/1000000)⟩, ⟨137, true, (199599/1000000)⟩, ⟨27, true, (161853/1000000)⟩, ⟨367, true, (26193/250000)⟩, ⟨37, true, (43933/125000)⟩, ⟨167, true, (155529/1000000)⟩, ⟨17, true, (16557/100000)⟩, ⟨579, true, (32009/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨58, true, (453183/1000000)⟩, ⟨137, true, (199599/1000000)⟩, ⟨27, true, (161853/1000000)⟩, ⟨367, true, (26193/250000)⟩, ⟨37, true, (43933/125000)⟩, ⟨167, true, (155529/1000000)⟩, ⟨17, true, (16557/100000)⟩, ⟨579, true, (32009/250000)⟩, ⟨478, true, (42467/250000)⟩, ⟨347, true, (197291/1000000)⟩, ⟨678, true, (150419/1000000)⟩, ⟨468, true, (169919/1000000)⟩, ⟨567, true, (51007/500000)⟩, ⟨69, true, (40973/250000)⟩, ⟨16, true, (8293/50000)⟩, ⟨56, true, (355509/1000000)⟩, ⟨267, true, (99293/1000000)⟩, ⟨146, true, (196129/500000)⟩, ⟨568, true, (3126/15625)⟩, ⟨179, true, (48249/500000)⟩, ⟨679, true, (118777/1000000)⟩, ⟨357, true, (156747/1000000)⟩, ⟨289, true, (402993/1000000)⟩, ⟨128, true, (16787/40000)⟩, ⟨235, true, (99027/250000)⟩, ⟨279, true, (165079/1000000)⟩, ⟨379, true, (1383/10000)⟩, ⟨578, true, (132791/1000000)⟩, ⟨256, true, (12597/100000)⟩, ⟨178, true, (57277/500000)⟩, ⟨59, true, (5753/40000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 28, 29, 30, 33, 34, 38, 40, 41, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [3, 12], ⟨35, true, (178409/250000)⟩⟩, ⟨.polynomial 50, [3, 80, 73], ⟨25, true, (347853/1000000)⟩⟩, ⟨.polynomial 52, [85, 16, 67], ⟨13, true, (17593/50000)⟩⟩, ⟨.polynomial 53, [86, 16, 66], ⟨39, true, (87473/250000)⟩⟩, ⟨.polynomial 54, [84, 10, 62], ⟨14, true, (35157/100000)⟩⟩, ⟨.polynomial 56, [78, 75, 16], ⟨248, true, (355919/1000000)⟩⟩, ⟨.polynomial 57, [34, 76, 24], ⟨258, true, (209517/500000)⟩⟩, ⟨.polynomial 73, [79, 32, 14], ⟨259, true, (77223/200000)⟩⟩]
def state36 : List Endpoint := [⟨259, true, (77223/200000)⟩, ⟨258, true, (209517/500000)⟩, ⟨248, true, (355919/1000000)⟩, ⟨14, true, (35157/100000)⟩, ⟨39, true, (87473/250000)⟩, ⟨13, true, (17593/50000)⟩, ⟨25, true, (347853/1000000)⟩, ⟨35, true, (178409/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [24, 78, 18], ⟨278, true, (42839/125000)⟩⟩, ⟨.polynomial 74, [30, 35, 16], ⟨359, true, (423083/1000000)⟩⟩, ⟨.polynomial 61, [68, 18, 39], ⟨148, true, (188711/500000)⟩⟩, ⟨.polynomial 62, [19, 68, 65], ⟨489, true, (88967/250000)⟩⟩, ⟨.polynomial 63, [68, 24, 17], ⟨156, true, (350543/1000000)⟩⟩, ⟨.polynomial 64, [25, 20, 33], ⟨569, true, (348827/1000000)⟩⟩, ⟨.polynomial 78, [41, 21, 68], ⟨589, true, (353827/1000000)⟩⟩, ⟨.polynomial 1, [14, 93, 12, 45, 62], ⟨15, true, (142167/1000000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (142167/1000000)⟩, ⟨589, true, (353827/1000000)⟩, ⟨569, true, (348827/1000000)⟩, ⟨156, true, (350543/1000000)⟩, ⟨489, true, (88967/250000)⟩, ⟨148, true, (188711/500000)⟩, ⟨359, true, (423083/1000000)⟩, ⟨278, true, (42839/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [15, 83, 98, 85, 67], ⟨358, true, (122683/1000000)⟩⟩, ⟨.polynomial 7, [16, 82, 100, 83, 66], ⟨356, true, (88573/500000)⟩⟩, ⟨.polynomial 65, [15, 1, 100, 84, 68], ⟨138, true, (22173/100000)⟩⟩, ⟨.polynomial 8, [18, 91, 98, 43, 72], ⟨357, true, (31351/200000)⟩⟩, ⟨.polynomial 9, [19, 75, 4, 10, 56], ⟨59, true, (36143/250000)⟩⟩, ⟨.polynomial 10, [18, 76, 99, 87, 66], ⟨139, true, (15757/125000)⟩⟩, ⟨.polynomial 79, [93, 7, 44, 77, 62], ⟨189, true, (46827/500000)⟩⟩, ⟨.polynomial 13, [97, 106, 40, 111, 96, 20, 74], ⟨126, true, (36103/250000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (36103/250000)⟩, ⟨189, true, (46827/500000)⟩, ⟨139, true, (15757/125000)⟩, ⟨59, true, (36143/250000)⟩, ⟨357, true, (31351/200000)⟩, ⟨138, true, (22173/100000)⟩, ⟨356, true, (88573/500000)⟩, ⟨358, true, (122683/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [52, 20, 10, 112, 16, 107, 74], ⟨269, true, (12847/100000)⟩⟩, ⟨.polynomial 66, [79, 56, 2, 97, 44, 18, 65], ⟨178, true, (114713/1000000)⟩⟩, ⟨.polynomial 19, [95, 112, 107, 102, 25, 99, 77], ⟨256, true, (125977/1000000)⟩⟩, ⟨.polynomial 67, [95, 97, 44, 102, 92, 21, 66], ⟨346, true, (14471/100000)⟩⟩, ⟨.polynomial 68, [100, 17, 19, 90, 21, 86, 69], ⟨578, true, (33297/250000)⟩⟩, ⟨.polynomial 24, [12, 43, 29, 94, 111, 16, 79], ⟨168, true, (45793/250000)⟩⟩, ⟨.polynomial 76, [13, 43, 30, 93, 112, 16, 80], ⟨689, true, (182349/1000000)⟩⟩, ⟨.polynomial 26, [30, 50, 15, 57, 28, 38, 67], ⟨79, true, (477/3125)⟩⟩]
def state39 : List Endpoint := [⟨79, true, (477/3125)⟩, ⟨689, true, (182349/1000000)⟩, ⟨168, true, (45793/250000)⟩, ⟨578, true, (33297/250000)⟩, ⟨346, true, (14471/100000)⟩, ⟨256, true, (125977/1000000)⟩, ⟨178, true, (114713/1000000)⟩, ⟨269, true, (12847/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [31, 86, 15, 0, 114, 39, 76], ⟨379, true, (138451/1000000)⟩⟩, ⟨.polynomial 28, [107, 87, 56, 90, 27, 52, 68], ⟨279, true, (8277/50000)⟩⟩, ⟨.polynomial 34, [114, 2, 91], ⟨49, true, (4233/12500)⟩⟩, ⟨.polynomial 35, [111, 108, 7], ⟨234, true, (33071/100000)⟩⟩, ⟨.polynomial 36, [112, 9, 18], ⟨235, true, (396123/1000000)⟩⟩, ⟨.polynomial 40, [13, 107, 7], ⟨128, true, (52573/125000)⟩⟩, ⟨.polynomial 77, [108, 13, 7], ⟨289, true, (403819/1000000)⟩⟩, ⟨.polynomial 70, [48, 6, 96], ⟨349, true, (214371/500000)⟩⟩]
def state40 : List Endpoint := [⟨349, true, (214371/500000)⟩, ⟨289, true, (403819/1000000)⟩, ⟨128, true, (52573/125000)⟩, ⟨235, true, (396123/1000000)⟩, ⟨234, true, (33071/100000)⟩, ⟨49, true, (4233/12500)⟩, ⟨279, true, (8277/50000)⟩, ⟨379, true, (138451/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨349, true, (214371/500000)⟩, ⟨289, true, (403819/1000000)⟩, ⟨128, true, (52573/125000)⟩, ⟨235, true, (396123/1000000)⟩, ⟨234, true, (33071/100000)⟩, ⟨49, true, (4233/12500)⟩, ⟨279, true, (8277/50000)⟩, ⟨379, true, (138451/1000000)⟩, ⟨79, true, (477/3125)⟩, ⟨168, true, (45793/250000)⟩, ⟨578, true, (33297/250000)⟩, ⟨346, true, (14471/100000)⟩, ⟨256, true, (125977/1000000)⟩, ⟨178, true, (114713/1000000)⟩, ⟨126, true, (36103/250000)⟩, ⟨139, true, (15757/125000)⟩, ⟨59, true, (36143/250000)⟩, ⟨357, true, (31351/200000)⟩, ⟨138, true, (22173/100000)⟩, ⟨356, true, (88573/500000)⟩, ⟨358, true, (122683/1000000)⟩, ⟨489, true, (88967/250000)⟩, ⟨278, true, (42839/125000)⟩, ⟨248, true, (355919/1000000)⟩, ⟨14, true, (35157/100000)⟩, ⟨39, true, (87473/250000)⟩, ⟨13, true, (17593/50000)⟩, ⟨25, true, (347853/1000000)⟩, ⟨35, true, (178409/250000)⟩, ⟨58, true, (453183/1000000)⟩, ⟨137, true, (199599/1000000)⟩, ⟨27, true, (161853/1000000)⟩, ⟨37, true, (43933/125000)⟩, ⟨17, true, (16557/100000)⟩, ⟨579, true, (32009/250000)⟩, ⟨478, true, (42467/250000)⟩, ⟨16, true, (8293/50000)⟩, ⟨56, true, (355509/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 28, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 47, 48, 54, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [17, 7, 34], ⟨359, true, (211621/500000)⟩⟩, ⟨.polynomial 42, [66, 36, 14], ⟨148, true, (377581/1000000)⟩⟩, ⟨.polynomial 71, [65, 12, 15], ⟨158, true, (340901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 82, 89, 34, 31, 6], ⟨357, true, (78379/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 81, 88, 97, 12, 10, 65], ⟨679, true, (118979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 24, 42, 95, 90, 20, 67], ⟨169, true, (26607/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 2, 92, 38, 91, 21, 68], ⟨179, true, (1508/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [63, 79, 43, 97, 36, 27, 4], ⟨568, true, (200173/1000000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (200173/1000000)⟩, ⟨179, true, (1508/15625)⟩, ⟨169, true, (26607/250000)⟩, ⟨679, true, (118979/1000000)⟩, ⟨357, true, (78379/500000)⟩, ⟨158, true, (340901/1000000)⟩, ⟨148, true, (377581/1000000)⟩, ⟨359, true, (211621/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 79, 92, 98, 32, 83, 6], ⟨146, true, (98329/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 74, 42, 96, 102, 89, 23], ⟨267, true, (99353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 75, 43, 97, 99, 84, 28], ⟨378, true, (26379/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 22, 91, 94, 38, 39, 99], ⟨56, true, (35561/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 23, 92, 95, 106, 38, 36], ⟨16, true, (20771/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [63, 24, 93, 96, 104, 38, 18], ⟨69, true, (164061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 25, 94, 97, 93, 10, 82], ⟨567, true, (20403/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [64, 87, 29, 98, 38, 89, 13], ⟨468, true, (85159/500000)⟩⟩]
def state42 : List Endpoint := [⟨468, true, (85159/500000)⟩, ⟨567, true, (20403/200000)⟩, ⟨69, true, (164061/1000000)⟩, ⟨16, true, (20771/125000)⟩, ⟨56, true, (35561/100000)⟩, ⟨378, true, (26379/200000)⟩, ⟨267, true, (99353/1000000)⟩, ⟨146, true, (98329/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [65, 88, 30, 99, 38, 5, 29], ⟨678, true, (150679/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [64, 51, 23, 96, 21, 93, 17], ⟨347, true, (39511/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [65, 52, 24, 97, 41, 85, 39], ⟨478, true, (170321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 84, 49, 1, 18, 85, 81], ⟨579, true, (5123/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 84, 27, 2, 46, 44, 105], ⟨17, true, (165931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 82, 85, 2, 12, 30, 15], ⟨167, true, (77889/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [62, 35, 32, 85, 50, 48, 111], ⟨37, true, (351749/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 36, 33, 86, 42, 95, 94], ⟨367, true, (104789/1000000)⟩⟩]
def state43 : List Endpoint := [⟨367, true, (104789/1000000)⟩, ⟨37, true, (351749/1000000)⟩, ⟨167, true, (77889/500000)⟩, ⟨17, true, (165931/1000000)⟩, ⟨579, true, (5123/40000)⟩, ⟨478, true, (170321/1000000)⟩, ⟨347, true, (39511/200000)⟩, ⟨678, true, (150679/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [63, 85, 4, 34, 51, 116, 115], ⟨27, true, (161887/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 86, 5, 35, 98, 43, 40], ⟨137, true, (199723/1000000)⟩⟩, ⟨.polynomial 48, [54, 81], ⟨58, true, (453221/1000000)⟩⟩, ⟨.polynomial 49, [3, 12], ⟨35, true, (356827/500000)⟩⟩, ⟨.polynomial 50, [3, 114, 107], ⟨25, true, (347887/1000000)⟩⟩, ⟨.polynomial 52, [119, 16, 101], ⟨13, true, (44021/125000)⟩⟩, ⟨.polynomial 53, [120, 16, 100], ⟨39, true, (350061/1000000)⟩⟩, ⟨.polynomial 54, [118, 10, 96], ⟨14, true, (351931/1000000)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (351931/1000000)⟩, ⟨39, true, (350061/1000000)⟩, ⟨13, true, (44021/125000)⟩, ⟨25, true, (347887/1000000)⟩, ⟨35, true, (356827/500000)⟩, ⟨58, true, (453221/1000000)⟩, ⟨137, true, (199723/1000000)⟩, ⟨27, true, (161887/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨14, true, (351931/1000000)⟩, ⟨39, true, (350061/1000000)⟩, ⟨13, true, (44021/125000)⟩, ⟨25, true, (347887/1000000)⟩, ⟨35, true, (356827/500000)⟩, ⟨58, true, (453221/1000000)⟩, ⟨137, true, (199723/1000000)⟩, ⟨27, true, (161887/1000000)⟩, ⟨37, true, (351749/1000000)⟩, ⟨167, true, (77889/500000)⟩, ⟨17, true, (165931/1000000)⟩, ⟨579, true, (5123/40000)⟩, ⟨478, true, (170321/1000000)⟩, ⟨347, true, (39511/200000)⟩, ⟨678, true, (150679/1000000)⟩, ⟨468, true, (85159/500000)⟩, ⟨567, true, (20403/200000)⟩, ⟨69, true, (164061/1000000)⟩, ⟨16, true, (20771/125000)⟩, ⟨56, true, (35561/100000)⟩, ⟨267, true, (99353/1000000)⟩, ⟨146, true, (98329/250000)⟩, ⟨568, true, (200173/1000000)⟩, ⟨179, true, (1508/15625)⟩, ⟨679, true, (118979/1000000)⟩, ⟨357, true, (78379/500000)⟩, ⟨289, true, (403819/1000000)⟩, ⟨128, true, (52573/125000)⟩, ⟨235, true, (396123/1000000)⟩, ⟨279, true, (8277/50000)⟩, ⟨379, true, (138451/1000000)⟩, ⟨578, true, (33297/250000)⟩, ⟨256, true, (125977/1000000)⟩, ⟨178, true, (114713/1000000)⟩, ⟨59, true, (36143/250000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 33, 34, 35, 38, 39, 42, 44, 45, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [77, 74, 15], ⟨248, true, (178159/500000)⟩⟩, ⟨.polynomial 57, [33, 75, 23], ⟨258, true, (8383/20000)⟩⟩, ⟨.polynomial 73, [78, 31, 13], ⟨259, true, (77323/200000)⟩⟩, ⟨.polynomial 59, [23, 77, 17], ⟨278, true, (42879/125000)⟩⟩, ⟨.polynomial 74, [29, 34, 15], ⟨359, true, (105821/250000)⟩⟩, ⟨.polynomial 61, [67, 17, 38], ⟨148, true, (189017/500000)⟩⟩, ⟨.polynomial 62, [18, 67, 64], ⟨489, true, (356321/1000000)⟩⟩, ⟨.polynomial 63, [67, 23, 16], ⟨156, true, (350793/1000000)⟩⟩]
def state45 : List Endpoint := [⟨156, true, (350793/1000000)⟩, ⟨489, true, (356321/1000000)⟩, ⟨148, true, (189017/500000)⟩, ⟨359, true, (105821/250000)⟩, ⟨278, true, (42879/125000)⟩, ⟨259, true, (77323/200000)⟩, ⟨258, true, (8383/20000)⟩, ⟨248, true, (178159/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [24, 19, 32], ⟨569, true, (349069/1000000)⟩⟩, ⟨.polynomial 78, [40, 20, 67], ⟨589, true, (354263/1000000)⟩⟩, ⟨.polynomial 1, [14, 92, 12, 44, 61], ⟨15, true, (71271/500000)⟩⟩, ⟨.polynomial 3, [15, 82, 97, 84, 66], ⟨358, true, (24537/200000)⟩⟩, ⟨.polynomial 7, [16, 81, 99, 82, 65], ⟨356, true, (177149/1000000)⟩⟩, ⟨.polynomial 65, [15, 1, 99, 83, 67], ⟨138, true, (110887/500000)⟩⟩, ⟨.polynomial 8, [18, 90, 97, 42, 71], ⟨357, true, (3919/25000)⟩⟩, ⟨.polynomial 9, [19, 74, 4, 10, 55], ⟨59, true, (36197/250000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (36197/250000)⟩, ⟨357, true, (3919/25000)⟩, ⟨138, true, (110887/500000)⟩, ⟨356, true, (177149/1000000)⟩, ⟨358, true, (24537/200000)⟩, ⟨15, true, (71271/500000)⟩, ⟨589, true, (354263/1000000)⟩, ⟨569, true, (349069/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 10, [18, 75, 98, 86, 65], ⟨139, true, (126099/1000000)⟩⟩, ⟨.polynomial 79, [92, 7, 43, 76, 61], ⟨189, true, (9381/100000)⟩⟩, ⟨.polynomial 13, [96, 105, 39, 109, 95, 20, 73], ⟨126, true, (72283/500000)⟩⟩, ⟨.polynomial 75, [51, 20, 10, 110, 16, 106, 73], ⟨269, true, (2009/15625)⟩⟩, ⟨.polynomial 66, [78, 55, 2, 96, 43, 18, 64], ⟨178, true, (22951/200000)⟩⟩, ⟨.polynomial 19, [94, 110, 106, 101, 25, 98, 76], ⟨256, true, (125979/1000000)⟩⟩, ⟨.polynomial 67, [94, 96, 43, 101, 91, 21, 65], ⟨346, true, (72437/500000)⟩⟩, ⟨.polynomial 68, [99, 17, 19, 89, 21, 85, 68], ⟨578, true, (133311/1000000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (133311/1000000)⟩, ⟨346, true, (72437/500000)⟩, ⟨256, true, (125979/1000000)⟩, ⟨178, true, (22951/200000)⟩, ⟨269, true, (2009/15625)⟩, ⟨126, true, (72283/500000)⟩, ⟨189, true, (9381/100000)⟩, ⟨139, true, (126099/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 24, [12, 42, 29, 93, 110, 16, 78], ⟨168, true, (183299/1000000)⟩⟩, ⟨.polynomial 76, [13, 42, 30, 92, 111, 16, 79], ⟨689, true, (91227/500000)⟩⟩, ⟨.polynomial 26, [30, 49, 15, 56, 28, 37, 66], ⟨79, true, (76399/500000)⟩⟩, ⟨.polynomial 27, [31, 85, 15, 0, 113, 38, 75], ⟨379, true, (17311/125000)⟩⟩, ⟨.polynomial 28, [106, 86, 55, 89, 27, 51, 67], ⟨279, true, (10357/62500)⟩⟩, ⟨.polynomial 34, [113, 2, 90], ⟨49, true, (169399/500000)⟩⟩, ⟨.polynomial 35, [110, 107, 7], ⟨234, true, (165437/500000)⟩⟩, ⟨.polynomial 36, [111, 9, 18], ⟨235, true, (12379/31250)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (12379/31250)⟩, ⟨234, true, (165437/500000)⟩, ⟨49, true, (169399/500000)⟩, ⟨279, true, (10357/62500)⟩, ⟨379, true, (17311/125000)⟩, ⟨79, true, (76399/500000)⟩, ⟨689, true, (91227/500000)⟩, ⟨168, true, (183299/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 40, [13, 106, 7], ⟨128, true, (84173/200000)⟩⟩, ⟨.polynomial 77, [107, 13, 7], ⟨289, true, (40403/100000)⟩⟩, ⟨.polynomial 70, [47, 6, 95], ⟨349, true, (429043/1000000)⟩⟩, ⟨.polynomial 41, [20, 7, 46], ⟨359, true, (423323/1000000)⟩⟩, ⟨.polynomial 42, [98, 48, 15], ⟨148, true, (94519/250000)⟩⟩, ⟨.polynomial 71, [97, 13, 16], ⟨158, true, (170533/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [95, 114, 121, 45, 42, 6], ⟨357, true, (156761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [95, 113, 120, 128, 12, 10, 97], ⟨679, true, (29761/250000)⟩⟩]
def state49 : List Endpoint := [⟨679, true, (29761/250000)⟩, ⟨357, true, (156761/1000000)⟩, ⟨158, true, (170533/500000)⟩, ⟨148, true, (94519/250000)⟩, ⟨359, true, (423323/1000000)⟩, ⟨349, true, (429043/1000000)⟩, ⟨289, true, (40403/100000)⟩, ⟨128, true, (84173/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨679, true, (29761/250000)⟩, ⟨357, true, (156761/1000000)⟩, ⟨158, true, (170533/500000)⟩, ⟨148, true, (94519/250000)⟩, ⟨359, true, (423323/1000000)⟩, ⟨349, true, (429043/1000000)⟩, ⟨289, true, (40403/100000)⟩, ⟨128, true, (84173/200000)⟩, ⟨235, true, (12379/31250)⟩, ⟨234, true, (165437/500000)⟩, ⟨49, true, (169399/500000)⟩, ⟨279, true, (10357/62500)⟩, ⟨379, true, (17311/125000)⟩, ⟨168, true, (183299/1000000)⟩, ⟨578, true, (133311/1000000)⟩, ⟨346, true, (72437/500000)⟩, ⟨256, true, (125979/1000000)⟩, ⟨178, true, (22951/200000)⟩, ⟨126, true, (72283/500000)⟩, ⟨139, true, (126099/1000000)⟩, ⟨59, true, (36197/250000)⟩, ⟨138, true, (110887/500000)⟩, ⟨356, true, (177149/1000000)⟩, ⟨358, true, (24537/200000)⟩, ⟨489, true, (356321/1000000)⟩, ⟨278, true, (42879/125000)⟩, ⟨248, true, (178159/500000)⟩, ⟨14, true, (351931/1000000)⟩, ⟨39, true, (350061/1000000)⟩, ⟨13, true, (44021/125000)⟩, ⟨25, true, (347887/1000000)⟩, ⟨35, true, (356827/500000)⟩, ⟨58, true, (453221/1000000)⟩, ⟨137, true, (199723/1000000)⟩, ⟨37, true, (351749/1000000)⟩, ⟨17, true, (165931/1000000)⟩, ⟨579, true, (5123/40000)⟩, ⟨16, true, (20771/125000)⟩, ⟨56, true, (35561/100000)⟩, ⟨125, true, (99639/250000)⟩, ⟨589, false, (6898644711/10000000000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 33, 36, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 58, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 22, 38, 91, 86, 19, 63], ⟨169, true, (2129/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 2, 88, 35, 87, 20, 64], ⟨179, true, (96517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 75, 39, 93, 34, 25, 4], ⟨568, true, (200203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 75, 88, 94, 30, 79, 6], ⟨146, true, (12301/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 70, 39, 92, 97, 85, 22], ⟨267, true, (24843/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [59, 71, 40, 93, 95, 80, 26], ⟨378, true, (131901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 21, 87, 90, 36, 37, 95], ⟨56, true, (355637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [58, 22, 88, 91, 101, 36, 34], ⟨16, true, (83131/500000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (83131/500000)⟩, ⟨56, true, (355637/1000000)⟩, ⟨378, true, (131901/1000000)⟩, ⟨267, true, (24843/250000)⟩, ⟨146, true, (12301/31250)⟩, ⟨568, true, (200203/1000000)⟩, ⟨179, true, (96517/1000000)⟩, ⟨169, true, (2129/20000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [59, 23, 89, 92, 100, 36, 18], ⟨69, true, (164107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 24, 90, 93, 89, 10, 78], ⟨567, true, (1594/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 83, 28, 94, 36, 85, 13], ⟨468, true, (42611/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 84, 29, 95, 36, 5, 28], ⟨678, true, (37689/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [60, 48, 23, 92, 21, 89, 17], ⟨347, true, (197631/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [61, 49, 24, 93, 39, 81, 37], ⟨478, true, (170459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 80, 47, 1, 18, 81, 77], ⟨579, true, (32021/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 80, 27, 2, 44, 42, 101], ⟨17, true, (83019/500000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (83019/500000)⟩, ⟨579, true, (32021/250000)⟩, ⟨478, true, (170459/1000000)⟩, ⟨347, true, (197631/1000000)⟩, ⟨678, true, (37689/250000)⟩, ⟨468, true, (42611/250000)⟩, ⟨567, true, (1594/15625)⟩, ⟨69, true, (164107/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 78, 81, 2, 12, 29, 15], ⟨167, true, (31171/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [58, 34, 31, 81, 48, 46, 107], ⟨37, true, (70367/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 35, 32, 82, 40, 91, 90], ⟨367, true, (52397/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 81, 4, 33, 93, 40, 38], ⟨137, true, (99881/500000)⟩⟩, ⟨.polynomial 48, [51, 76], ⟨58, true, (28327/62500)⟩⟩, ⟨.polynomial 49, [2, 11], ⟨35, true, (35683/50000)⟩⟩, ⟨.polynomial 52, [113, 14, 95], ⟨13, true, (176131/500000)⟩⟩, ⟨.polynomial 53, [114, 14, 94], ⟨39, true, (350107/1000000)⟩⟩]
def state52 : List Endpoint := [⟨39, true, (350107/1000000)⟩, ⟨13, true, (176131/500000)⟩, ⟨35, true, (35683/50000)⟩, ⟨58, true, (28327/62500)⟩, ⟨137, true, (99881/500000)⟩, ⟨367, true, (52397/500000)⟩, ⟨37, true, (70367/200000)⟩, ⟨167, true, (31171/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨39, true, (350107/1000000)⟩, ⟨13, true, (176131/500000)⟩, ⟨35, true, (35683/50000)⟩, ⟨58, true, (28327/62500)⟩, ⟨137, true, (99881/500000)⟩, ⟨37, true, (70367/200000)⟩, ⟨167, true, (31171/200000)⟩, ⟨17, true, (83019/500000)⟩, ⟨579, true, (32021/250000)⟩, ⟨478, true, (170459/1000000)⟩, ⟨347, true, (197631/1000000)⟩, ⟨678, true, (37689/250000)⟩, ⟨468, true, (42611/250000)⟩, ⟨567, true, (1594/15625)⟩, ⟨69, true, (164107/1000000)⟩, ⟨16, true, (83131/500000)⟩, ⟨56, true, (355637/1000000)⟩, ⟨267, true, (24843/250000)⟩, ⟨146, true, (12301/31250)⟩, ⟨568, true, (200203/1000000)⟩, ⟨179, true, (96517/1000000)⟩, ⟨679, true, (29761/250000)⟩, ⟨357, true, (156761/1000000)⟩, ⟨289, true, (40403/100000)⟩, ⟨128, true, (84173/200000)⟩, ⟨235, true, (12379/31250)⟩, ⟨279, true, (10357/62500)⟩, ⟨379, true, (17311/125000)⟩, ⟨578, true, (133311/1000000)⟩, ⟨256, true, (125979/1000000)⟩, ⟨178, true, (22951/200000)⟩, ⟨59, true, (36197/250000)⟩, ⟨358, true, (24537/200000)⟩, ⟨125, true, (99639/250000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨25, false, (3291938447/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 30, 31, 32, 35, 36, 38, 40, 41, 44, 47, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 54, [80, 7, 59], ⟨14, true, (176019/500000)⟩⟩, ⟨.polynomial 56, [74, 71, 13], ⟨248, true, (89111/250000)⟩⟩, ⟨.polynomial 57, [31, 72, 21], ⟨258, true, (209591/500000)⟩⟩, ⟨.polynomial 73, [75, 29, 11], ⟨259, true, (96699/250000)⟩⟩, ⟨.polynomial 59, [21, 74, 15], ⟨278, true, (42891/125000)⟩⟩, ⟨.polynomial 74, [27, 32, 13], ⟨359, true, (423333/1000000)⟩⟩, ⟨.polynomial 61, [65, 15, 36], ⟨148, true, (189107/500000)⟩⟩, ⟨.polynomial 62, [16, 65, 62], ⟨489, true, (356459/1000000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (356459/1000000)⟩, ⟨148, true, (189107/500000)⟩, ⟨359, true, (423333/1000000)⟩, ⟨278, true, (42891/125000)⟩, ⟨259, true, (96699/250000)⟩, ⟨258, true, (209591/500000)⟩, ⟨248, true, (89111/250000)⟩, ⟨14, true, (176019/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [65, 21, 14], ⟨156, true, (350871/1000000)⟩⟩, ⟨.polynomial 64, [22, 17, 30], ⟨569, true, (43643/125000)⟩⟩, ⟨.polynomial 78, [38, 18, 65], ⟨589, true, (70879/200000)⟩⟩, ⟨.polynomial 1, [13, 89, 12, 42, 59], ⟨15, true, (35663/250000)⟩⟩, ⟨.polynomial 7, [14, 77, 95, 78, 62], ⟨356, true, (3543/20000)⟩⟩, ⟨.polynomial 65, [14, 45, 95, 79, 64], ⟨138, true, (221787/1000000)⟩⟩, ⟨.polynomial 8, [16, 86, 93, 39, 68], ⟨357, true, (78381/500000)⟩⟩, ⟨.polynomial 9, [17, 71, 3, 9, 52], ⟨59, true, (144849/1000000)⟩⟩]
def state54 : List Endpoint := [⟨59, true, (144849/1000000)⟩, ⟨357, true, (78381/500000)⟩, ⟨138, true, (221787/1000000)⟩, ⟨356, true, (3543/20000)⟩, ⟨15, true, (35663/250000)⟩, ⟨589, true, (70879/200000)⟩, ⟨569, true, (43643/125000)⟩, ⟨156, true, (350871/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 10, [17, 72, 94, 82, 62], ⟨139, true, (126113/1000000)⟩⟩, ⟨.polynomial 79, [88, 6, 40, 73, 58], ⟨189, true, (23463/250000)⟩⟩, ⟨.polynomial 13, [92, 101, 36, 105, 91, 19, 70], ⟨126, true, (144613/1000000)⟩⟩, ⟨.polynomial 75, [48, 19, 9, 106, 15, 102, 70], ⟨269, true, (12861/100000)⟩⟩, ⟨.polynomial 66, [75, 53, 2, 92, 40, 17, 61], ⟨178, true, (114767/1000000)⟩⟩, ⟨.polynomial 67, [89, 91, 39, 96, 86, 19, 61], ⟨346, true, (36231/250000)⟩⟩, ⟨.polynomial 68, [94, 15, 17, 84, 19, 81, 64], ⟨578, true, (133347/1000000)⟩⟩, ⟨.polynomial 24, [55, 38, 26, 88, 105, 14, 74], ⟨168, true, (91669/500000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (91669/500000)⟩, ⟨578, true, (133347/1000000)⟩, ⟨346, true, (36231/250000)⟩, ⟨178, true, (114767/1000000)⟩, ⟨269, true, (12861/100000)⟩, ⟨126, true, (144613/1000000)⟩, ⟨189, true, (23463/250000)⟩, ⟨139, true, (126113/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 76, [56, 38, 27, 87, 106, 14, 75], ⟨689, true, (36497/200000)⟩⟩, ⟨.polynomial 26, [27, 45, 13, 52, 26, 33, 62], ⟨79, true, (152843/1000000)⟩⟩, ⟨.polynomial 27, [28, 81, 58, 0, 108, 34, 71], ⟨379, true, (69249/500000)⟩⟩, ⟨.polynomial 28, [101, 82, 51, 85, 25, 47, 63], ⟨279, true, (82883/500000)⟩⟩, ⟨.polynomial 34, [108, 2, 86], ⟨49, true, (338843/1000000)⟩⟩, ⟨.polynomial 35, [105, 102, 7], ⟨234, true, (82731/250000)⟩⟩, ⟨.polynomial 40, [11, 100, 6], ⟨128, true, (420951/1000000)⟩⟩, ⟨.polynomial 77, [101, 11, 6], ⟨289, true, (80819/200000)⟩⟩]
def state56 : List Endpoint := [⟨289, true, (80819/200000)⟩, ⟨128, true, (420951/1000000)⟩, ⟨234, true, (82731/250000)⟩, ⟨49, true, (338843/1000000)⟩, ⟨279, true, (82883/500000)⟩, ⟨379, true, (69249/500000)⟩, ⟨79, true, (152843/1000000)⟩, ⟨689, true, (36497/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 70, [42, 5, 90], ⟨349, true, (429129/1000000)⟩⟩, ⟨.polynomial 41, [18, 6, 41], ⟨359, true, (26459/62500)⟩⟩, ⟨.polynomial 42, [93, 43, 13], ⟨148, true, (189113/500000)⟩⟩, ⟨.polynomial 71, [92, 12, 14], ⟨158, true, (170557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [89, 106, 113, 121, 10, 8, 91], ⟨679, true, (119063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 24, 53, 120, 115, 20, 93], ⟨169, true, (13307/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 23, 117, 43, 116, 21, 94], ⟨179, true, (48259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [89, 104, 54, 122, 42, 71, 3], ⟨568, true, (50053/250000)⟩⟩]
def state57 : List Endpoint := [⟨568, true, (50053/250000)⟩, ⟨179, true, (48259/500000)⟩, ⟨169, true, (13307/125000)⟩, ⟨679, true, (119063/1000000)⟩, ⟨158, true, (170557/500000)⟩, ⟨148, true, (189113/500000)⟩, ⟨359, true, (26459/62500)⟩, ⟨349, true, (429129/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨568, true, (50053/250000)⟩, ⟨179, true, (48259/500000)⟩, ⟨169, true, (13307/125000)⟩, ⟨679, true, (119063/1000000)⟩, ⟨148, true, (189113/500000)⟩, ⟨359, true, (26459/62500)⟩, ⟨349, true, (429129/1000000)⟩, ⟨289, true, (80819/200000)⟩, ⟨128, true, (420951/1000000)⟩, ⟨234, true, (82731/250000)⟩, ⟨49, true, (338843/1000000)⟩, ⟨279, true, (82883/500000)⟩, ⟨379, true, (69249/500000)⟩, ⟨168, true, (91669/500000)⟩, ⟨578, true, (133347/1000000)⟩, ⟨346, true, (36231/250000)⟩, ⟨178, true, (114767/1000000)⟩, ⟨126, true, (144613/1000000)⟩, ⟨59, true, (144849/1000000)⟩, ⟨357, true, (78381/500000)⟩, ⟨138, true, (221787/1000000)⟩, ⟨356, true, (3543/20000)⟩, ⟨489, true, (356459/1000000)⟩, ⟨278, true, (42891/125000)⟩, ⟨248, true, (89111/250000)⟩, ⟨14, true, (176019/500000)⟩, ⟨39, true, (350107/1000000)⟩, ⟨13, true, (176131/500000)⟩, ⟨35, true, (35683/50000)⟩, ⟨137, true, (99881/500000)⟩, ⟨17, true, (83019/500000)⟩, ⟨579, true, (32021/250000)⟩, ⟨567, true, (1594/15625)⟩, ⟨256, true, (125979/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨489, false, (8565634809/12500000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨134, false, (6840687377/7812500000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 24, 25, 26, 27, 32, 35, 38, 39, 40, 41, 42, 44, 47, 48, 53, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 64, 77, 83, 25, 68, 4], ⟨146, true, (393727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 60, 31, 81, 86, 74, 18], ⟨267, true, (49689/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [50, 61, 32, 82, 84, 69, 22], ⟨378, true, (65951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 18, 76, 79, 89, 30, 28], ⟨16, true, (166291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [49, 19, 77, 80, 88, 30, 14], ⟨69, true, (4103/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [49, 70, 22, 81, 29, 72, 9], ⟨468, true, (170483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [50, 71, 23, 82, 29, 3, 22], ⟨678, true, (150779/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [49, 38, 18, 79, 16, 76, 13], ⟨347, true, (49413/250000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (49413/250000)⟩, ⟨678, true, (150779/1000000)⟩, ⟨468, true, (170483/1000000)⟩, ⟨69, true, (4103/25000)⟩, ⟨16, true, (166291/1000000)⟩, ⟨378, true, (65951/500000)⟩, ⟨267, true, (49689/500000)⟩, ⟨146, true, (393727/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [50, 39, 19, 80, 32, 69, 30], ⟨478, true, (341/2000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 68, 38, 1, 14, 69, 65], ⟨579, true, (64043/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 68, 22, 2, 37, 35, 88], ⟨17, true, (16607/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [47, 66, 69, 2, 10, 24, 13], ⟨167, true, (155877/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 28, 26, 69, 40, 39, 94], ⟨37, true, (351861/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 29, 27, 70, 34, 78, 77], ⟨367, true, (20959/200000)⟩⟩, ⟨.polynomial 48, [42, 64], ⟨58, true, (113309/250000)⟩⟩, ⟨.polynomial 49, [1, 47], ⟨35, true, (713661/1000000)⟩⟩]
def state59 : List Endpoint := [⟨35, true, (713661/1000000)⟩, ⟨58, true, (113309/250000)⟩, ⟨367, true, (20959/200000)⟩, ⟨37, true, (351861/1000000)⟩, ⟨167, true, (155877/1000000)⟩, ⟨17, true, (16607/100000)⟩, ⟨579, true, (64043/500000)⟩, ⟨478, true, (341/2000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [99, 12, 81], ⟨13, true, (352291/1000000)⟩⟩, ⟨.polynomial 53, [100, 12, 80], ⟨39, true, (8753/25000)⟩⟩, ⟨.polynomial 54, [98, 7, 77], ⟨14, true, (35207/100000)⟩⟩, ⟨.polynomial 56, [92, 89, 13], ⟨248, true, (356483/1000000)⟩⟩, ⟨.polynomial 57, [53, 90, 20], ⟨258, true, (419191/1000000)⟩⟩, ⟨.polynomial 73, [93, 32, 11], ⟨259, true, (96713/250000)⟩⟩, ⟨.polynomial 59, [20, 92, 15], ⟨278, true, (343157/1000000)⟩⟩, ⟨.polynomial 74, [42, 35, 13], ⟨359, true, (211673/500000)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (211673/500000)⟩, ⟨278, true, (343157/1000000)⟩, ⟨259, true, (96713/250000)⟩, ⟨258, true, (419191/1000000)⟩, ⟨248, true, (356483/1000000)⟩, ⟨14, true, (35207/100000)⟩, ⟨39, true, (8753/25000)⟩, ⟨13, true, (352291/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 61, [83, 15, 40], ⟨148, true, (378267/1000000)⟩⟩, ⟨.polynomial 62, [16, 83, 80], ⟨489, true, (713/2000)⟩⟩, ⟨.polynomial 63, [83, 58, 14], ⟨156, true, (350893/1000000)⟩⟩, ⟨.polynomial 64, [59, 17, 30], ⟨569, true, (69833/200000)⟩⟩, ⟨.polynomial 78, [42, 18, 83], ⟨589, true, (354433/1000000)⟩⟩, ⟨.polynomial 1, [13, 107, 12, 47, 78], ⟨15, true, (142683/1000000)⟩⟩, ⟨.polynomial 3, [14, 97, 112, 99, 83], ⟨358, true, (61343/500000)⟩⟩, ⟨.polynomial 65, [14, 0, 113, 97, 83], ⟨138, true, (221791/1000000)⟩⟩]
def state61 : List Endpoint := [⟨138, true, (221791/1000000)⟩, ⟨358, true, (61343/500000)⟩, ⟨15, true, (142683/1000000)⟩, ⟨589, true, (354433/1000000)⟩, ⟨569, true, (69833/200000)⟩, ⟨156, true, (350893/1000000)⟩, ⟨489, true, (713/2000)⟩, ⟨148, true, (378267/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨138, true, (221791/1000000)⟩, ⟨358, true, (61343/500000)⟩, ⟨15, true, (142683/1000000)⟩, ⟨589, true, (354433/1000000)⟩, ⟨569, true, (69833/200000)⟩, ⟨156, true, (350893/1000000)⟩, ⟨489, true, (713/2000)⟩, ⟨148, true, (378267/1000000)⟩, ⟨359, true, (211673/500000)⟩, ⟨278, true, (343157/1000000)⟩, ⟨259, true, (96713/250000)⟩, ⟨258, true, (419191/1000000)⟩, ⟨248, true, (356483/1000000)⟩, ⟨14, true, (35207/100000)⟩, ⟨39, true, (8753/25000)⟩, ⟨13, true, (352291/1000000)⟩, ⟨35, true, (713661/1000000)⟩, ⟨58, true, (113309/250000)⟩, ⟨37, true, (351861/1000000)⟩, ⟨17, true, (16607/100000)⟩, ⟨579, true, (64043/500000)⟩, ⟨478, true, (341/2000)⟩, ⟨347, true, (49413/250000)⟩, ⟨69, true, (4103/25000)⟩, ⟨16, true, (166291/1000000)⟩, ⟨146, true, (393727/1000000)⟩, ⟨179, true, (48259/500000)⟩, ⟨289, true, (80819/200000)⟩, ⟨128, true, (420951/1000000)⟩, ⟨379, true, (69249/500000)⟩, ⟨357, true, (78381/500000)⟩, ⟨356, true, (3543/20000)⟩, ⟨567, true, (1594/15625)⟩, ⟨256, true, (125979/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨15, false, (16463531941/25000000000)⟩, ⟨14, false, (188131/250000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨28, false, (4731727333/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (270378394737/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 27, 28, 31, 33, 39, 40, 44, 51, 53, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 9, [16, 54, 2, 8, 37], ⟨59, true, (144867/1000000)⟩⟩, ⟨.polynomial 10, [16, 55, 76, 64, 46], ⟨139, true, (126117/1000000)⟩⟩, ⟨.polynomial 79, [70, 5, 29, 56, 42], ⟨189, true, (18773/200000)⟩⟩, ⟨.polynomial 13, [74, 83, 28, 87, 73, 18, 54], ⟨126, true, (144627/1000000)⟩⟩, ⟨.polynomial 75, [37, 18, 8, 88, 14, 84, 54], ⟨269, true, (6431/50000)⟩⟩, ⟨.polynomial 66, [58, 39, 2, 74, 31, 16, 45], ⟨178, true, (114771/1000000)⟩⟩, ⟨.polynomial 67, [71, 73, 31, 78, 68, 18, 45], ⟨346, true, (144939/1000000)⟩⟩, ⟨.polynomial 68, [76, 14, 16, 66, 18, 64, 48], ⟨578, true, (133357/1000000)⟩⟩]
def state62 : List Endpoint := [⟨578, true, (133357/1000000)⟩, ⟨346, true, (144939/1000000)⟩, ⟨178, true, (114771/1000000)⟩, ⟨269, true, (6431/50000)⟩, ⟨126, true, (144627/1000000)⟩, ⟨189, true, (18773/200000)⟩, ⟨139, true, (126117/1000000)⟩, ⟨59, true, (144867/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 24, [9, 32, 25, 70, 87, 13, 58], ⟨168, true, (3667/20000)⟩⟩, ⟨.polynomial 76, [10, 32, 26, 69, 88, 13, 59], ⟨689, true, (36499/200000)⟩⟩, ⟨.polynomial 26, [26, 36, 12, 39, 25, 30, 47], ⟨79, true, (19107/125000)⟩⟩, ⟨.polynomial 27, [27, 64, 12, 0, 90, 31, 55], ⟨379, true, (138501/1000000)⟩⟩, ⟨.polynomial 28, [83, 65, 40, 68, 24, 38, 48], ⟨279, true, (82891/500000)⟩⟩, ⟨.polynomial 34, [90, 2, 69], ⟨49, true, (42357/125000)⟩⟩, ⟨.polynomial 35, [87, 84, 7], ⟨234, true, (330939/1000000)⟩⟩, ⟨.polynomial 39, [84, 2, 35], ⟨259, true, (96717/250000)⟩⟩]
def state63 : List Endpoint := [⟨259, true, (96717/250000)⟩, ⟨234, true, (330939/1000000)⟩, ⟨49, true, (42357/125000)⟩, ⟨279, true, (82891/500000)⟩, ⟨379, true, (138501/1000000)⟩, ⟨79, true, (19107/125000)⟩, ⟨689, true, (36499/200000)⟩, ⟨168, true, (3667/20000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 40, [12, 83, 7], ⟨128, true, (420977/1000000)⟩⟩, ⟨.polynomial 77, [84, 12, 7], ⟨289, true, (80823/200000)⟩⟩, ⟨.polynomial 70, [40, 6, 74], ⟨349, true, (429153/1000000)⟩⟩, ⟨.polynomial 41, [49, 7, 39], ⟨359, true, (423349/1000000)⟩⟩, ⟨.polynomial 42, [77, 41, 14], ⟨148, true, (378271/1000000)⟩⟩, ⟨.polynomial 71, [76, 13, 15], ⟨158, true, (42641/125000)⟩⟩, ⟨.polynomial 80, [14, 42, 75], ⟨589, true, (354443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [75, 90, 97, 105, 12, 10, 76], ⟨679, true, (119069/1000000)⟩⟩]
def state64 : List Endpoint := [⟨679, true, (119069/1000000)⟩, ⟨589, true, (354443/1000000)⟩, ⟨158, true, (42641/125000)⟩, ⟨148, true, (378271/1000000)⟩, ⟨359, true, (423349/1000000)⟩, ⟨349, true, (429153/1000000)⟩, ⟨289, true, (80823/200000)⟩, ⟨128, true, (420977/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 54, 100, 42, 99, 22, 78], ⟨179, true, (96519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [74, 87, 49, 105, 42, 26, 3], ⟨568, true, (40043/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 87, 100, 106, 39, 91, 5], ⟨146, true, (78751/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [73, 84, 46, 104, 109, 97, 23], ⟨267, true, (4969/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 85, 47, 105, 107, 92, 28], ⟨378, true, (131903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [72, 22, 99, 102, 112, 44, 42], ⟨16, true, (166299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 23, 100, 103, 111, 44, 16], ⟨69, true, (41031/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [73, 93, 27, 104, 43, 95, 10], ⟨468, true, (34099/200000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (34099/200000)⟩, ⟨69, true, (41031/250000)⟩, ⟨16, true, (166299/1000000)⟩, ⟨378, true, (131903/1000000)⟩, ⟨267, true, (4969/50000)⟩, ⟨146, true, (78751/200000)⟩, ⟨568, true, (40043/200000)⟩, ⟨179, true, (96519/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨468, true, (34099/200000)⟩, ⟨69, true, (41031/250000)⟩, ⟨16, true, (166299/1000000)⟩, ⟨378, true, (131903/1000000)⟩, ⟨267, true, (4969/50000)⟩, ⟨146, true, (78751/200000)⟩, ⟨568, true, (40043/200000)⟩, ⟨179, true, (96519/1000000)⟩, ⟨679, true, (119069/1000000)⟩, ⟨589, true, (354443/1000000)⟩, ⟨359, true, (423349/1000000)⟩, ⟨349, true, (429153/1000000)⟩, ⟨289, true, (80823/200000)⟩, ⟨128, true, (420977/1000000)⟩, ⟨259, true, (96717/250000)⟩, ⟨234, true, (330939/1000000)⟩, ⟨279, true, (82891/500000)⟩, ⟨379, true, (138501/1000000)⟩, ⟨578, true, (133357/1000000)⟩, ⟨178, true, (114771/1000000)⟩, ⟨126, true, (144627/1000000)⟩, ⟨59, true, (144867/1000000)⟩, ⟨358, true, (61343/500000)⟩, ⟨489, true, (713/2000)⟩, ⟨278, true, (343157/1000000)⟩, ⟨248, true, (356483/1000000)⟩, ⟨14, true, (35207/100000)⟩, ⟨13, true, (352291/1000000)⟩, ⟨35, true, (713661/1000000)⟩, ⟨579, true, (64043/500000)⟩, ⟨357, true, (78381/500000)⟩, ⟨356, true, (3543/20000)⟩, ⟨567, true, (1594/15625)⟩, ⟨256, true, (125979/1000000)⟩, ⟨125, true, (99639/250000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨349, false, (82095548117/100000000000)⟩, ⟨128, false, (16518009833/20000000000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨38, false, (58864780391/125000000000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨34, false, (8249903941/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (536949/1000000)⟩, ⟨345, true, (12489/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 24, 26, 28, 31, 33, 38, 41, 44, 45, 47, 48, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [42, 59, 20, 69, 24, 3, 19], ⟨678, true, (75393/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [41, 30, 17, 66, 16, 63, 12], ⟨347, true, (197659/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [42, 31, 18, 67, 27, 57, 25], ⟨478, true, (170513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 56, 20, 1, 30, 29, 74], ⟨17, true, (519/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 23, 22, 56, 35, 63, 62], ⟨367, true, (26199/250000)⟩⟩, ⟨.polynomial 48, [33, 51], ⟨58, true, (453237/1000000)⟩⟩, ⟨.polynomial 49, [1, 38], ⟨35, true, (356831/500000)⟩⟩, ⟨.polynomial 52, [82, 9, 66], ⟨13, true, (352299/1000000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (352299/1000000)⟩, ⟨35, true, (356831/500000)⟩, ⟨58, true, (453237/1000000)⟩, ⟨367, true, (26199/250000)⟩, ⟨17, true, (519/3125)⟩, ⟨478, true, (170513/1000000)⟩, ⟨347, true, (197659/1000000)⟩, ⟨678, true, (75393/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 53, [83, 9, 65], ⟨39, true, (87531/250000)⟩⟩, ⟨.polynomial 54, [81, 5, 63], ⟨14, true, (4401/12500)⟩⟩, ⟨.polynomial 56, [76, 73, 10], ⟨248, true, (71299/200000)⟩⟩, ⟨.polynomial 57, [44, 74, 17], ⟨258, true, (209597/500000)⟩⟩, ⟨.polynomial 59, [16, 75, 11], ⟨278, true, (171583/500000)⟩⟩, ⟨.polynomial 61, [67, 10, 32], ⟨148, true, (94571/250000)⟩⟩, ⟨.polynomial 62, [11, 67, 64], ⟨489, true, (356513/1000000)⟩⟩, ⟨.polynomial 64, [47, 44, 23], ⟨569, true, (349171/1000000)⟩⟩]
def state67 : List Endpoint := [⟨569, true, (349171/1000000)⟩, ⟨489, true, (356513/1000000)⟩, ⟨148, true, (94571/250000)⟩, ⟨278, true, (171583/500000)⟩, ⟨258, true, (209597/500000)⟩, ⟨248, true, (71299/200000)⟩, ⟨14, true, (4401/12500)⟩, ⟨39, true, (87531/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 1, [9, 87, 8, 37, 61], ⟨15, true, (35673/250000)⟩⟩, ⟨.polynomial 9, [10, 68, 0, 27, 54], ⟨59, true, (18109/125000)⟩⟩, ⟨.polynomial 79, [82, 27, 30, 69, 58], ⟨189, true, (93869/1000000)⟩⟩, ⟨.polynomial 13, [86, 94, 24, 97, 85, 11, 68], ⟨126, true, (144631/1000000)⟩⟩, ⟨.polynomial 75, [53, 11, 4, 98, 34, 95, 68], ⟨269, true, (128623/1000000)⟩⟩, ⟨.polynomial 66, [71, 55, 2, 86, 28, 9, 61], ⟨178, true, (28693/250000)⟩⟩, ⟨.polynomial 19, [84, 98, 95, 91, 15, 88, 71], ⟨256, true, (6299/50000)⟩⟩, ⟨.polynomial 67, [84, 86, 28, 91, 82, 12, 62], ⟨346, true, (9059/62500)⟩⟩]
def state68 : List Endpoint := [⟨346, true, (9059/62500)⟩, ⟨256, true, (6299/50000)⟩, ⟨178, true, (28693/250000)⟩, ⟨269, true, (128623/1000000)⟩, ⟨126, true, (144631/1000000)⟩, ⟨189, true, (93869/1000000)⟩, ⟨59, true, (18109/125000)⟩, ⟨15, true, (35673/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨346, true, (9059/62500)⟩, ⟨256, true, (6299/50000)⟩, ⟨178, true, (28693/250000)⟩, ⟨269, true, (128623/1000000)⟩, ⟨126, true, (144631/1000000)⟩, ⟨59, true, (18109/125000)⟩, ⟨569, true, (349171/1000000)⟩, ⟨489, true, (356513/1000000)⟩, ⟨148, true, (94571/250000)⟩, ⟨278, true, (171583/500000)⟩, ⟨258, true, (209597/500000)⟩, ⟨248, true, (71299/200000)⟩, ⟨14, true, (4401/12500)⟩, ⟨13, true, (352299/1000000)⟩, ⟨35, true, (356831/500000)⟩, ⟨58, true, (453237/1000000)⟩, ⟨478, true, (170513/1000000)⟩, ⟨69, true, (41031/250000)⟩, ⟨16, true, (166299/1000000)⟩, ⟨378, true, (131903/1000000)⟩, ⟨267, true, (4969/50000)⟩, ⟨179, true, (96519/1000000)⟩, ⟨128, true, (420977/1000000)⟩, ⟨379, true, (138501/1000000)⟩, ⟨358, true, (61343/500000)⟩, ⟨579, true, (64043/500000)⟩, ⟨357, true, (78381/500000)⟩, ⟨125, true, (99639/250000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨148, false, (727442679/976562500)⟩, ⟨135, false, (87511/100000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨123, false, (65854156217/100000000000)⟩, ⟨234, false, (13153515877/20000000000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨13, false, (16463531941/25000000000)⟩, ⟨35, false, (87511/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536949/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 25, 26, 27, 28, 31, 37, 41, 46, 53, 54, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 87, 88, 89, 90, 91, 93, 94, 95, 98, 99, 101, 102] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 68, [51, 8, 9, 45, 10, 43, 32], ⟨578, true, (133361/1000000)⟩⟩, ⟨.polynomial 76, [25, 18, 16, 47, 58, 7, 39], ⟨689, true, (182497/1000000)⟩⟩, ⟨.polynomial 28, [55, 41, 24, 44, 13, 23, 31], ⟨279, true, (165787/1000000)⟩⟩, ⟨.polynomial 77, [52, 6, 1], ⟨289, true, (10103/25000)⟩⟩, ⟨.polynomial 42, [47, 20, 6], ⟨148, true, (75657/200000)⟩⟩, ⟨.polynomial 71, [46, 4, 7], ⟨158, true, (341133/1000000)⟩⟩, ⟨.polynomial 80, [5, 31, 45], ⟨589, true, (354447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [44, 54, 25, 65, 22, 31, 1], ⟨568, true, (25027/125000)⟩⟩]
def state69 : List Endpoint := [⟨568, true, (25027/125000)⟩, ⟨589, true, (354447/1000000)⟩, ⟨158, true, (341133/1000000)⟩, ⟨148, true, (75657/200000)⟩, ⟨289, true, (10103/25000)⟩, ⟨279, true, (165787/1000000)⟩, ⟨689, true, (182497/1000000)⟩, ⟨578, true, (133361/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 8, 60, 62, 67, 21, 20], ⟨16, true, (83151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [42, 56, 13, 63, 20, 57, 4], ⟨468, true, (170499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [43, 57, 14, 64, 19, 29, 12], ⟨678, true, (37697/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [42, 36, 8, 62, 22, 55, 18], ⟨478, true, (42629/250000)⟩⟩, ⟨.polynomial 52, [70, 3, 59], ⟨13, true, (176151/500000)⟩⟩, ⟨.polynomial 56, [65, 62, 3], ⟨248, true, (356499/1000000)⟩⟩, ⟨.polynomial 57, [15, 63, 6], ⟨258, true, (104799/250000)⟩⟩, ⟨.polynomial 59, [35, 64, 4], ⟨278, true, (5362/15625)⟩⟩]
def state70 : List Endpoint := [⟨278, true, (5362/15625)⟩, ⟨258, true, (104799/250000)⟩, ⟨248, true, (356499/1000000)⟩, ⟨13, true, (176151/500000)⟩, ⟨478, true, (42629/250000)⟩, ⟨678, true, (37697/250000)⟩, ⟨468, true, (170499/1000000)⟩, ⟨16, true, (83151/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨278, true, (5362/15625)⟩, ⟨258, true, (104799/250000)⟩, ⟨248, true, (356499/1000000)⟩, ⟨13, true, (176151/500000)⟩, ⟨478, true, (42629/250000)⟩, ⟨589, true, (354447/1000000)⟩, ⟨289, true, (10103/25000)⟩, ⟨178, true, (28693/250000)⟩, ⟨59, true, (18109/125000)⟩, ⟨35, true, (356831/500000)⟩, ⟨179, true, (96519/1000000)⟩, ⟨379, true, (138501/1000000)⟩, ⟨358, true, (61343/500000)⟩, ⟨579, true, (64043/500000)⟩, ⟨357, true, (78381/500000)⟩, ⟨125, true, (99639/250000)⟩, ⟨158, false, (81872983329/100000000000)⟩, ⟨135, false, (87511/100000)⟩, ⟨259, false, (150307/200000)⟩, ⟨124, false, (68446847/78125000)⟩, ⟨58, false, (218156445343/250000000000)⟩, ⟨39, false, (6428090261/7812500000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (485767833/3906250000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 9, 12, 18, 21, 30, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 51, 52, 55, 56, 57, 59, 61, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 76] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [25, 4, 7], ⟨148, true, (23643/62500)⟩⟩, ⟨.polynomial 1, [10, 35, 4, 9, 22], ⟨15, true, (28539/200000)⟩⟩, ⟨.polynomial 79, [31, 7, 8, 25, 20], ⟨189, true, (9387/100000)⟩⟩, ⟨.polynomial 66, [25, 18, 0, 33, 13, 4, 21], ⟨178, true, (114773/1000000)⟩⟩, ⟨.polynomial 68, [34, 3, 4, 30, 5, 29, 23], ⟨578, true, (66681/500000)⟩⟩, ⟨.polynomial 26, [14, 15, 3, 16, 8, 18, 22], ⟨79, true, (152861/1000000)⟩⟩, ⟨.polynomial 27, [15, 28, 18, 0, 41, 19, 26], ⟨379, true, (69251/500000)⟩⟩, ⟨.polynomial 41, [21, 0, 20], ⟨359, true, (8467/20000)⟩⟩]
def state71 : List Endpoint := [⟨359, true, (8467/20000)⟩, ⟨379, true, (69251/500000)⟩, ⟨79, true, (152861/1000000)⟩, ⟨578, true, (66681/500000)⟩, ⟨178, true, (114773/1000000)⟩, ⟨189, true, (9387/100000)⟩, ⟨15, true, (28539/200000)⟩, ⟨148, true, (23643/62500)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [24, 4, 3, 32, 17, 11, 43], ⟨37, true, (5498/15625)⟩⟩]
def state72 : List Endpoint := [⟨37, true, (5498/15625)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-356831/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-176151/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-356499/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-8467/20000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-5498/15625),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-5362/15625),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [((168708773161/219065500000),[]), (-1,[6]), (-1,[7])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (356831/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((356831/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (176151/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((176151/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (356499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((356499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨359, true, (8467/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((8467/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (5498/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((5498/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (5362/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((5362/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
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
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((24961/200000),(235273/500000)), ((24787/200000),(21537/50000)), ((15673/25000),(108627/125000)), ((283513/500000),(108627/125000)), ((15673/25000),(108627/125000)), ((311849/500000),(175039/200000)), ((186499/500000),(125769/200000)), ((28257/200000),(374889/1000000)), ((490723/1000000),(136077/200000)), ((458731/1000000),(24369/31250)), ((79751/100000),1), ((16013/100000),(11581/25000)), ((24787/200000),(223393/500000)), ((783453/1000000),1)]

def box0 : Box := [((61869/500000),(236841/500000)), ((4943/40000),(463247/1000000)), ((568291/1000000),(437537/500000)), ((268719/500000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(438131/500000)), ((353757/1000000),(645403/1000000)), ((61869/500000),(75801/200000)), ((490723/1000000),(138551/200000)), ((213497/500000),(156589/200000)), ((739027/1000000),1), ((65337/500000),(234173/500000)), ((4943/40000),(5647/12500)), ((141689/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(65337/500000)⟩, ⟨1,2,true,(568291/1000000)⟩, ⟨2,0,false,(236841/500000)⟩, ⟨3,3,true,(268719/500000)⟩, ⟨3,11,false,(234173/500000)⟩, ⟨4,2,false,(437537/500000)⟩, ⟨4,10,true,(739027/1000000)⟩, ⟨5,12,false,(5647/12500)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61869/500000),(236841/500000)), ((4943/40000),(115793/250000)), ((568291/1000000),(437537/500000)), ((268719/500000),(87511/100000)), ((77149/125000),(87511/100000)), ((536949/1000000),(438131/500000)), ((70757/200000),(322679/500000)), ((15469/125000),(75759/200000)), ((490723/1000000),(138551/200000)), ((213497/500000),(782697/1000000)), ((739027/1000000),1), ((65337/500000),(234173/500000)), ((4943/40000),(5647/12500)), ((708609/1000000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(708609/1000000)⟩, ⟨7,7,true,(15469/125000)⟩, ⟨8,6,false,(322679/500000)⟩, ⟨9,9,false,(782697/1000000)⟩, ⟨10,7,false,(75759/200000)⟩, ⟨11,1,false,(115793/250000)⟩, ⟨11,6,true,(70757/200000)⟩, ⟨12,4,true,(77149/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15469/125000),(236841/500000)), ((4943/40000),(115793/250000)), ((77149/125000),(437537/500000)), ((268719/500000),(87511/100000)), ((77149/125000),(437537/500000)), ((268719/500000),(109531/125000)), ((70757/200000),(322679/500000)), ((15469/125000),(75759/200000)), ((490723/1000000),(138519/200000)), ((89259/200000),(782697/1000000)), ((739027/1000000),1), ((65337/500000),(234173/500000)), ((4943/40000),(5647/12500)), ((708609/1000000),1)]
def cutGroup2 : List Cut := [⟨12,8,false,(138519/200000)⟩, ⟨13,9,true,(106977/250000)⟩, ⟨14,9,true,(89259/200000)⟩, ⟨15,5,true,(268719/500000)⟩, ⟨16,2,true,(77149/125000)⟩, ⟨16,4,false,(437537/500000)⟩, ⟨17,0,true,(15469/125000)⟩, ⟨18,5,false,(109531/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15469/125000),(118413/250000)), ((30897/250000),(115793/250000)), ((12371/20000),(437537/500000)), ((565713/1000000),(437537/500000)), ((77149/125000),(437537/500000)), ((30969/50000),(109531/125000)), ((70757/200000),(322679/500000)), ((15469/125000),(75759/200000)), ((490723/1000000),(138519/200000)), ((89259/200000),(782697/1000000)), ((739027/1000000),1), ((79471/500000),(234173/500000)), ((30897/250000),(5647/12500)), ((708609/1000000),1)]
def cutGroup3 : List Cut := [⟨19,12,true,(30897/250000)⟩, ⟨20,1,true,(30897/250000)⟩, ⟨21,2,true,(12371/20000)⟩, ⟨21,5,true,(30969/50000)⟩, ⟨22,3,false,(437537/500000)⟩, ⟨0,11,true,(79471/500000)⟩, ⟨2,0,false,(118413/250000)⟩, ⟨3,3,true,(565713/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15469/125000),(118413/250000)), ((30897/250000),(115793/250000)), ((12371/20000),(108767/125000)), ((565713/1000000),(437537/500000)), ((77149/125000),(437537/500000)), ((30969/50000),(109531/125000)), ((70757/200000),(320149/500000)), ((124573/1000000),(75759/200000)), ((490723/1000000),(138519/200000)), ((89259/200000),(48917/62500)), ((79411/100000),1), ((79471/500000),(468303/1000000)), ((30897/250000),(112931/250000)), ((194853/250000),1)]
def cutGroup4 : List Cut := [⟨3,11,false,(468303/1000000)⟩, ⟨4,2,false,(108767/125000)⟩, ⟨4,10,true,(79411/100000)⟩, ⟨5,12,false,(112931/250000)⟩, ⟨6,13,true,(194853/250000)⟩, ⟨7,7,true,(124573/1000000)⟩, ⟨8,6,false,(320149/500000)⟩, ⟨9,9,false,(48917/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15469/125000),(118413/250000)), ((30897/250000),(112497/250000)), ((620857/1000000),(108767/125000)), ((565713/1000000),(437537/500000)), ((620857/1000000),(437537/500000)), ((30969/50000),(109531/125000)), ((363767/1000000),(320149/500000)), ((66849/500000),(9469/25000)), ((490723/1000000),(689691/1000000)), ((229071/500000),(48917/62500)), ((79411/100000),1), ((79471/500000),(468303/1000000)), ((30897/250000),(112931/250000)), ((194853/250000),1)]
def cutGroup5 : List Cut := [⟨23,7,true,(66849/500000)⟩, ⟨10,7,false,(9469/25000)⟩, ⟨11,1,false,(112497/250000)⟩, ⟨11,6,true,(363767/1000000)⟩, ⟨12,4,true,(620857/1000000)⟩, ⟨12,8,false,(689691/1000000)⟩, ⟨14,9,true,(229071/500000)⟩, ⟨16,2,true,(620857/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124573/1000000),(118413/250000)), ((61929/500000),(112497/250000)), ((620857/1000000),(108767/125000)), ((565713/1000000),(108767/125000)), ((620857/1000000),(108767/125000)), ((124579/200000),(875427/1000000)), ((363767/1000000),(39777/62500)), ((66849/500000),(9469/25000)), ((490723/1000000),(689691/1000000)), ((229071/500000),(48917/62500)), ((79411/100000),1), ((79471/500000),(468303/1000000)), ((61929/500000),(112931/250000)), ((194853/250000),1)]
def cutGroup6 : List Cut := [⟨16,4,false,(108767/125000)⟩, ⟨17,0,true,(124573/1000000)⟩, ⟨18,5,false,(875427/1000000)⟩, ⟨19,12,true,(61929/500000)⟩, ⟨20,1,true,(61929/500000)⟩, ⟨21,5,true,(124579/200000)⟩, ⟨24,6,false,(39777/62500)⟩, ⟨22,3,false,(108767/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62309/500000),(235273/500000)), ((61929/500000),(112497/250000)), ((620857/1000000),(108627/125000)), ((283513/500000),(108767/125000)), ((620857/1000000),(108767/125000)), ((124579/200000),(875427/1000000)), ((363767/1000000),(39777/62500)), ((66849/500000),(9469/25000)), ((490723/1000000),(689691/1000000)), ((229071/500000),(48917/62500)), ((79751/100000),1), ((16013/100000),(11581/25000)), ((61929/500000),(223393/500000)), ((194853/250000),1)]
def cutGroup7 : List Cut := [⟨25,0,true,(62309/500000)⟩, ⟨0,11,true,(16013/100000)⟩, ⟨2,0,false,(235273/500000)⟩, ⟨3,3,true,(283513/500000)⟩, ⟨3,11,false,(11581/25000)⟩, ⟨4,2,false,(108627/125000)⟩, ⟨4,10,true,(79751/100000)⟩, ⟨5,12,false,(223393/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62309/500000),(235273/500000)), ((61929/500000),(21537/50000)), ((620857/1000000),(108627/125000)), ((283513/500000),(108767/125000)), ((620857/1000000),(108767/125000)), ((124579/200000),(437691/500000)), ((186499/500000),(630051/1000000)), ((28257/200000),(374889/1000000)), ((490723/1000000),(689691/1000000)), ((229071/500000),(24369/31250)), ((79751/100000),1), ((16013/100000),(11581/25000)), ((61929/500000),(223393/500000)), ((783453/1000000),1)]
def cutGroup8 : List Cut := [⟨6,5,false,(437691/500000)⟩, ⟨6,13,true,(783453/1000000)⟩, ⟨8,6,false,(630051/1000000)⟩, ⟨9,9,false,(24369/31250)⟩, ⟨23,7,true,(28257/200000)⟩, ⟨10,7,false,(374889/1000000)⟩, ⟨11,1,false,(21537/50000)⟩, ⟨11,6,true,(186499/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((24961/200000),(235273/500000)), ((61929/500000),(21537/50000)), ((15673/25000),(108627/125000)), ((283513/500000),(108767/125000)), ((15673/25000),(108627/125000)), ((124579/200000),(175039/200000)), ((186499/500000),(630051/1000000)), ((28257/200000),(374889/1000000)), ((490723/1000000),(136077/200000)), ((458731/1000000),(24369/31250)), ((79751/100000),1), ((16013/100000),(11581/25000)), ((24787/200000),(223393/500000)), ((783453/1000000),1)]
def cutGroup9 : List Cut := [⟨12,4,true,(15673/25000)⟩, ⟨12,8,false,(136077/200000)⟩, ⟨14,9,true,(458731/1000000)⟩, ⟨16,2,true,(15673/25000)⟩, ⟨16,4,false,(108627/125000)⟩, ⟨17,0,true,(24961/200000)⟩, ⟨18,5,false,(175039/200000)⟩, ⟨19,12,true,(24787/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,1,true,(24787/200000)⟩, ⟨21,5,true,(311849/500000)⟩, ⟨24,6,false,(125769/200000)⟩, ⟨22,3,false,(108627/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-110320160359/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-128568935481/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4114888881/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-15376729829/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((16337155937/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-117502534037/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2048793413/40000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1332319351/6250000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-186620841503/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-6751091117/100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((734109627/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((3952351963/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨378, false, (8850566673/25000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨359, false, (745081/1000000)⟩, ⟨357, false, (378293/1000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨45, false, (14948945267/25000000000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨24, false, (3210914839/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7155921283/20000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (74085807919/250000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨349, true, (85508798933/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨249, true, (405793067829/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨245, true, (5887223237/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (6261298267/25000000000)⟩, ⟨69, true, (128568935481/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (40387133449/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (10051054733/25000000000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (327067685859/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((327067685859/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (3043554723/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((3043554723/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (518042531/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((518042531/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (71013718571/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((71013718571/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (8850566673/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((8850566673/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (30283599673/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((30283599673/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (745081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((745081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (378293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((378293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (108627/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((108627/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20254550319/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20254550319/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (21783031533/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((21783031533/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (32965574283/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((32965574283/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (745081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((745081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (40715848191/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((40715848191/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (62103021359/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((62103021359/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (174885841127/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((174885841127/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (130418233159/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((130418233159/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (80935913787/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((80935913787/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (853049051/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((853049051/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (8151261453/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((8151261453/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (75039/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((75039/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (14948945267/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((14948945267/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (5824571531/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((5824571531/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (8151261453/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((8151261453/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (108627/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((108627/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10210285069/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10210285069/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (46964053089/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((46964053089/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (79621127337/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((79621127337/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (3210914839/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((3210914839/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (7155921283/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-7155921283/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (74085807919/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-74085807919/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (3216968467/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-3216968467/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (15673/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-15673/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (85508798933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-85508798933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4487883791/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4487883791/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (16373/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-16373/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (117502534037/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-117502534037/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (43764573853/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-43764573853/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (405793067829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-405793067829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (468193049/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-468193049/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5887223237/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5887223237/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (6261298267/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-6261298267/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (128568935481/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-128568935481/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (40387133449/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-40387133449/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (10051054733/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-10051054733/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (19419449511/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-19419449511/200000000000))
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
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
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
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
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (-1,[179, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 73, 49], ⟨39, true, (39321/125000)⟩⟩, ⟨.polynomial 1, [92, 65, 90, 67, 12], ⟨24, true, (234363/1000000)⟩⟩, ⟨.polynomial 1, [93, 66, 91, 68, 30], ⟨128, true, (9399/31250)⟩⟩, ⟨.polynomial 2, [69, 61, 68, 0, 17], ⟨126, true, (2106/15625)⟩⟩, ⟨.polynomial 3, [90, 59, 86, 61, 29], ⟨358, true, (24751/200000)⟩⟩, ⟨.polynomial 4, [92, 57, 89, 61, 28], ⟨346, true, (139263/1000000)⟩⟩, ⟨.polynomial 5, [88, 60, 5, 61, 31], ⟨389, true, (152643/1000000)⟩⟩, ⟨.polynomial 6, [93, 59, 91, 60, 30], ⟨356, true, (5887/31250)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (5887/31250)⟩, ⟨389, true, (152643/1000000)⟩, ⟨346, true, (139263/1000000)⟩, ⟨358, true, (24751/200000)⟩, ⟨126, true, (2106/15625)⟩, ⟨128, true, (9399/31250)⟩, ⟨24, true, (234363/1000000)⟩, ⟨39, true, (39321/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [93, 3, 90, 61, 32], ⟨138, true, (120503/500000)⟩⟩, ⟨.polynomial 8, [95, 70, 86, 80, 36], ⟨357, true, (142061/1000000)⟩⟩, ⟨.polynomial 9, [95, 45, 85, 63, 15], ⟨15, true, (69551/500000)⟩⟩, ⟨.polynomial 9, [96, 46, 86, 64, 30], ⟨139, true, (64599/500000)⟩⟩, ⟨.polynomial 10, [95, 73, 89, 81, 19], ⟨27, true, (137179/1000000)⟩⟩, ⟨.polynomial 11, [80, 95, 58, 105, 77, 99, 38], ⟨258, true, (19499/62500)⟩⟩, ⟨.polynomial 12, [80, 96, 56, 106, 78, 99, 39], ⟨128, true, (331759/1000000)⟩⟩, ⟨.polynomial 13, [100, 80, 67, 13, 99, 81, 32], ⟨16, true, (39953/250000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (39953/250000)⟩, ⟨128, true, (331759/1000000)⟩, ⟨258, true, (19499/62500)⟩, ⟨27, true, (137179/1000000)⟩, ⟨139, true, (64599/500000)⟩, ⟨15, true, (69551/500000)⟩, ⟨357, true, (142061/1000000)⟩, ⟨138, true, (120503/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [100, 79, 65, 14, 15, 81, 33], ⟨69, true, (137129/1000000)⟩⟩, ⟨.polynomial 15, [46, 84, 56, 78, 57, 3, 29], ⟨478, true, (304/3125)⟩⟩, ⟨.polynomial 16, [75, 108, 99, 88, 104, 83, 43], ⟨256, true, (62847/500000)⟩⟩, ⟨.polynomial 17, [106, 80, 76, 6, 100, 88, 43], ⟨247, true, (6131/40000)⟩⟩, ⟨.polynomial 18, [77, 109, 101, 88, 106, 84, 45], ⟨258, true, (313553/1000000)⟩⟩, ⟨.polynomial 19, [50, 74, 51, 11, 52, 16, 27], ⟨178, true, (11143/100000)⟩⟩, ⟨.polynomial 20, [87, 13, 80, 78, 86, 74, 38], ⟨468, true, (156089/1000000)⟩⟩, ⟨.polynomial 21, [4, 14, 81, 76, 2, 75, 39], ⟨568, true, (180583/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (180583/1000000)⟩, ⟨468, true, (156089/1000000)⟩, ⟨178, true, (11143/100000)⟩, ⟨258, true, (313553/1000000)⟩, ⟨247, true, (6131/40000)⟩, ⟨256, true, (62847/500000)⟩, ⟨478, true, (304/3125)⟩, ⟨69, true, (137129/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [72, 65, 53, 80, 17, 67, 27], ⟨379, true, (107399/1000000)⟩⟩, ⟨.polynomial 23, [20, 9, 101, 77, 107, 63, 49], ⟨168, true, (161121/1000000)⟩⟩, ⟨.polynomial 24, [21, 9, 102, 75, 108, 59, 50], ⟨689, true, (152323/1000000)⟩⟩, ⟨.polynomial 25, [113, 58, 16, 2, 112, 59, 35], ⟨79, true, (121319/1000000)⟩⟩, ⟨.polynomial 26, [114, 57, 23, 0, 110, 60, 46], ⟨379, true, (123677/1000000)⟩⟩, ⟨.polynomial 27, [95, 58, 14, 69, 93, 60, 32], ⟨279, true, (39617/250000)⟩⟩, ⟨.polynomial 28, [108, 59, 64, 102, 107, 3, 30], ⟨67, true, (96929/1000000)⟩⟩, ⟨.polynomial 29, [18, 108, 92], ⟨25, true, (323179/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (323179/1000000)⟩, ⟨67, true, (96929/1000000)⟩, ⟨279, true, (39617/250000)⟩, ⟨379, true, (123677/1000000)⟩, ⟨79, true, (121319/1000000)⟩, ⟨689, true, (152323/1000000)⟩, ⟨168, true, (161121/1000000)⟩, ⟨379, true, (107399/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (323179/1000000)⟩, ⟨67, true, (96929/1000000)⟩, ⟨279, true, (39617/250000)⟩, ⟨379, true, (123677/1000000)⟩, ⟨168, true, (161121/1000000)⟩, ⟨568, true, (180583/1000000)⟩, ⟨468, true, (156089/1000000)⟩, ⟨178, true, (11143/100000)⟩, ⟨247, true, (6131/40000)⟩, ⟨256, true, (62847/500000)⟩, ⟨478, true, (304/3125)⟩, ⟨16, true, (39953/250000)⟩, ⟨27, true, (137179/1000000)⟩, ⟨139, true, (64599/500000)⟩, ⟨357, true, (142061/1000000)⟩, ⟨138, true, (120503/500000)⟩, ⟨356, true, (5887/31250)⟩, ⟨346, true, (139263/1000000)⟩, ⟨358, true, (24751/200000)⟩, ⟨126, true, (2106/15625)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨378, false, (8850566673/25000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨45, false, (14948945267/25000000000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7155921283/20000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (40387133449/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (10051054733/25000000000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 6, 8, 9, 10, 12, 13, 14, 16, 19, 20, 22, 23, 24, 26, 27, 28, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 66, 67, 68, 69, 72, 75, 76, 77, 78, 79, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 102, 106, 107, 108, 109, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [42, 77, 14], ⟨37, false, (126791/200000)⟩⟩, ⟨.polynomial 31, [83, 12, 62], ⟨13, true, (86453/250000)⟩⟩, ⟨.polynomial 32, [84, 3, 62], ⟨37, true, (282929/1000000)⟩⟩, ⟨.polynomial 33, [80, 4, 52], ⟨56, true, (282929/1000000)⟩⟩, ⟨.polynomial 34, [77, 75, 21], ⟨234, true, (325263/1000000)⟩⟩, ⟨.polynomial 35, [78, 14, 21], ⟨235, true, (203539/500000)⟩⟩, ⟨.polynomial 36, [77, 72, 12], ⟨248, true, (342089/1000000)⟩⟩, ⟨.polynomial 37, [16, 73, 12], ⟨258, true, (399277/1000000)⟩⟩]
def state4 : List Endpoint := [⟨258, true, (399277/1000000)⟩, ⟨248, true, (342089/1000000)⟩, ⟨235, true, (203539/500000)⟩, ⟨234, true, (325263/1000000)⟩, ⟨56, true, (282929/1000000)⟩, ⟨37, true, (282929/1000000)⟩, ⟨13, true, (86453/250000)⟩, ⟨37, false, (126791/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [77, 10, 56], ⟨259, true, (86117/250000)⟩⟩, ⟨.polynomial 39, [28, 75, 13], ⟨128, true, (77781/200000)⟩⟩, ⟨.polynomial 40, [24, 13, 58], ⟨359, true, (179369/500000)⟩⟩, ⟨.polynomial 41, [65, 21, 18], ⟨148, true, (30171/100000)⟩⟩, ⟨.polynomial 42, [22, 65, 58], ⟨489, true, (3541/12500)⟩⟩, ⟨.polynomial 43, [11, 12], ⟨17, true, (131511/1000000)⟩⟩, ⟨.polynomial 44, [29, 38], ⟨137, true, (78801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,1, false⟩, [60, 84, 92, 27, 103, 46], ⟨127, false, (70369/125000)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (70369/125000)⟩, ⟨137, true, (78801/500000)⟩, ⟨17, true, (131511/1000000)⟩, ⟨489, true, (3541/12500)⟩, ⟨148, true, (30171/100000)⟩, ⟨359, true, (179369/500000)⟩, ⟨128, true, (77781/200000)⟩, ⟨259, true, (86117/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 85, 93, 28, 99, 10], ⟨357, true, (160761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 86, 94, 29, 93, 9], ⟨578, true, (58631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 84, 92, 105, 97, 90, 6], ⟨146, true, (346921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 35, 15, 101, 94, 32, 69], ⟨169, true, (20957/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 3, 97, 17, 95, 33, 70], ⟨179, true, (96873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [62, 82, 32, 103, 101, 86, 79], ⟨456, true, (150681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [63, 83, 33, 104, 98, 40, 73], ⟨568, true, (98541/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [62, 80, 100, 101, 109, 16, 15], ⟨278, true, (153759/500000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (153759/500000)⟩, ⟨568, true, (98541/500000)⟩, ⟨456, true, (150681/1000000)⟩, ⟨179, true, (96873/1000000)⟩, ⟨169, true, (20957/200000)⟩, ⟨146, true, (346921/1000000)⟩, ⟨578, true, (58631/500000)⟩, ⟨357, true, (160761/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 78, 10, 102, 111, 95, 43], ⟨267, true, (49089/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 79, 11, 103, 106, 88, 40], ⟨378, true, (26879/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 43, 97, 99, 26, 109, 106], ⟨56, true, (348109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 44, 98, 100, 96, 10, 84], ⟨567, true, (25683/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 89, 47, 101, 21, 91, 16], ⟨468, true, (15829/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 90, 48, 102, 5, 3, 36], ⟨678, true, (72071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 84, 98, 38, 21, 85, 80], ⟨579, true, (1871/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 2, 97, 102, 103, 21], ⟨126, true, (73991/500000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (73991/500000)⟩, ⟨579, true, (1871/15625)⟩, ⟨678, true, (72071/500000)⟩, ⟨468, true, (15829/100000)⟩, ⟨567, true, (25683/250000)⟩, ⟨56, true, (348109/1000000)⟩, ⟨378, true, (26879/200000)⟩, ⟨267, true, (49089/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 84, 100, 101, 27, 97, 96], ⟨347, true, (101909/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [64, 85, 101, 102, 104, 11, 14], ⟨467, true, (27729/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [64, 3, 36, 103, 27, 90, 21], ⟨478, true, (78391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 89, 20, 2, 24, 90, 85], ⟨579, true, (121363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 89, 39, 3, 34, 115, 111], ⟨17, true, (150413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 83, 90, 2, 18, 41, 17], ⟨167, true, (2953/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 45, 20, 90, 121, 36, 119], ⟨37, true, (174203/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 46, 21, 91, 55, 100, 98], ⟨367, true, (106641/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (106641/1000000)⟩, ⟨37, true, (174203/500000)⟩, ⟨167, true, (2953/20000)⟩, ⟨17, true, (150413/1000000)⟩, ⟨579, true, (121363/1000000)⟩, ⟨478, true, (78391/500000)⟩, ⟨467, true, (27729/200000)⟩, ⟨347, true, (101909/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (106641/1000000)⟩, ⟨37, true, (174203/500000)⟩, ⟨167, true, (2953/20000)⟩, ⟨17, true, (150413/1000000)⟩, ⟨579, true, (121363/1000000)⟩, ⟨478, true, (78391/500000)⟩, ⟨467, true, (27729/200000)⟩, ⟨126, true, (73991/500000)⟩, ⟨678, true, (72071/500000)⟩, ⟨468, true, (15829/100000)⟩, ⟨567, true, (25683/250000)⟩, ⟨56, true, (348109/1000000)⟩, ⟨267, true, (49089/500000)⟩, ⟨568, true, (98541/500000)⟩, ⟨179, true, (96873/1000000)⟩, ⟨578, true, (58631/500000)⟩, ⟨127, false, (70369/125000)⟩, ⟨235, true, (203539/500000)⟩, ⟨13, true, (86453/250000)⟩, ⟨25, true, (323179/1000000)⟩, ⟨379, true, (123677/1000000)⟩, ⟨168, true, (161121/1000000)⟩, ⟨178, true, (11143/100000)⟩, ⟨256, true, (62847/500000)⟩, ⟨139, true, (64599/500000)⟩, ⟨138, true, (120503/500000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7155921283/20000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (10051054733/25000000000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 17, 19, 22, 24, 34, 38, 40, 43, 44, 47, 49, 53, 55, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [26, 50, 4, 15, 19, 85, 84], ⟨27, true, (40747/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [27, 51, 5, 16, 64, 26, 25], ⟨137, true, (6897/31250)⟩⟩, ⟨.polynomial 45, [84, 46], ⟨58, true, (221707/500000)⟩⟩, ⟨.polynomial 46, [3, 13], ⟨35, true, (716223/1000000)⟩⟩, ⟨.polynomial 47, [3, 81, 74], ⟨25, true, (87247/250000)⟩⟩, ⟨.polynomial 48, [83, 8, 61], ⟨14, true, (336413/1000000)⟩⟩, ⟨.polynomial 49, [80, 18, 6], ⟨237, true, (297819/1000000)⟩⟩, ⟨.polynomial 50, [79, 74, 16], ⟨248, true, (34429/100000)⟩⟩]
def state9 : List Endpoint := [⟨248, true, (34429/100000)⟩, ⟨237, true, (297819/1000000)⟩, ⟨14, true, (336413/1000000)⟩, ⟨25, true, (87247/250000)⟩, ⟨35, true, (716223/1000000)⟩, ⟨58, true, (221707/500000)⟩, ⟨137, true, (6897/31250)⟩, ⟨27, true, (40747/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [31, 75, 21], ⟨258, true, (12993/31250)⟩⟩, ⟨.polynomial 52, [16, 76, 30], ⟨128, true, (402103/1000000)⟩⟩, ⟨.polynomial 53, [22, 77, 18], ⟨278, true, (8383/25000)⟩⟩, ⟨.polynomial 54, [67, 17, 13], ⟨146, true, (75859/200000)⟩⟩, ⟨.polynomial 55, [68, 17, 34], ⟨148, true, (90303/250000)⟩⟩, ⟨.polynomial 56, [18, 68, 63], ⟨489, true, (171391/500000)⟩⟩, ⟨.polynomial 57, [68, 24, 16], ⟨156, true, (171691/500000)⟩⟩, ⟨.polynomial 1, [102, 7, 100, 88, 49], ⟨24, true, (241731/1000000)⟩⟩]
def state10 : List Endpoint := [⟨24, true, (241731/1000000)⟩, ⟨156, true, (171691/500000)⟩, ⟨489, true, (171391/500000)⟩, ⟨148, true, (90303/250000)⟩, ⟨146, true, (75859/200000)⟩, ⟨278, true, (8383/25000)⟩, ⟨128, true, (402103/1000000)⟩, ⟨258, true, (12993/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [12, 80, 96, 82, 63], ⟨358, true, (25257/200000)⟩⟩, ⟨.polynomial 6, [13, 79, 98, 80, 62], ⟨356, true, (191553/1000000)⟩⟩, ⟨.polynomial 7, [36, 1, 98, 81, 64], ⟨138, true, (251527/1000000)⟩⟩, ⟨.polynomial 8, [15, 89, 96, 36, 68], ⟨357, true, (82003/500000)⟩⟩, ⟨.polynomial 9, [38, 72, 96, 83, 50], ⟨15, true, (149361/1000000)⟩⟩, ⟨.polynomial 9, [39, 73, 97, 84, 63], ⟨139, true, (138727/1000000)⟩⟩, ⟨.polynomial 58, [85, 78, 20, 82, 55], ⟨157, true, (24877/250000)⟩⟩, ⟨.polynomial 59, [96, 104, 11, 111, 95, 41, 70], ⟨126, true, (150789/1000000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (150789/1000000)⟩, ⟨157, true, (24877/250000)⟩, ⟨139, true, (138727/1000000)⟩, ⟨15, true, (149361/1000000)⟩, ⟨357, true, (82003/500000)⟩, ⟨138, true, (251527/1000000)⟩, ⟨356, true, (191553/1000000)⟩, ⟨358, true, (25257/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [42, 96, 86, 8, 105, 97, 64], ⟨16, true, (85233/500000)⟩⟩, ⟨.polynomial 60, [75, 96, 76, 95, 39, 16, 60], ⟨178, true, (30073/250000)⟩⟩, ⟨.polynomial 16, [92, 112, 105, 100, 22, 98, 73], ⟨256, true, (5129/40000)⟩⟩, ⟨.polynomial 17, [110, 97, 93, 26, 106, 20, 73], ⟨247, true, (163207/1000000)⟩⟩, ⟨.polynomial 20, [100, 9, 95, 93, 20, 90, 67], ⟨468, true, (166901/1000000)⟩⟩, ⟨.polynomial 61, [102, 90, 16, 103, 21, 91, 63], ⟨346, true, (73619/500000)⟩⟩, ⟨.polynomial 62, [100, 17, 19, 90, 21, 86, 68], ⟨578, true, (131981/1000000)⟩⟩, ⟨.polynomial 23, [14, 6, 28, 93, 111, 16, 77], ⟨168, true, (45617/250000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (45617/250000)⟩, ⟨578, true, (131981/1000000)⟩, ⟨346, true, (73619/500000)⟩, ⟨468, true, (166901/1000000)⟩, ⟨247, true, (163207/1000000)⟩, ⟨256, true, (5129/40000)⟩, ⟨178, true, (30073/250000)⟩, ⟨16, true, (85233/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [28, 46, 11, 52, 50, 36, 63], ⟨79, true, (149391/1000000)⟩⟩, ⟨.polynomial 26, [29, 83, 16, 0, 113, 37, 74], ⟨379, true, (34973/250000)⟩⟩, ⟨.polynomial 27, [107, 84, 24, 89, 26, 48, 63], ⟨279, true, (44527/250000)⟩⟩, ⟨.polynomial 31, [116, 10, 97], ⟨13, true, (178233/500000)⟩⟩, ⟨.polynomial 34, [110, 108, 6], ⟨234, true, (166619/500000)⟩⟩, ⟨.polynomial 35, [111, 10, 19], ⟨235, true, (206389/500000)⟩⟩, ⟨.polynomial 36, [110, 105, 9], ⟨248, true, (352901/1000000)⟩⟩, ⟨.polynomial 38, [109, 4, 43], ⟨259, true, (392471/1000000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (392471/1000000)⟩, ⟨248, true, (352901/1000000)⟩, ⟨235, true, (206389/500000)⟩, ⟨234, true, (166619/500000)⟩, ⟨13, true, (178233/500000)⟩, ⟨279, true, (44527/250000)⟩, ⟨379, true, (34973/250000)⟩, ⟨79, true, (149391/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨259, true, (392471/1000000)⟩, ⟨248, true, (352901/1000000)⟩, ⟨235, true, (206389/500000)⟩, ⟨234, true, (166619/500000)⟩, ⟨13, true, (178233/500000)⟩, ⟨279, true, (44527/250000)⟩, ⟨379, true, (34973/250000)⟩, ⟨168, true, (45617/250000)⟩, ⟨578, true, (131981/1000000)⟩, ⟨346, true, (73619/500000)⟩, ⟨247, true, (163207/1000000)⟩, ⟨256, true, (5129/40000)⟩, ⟨178, true, (30073/250000)⟩, ⟨16, true, (85233/500000)⟩, ⟨126, true, (150789/1000000)⟩, ⟨157, true, (24877/250000)⟩, ⟨139, true, (138727/1000000)⟩, ⟨357, true, (82003/500000)⟩, ⟨138, true, (251527/1000000)⟩, ⟨356, true, (191553/1000000)⟩, ⟨358, true, (25257/200000)⟩, ⟨489, true, (171391/500000)⟩, ⟨278, true, (8383/25000)⟩, ⟨14, true, (336413/1000000)⟩, ⟨25, true, (87247/250000)⟩, ⟨35, true, (716223/1000000)⟩, ⟨58, true, (221707/500000)⟩, ⟨137, true, (6897/31250)⟩, ⟨27, true, (40747/250000)⟩, ⟨37, true, (174203/500000)⟩, ⟨17, true, (150413/1000000)⟩, ⟨579, true, (121363/1000000)⟩, ⟨478, true, (78391/500000)⟩, ⟨56, true, (348109/1000000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7155921283/20000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 29, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 51, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [14, 74, 7], ⟨128, true, (426257/1000000)⟩⟩, ⟨.polynomial 40, [18, 7, 32], ⟨359, true, (425261/1000000)⟩⟩, ⟨.polynomial 41, [65, 34, 14], ⟨148, true, (185037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 80, 87, 31, 28, 5], ⟨357, true, (82419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 78, 86, 95, 27, 84, 1], ⟨146, true, (197567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 24, 38, 93, 88, 21, 65], ⟨169, true, (111317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 2, 90, 35, 89, 22, 66], ⟨179, true, (97893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [61, 76, 20, 95, 93, 80, 74], ⟨456, true, (150719/1000000)⟩⟩]
def state14 : List Endpoint := [⟨456, true, (150719/1000000)⟩, ⟨179, true, (97893/1000000)⟩, ⟨169, true, (111317/1000000)⟩, ⟨146, true, (197567/500000)⟩, ⟨357, true, (82419/500000)⟩, ⟨148, true, (185037/500000)⟩, ⟨359, true, (425261/1000000)⟩, ⟨128, true, (426257/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 77, 21, 96, 34, 28, 69], ⟨568, true, (204529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 72, 39, 94, 100, 88, 23], ⟨267, true, (50081/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [62, 73, 40, 95, 97, 81, 28], ⟨378, true, (135699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 20, 90, 92, 35, 36, 97], ⟨56, true, (178857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 21, 91, 93, 89, 8, 78], ⟨567, true, (51659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [61, 82, 27, 94, 14, 84, 10], ⟨468, true, (84791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 83, 28, 95, 36, 3, 26], ⟨678, true, (154521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 78, 91, 25, 15, 79, 75], ⟨579, true, (2497/20000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (2497/20000)⟩, ⟨678, true, (154521/1000000)⟩, ⟨468, true, (84791/500000)⟩, ⟨567, true, (51659/500000)⟩, ⟨56, true, (178857/500000)⟩, ⟨378, true, (135699/1000000)⟩, ⟨267, true, (50081/500000)⟩, ⟨568, true, (204529/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [62, 2, 90, 95, 96, 15], ⟨126, true, (19197/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 32, 93, 94, 20, 90, 89], ⟨347, true, (41269/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [63, 33, 94, 95, 97, 10, 13], ⟨467, true, (72081/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [63, 3, 24, 96, 20, 84, 40], ⟨478, true, (167727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 83, 47, 2, 18, 84, 80], ⟨579, true, (128463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 83, 27, 3, 25, 44, 104], ⟨17, true, (20659/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 81, 84, 2, 17, 29, 16], ⟨167, true, (20287/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 35, 31, 38, 48, 27, 110], ⟨37, true, (44953/125000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (44953/125000)⟩, ⟨167, true, (20287/125000)⟩, ⟨17, true, (20659/125000)⟩, ⟨579, true, (128463/1000000)⟩, ⟨478, true, (167727/1000000)⟩, ⟨467, true, (72081/500000)⟩, ⟨347, true, (41269/200000)⟩, ⟨126, true, (19197/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨37, true, (44953/125000)⟩, ⟨167, true, (20287/125000)⟩, ⟨17, true, (20659/125000)⟩, ⟨579, true, (128463/1000000)⟩, ⟨478, true, (167727/1000000)⟩, ⟨467, true, (72081/500000)⟩, ⟨126, true, (19197/125000)⟩, ⟨678, true, (154521/1000000)⟩, ⟨468, true, (84791/500000)⟩, ⟨567, true, (51659/500000)⟩, ⟨56, true, (178857/500000)⟩, ⟨267, true, (50081/500000)⟩, ⟨568, true, (204529/1000000)⟩, ⟨179, true, (97893/1000000)⟩, ⟨235, true, (206389/500000)⟩, ⟨13, true, (178233/500000)⟩, ⟨379, true, (34973/250000)⟩, ⟨168, true, (45617/250000)⟩, ⟨578, true, (131981/1000000)⟩, ⟨256, true, (5129/40000)⟩, ⟨178, true, (30073/250000)⟩, ⟨157, true, (24877/250000)⟩, ⟨139, true, (138727/1000000)⟩, ⟨138, true, (251527/1000000)⟩, ⟨356, true, (191553/1000000)⟩, ⟨25, true, (87247/250000)⟩, ⟨35, true, (716223/1000000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 17, 26, 28, 30, 31, 32, 35, 36, 39, 40, 42, 43, 48, 49, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [29, 20, 18, 21, 24, 61, 60], ⟨367, true, (21643/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [29, 53, 4, 19, 26, 83, 82], ⟨27, true, (21079/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [30, 54, 5, 20, 64, 25, 24], ⟨137, true, (115143/500000)⟩⟩, ⟨.polynomial 45, [29, 49], ⟨58, true, (114403/250000)⟩⟩, ⟨.polynomial 46, [3, 13], ⟨35, true, (718383/1000000)⟩⟩, ⟨.polynomial 47, [3, 81, 74], ⟨25, true, (44329/125000)⟩⟩, ⟨.polynomial 48, [83, 8, 61], ⟨14, true, (43909/125000)⟩⟩, ⟨.polynomial 50, [78, 73, 15], ⟨248, true, (177791/500000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (177791/500000)⟩, ⟨14, true, (43909/125000)⟩, ⟨25, true, (44329/125000)⟩, ⟨35, true, (718383/1000000)⟩, ⟨58, true, (114403/250000)⟩, ⟨137, true, (115143/500000)⟩, ⟨27, true, (21079/125000)⟩, ⟨367, true, (21643/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [27, 74, 20], ⟨258, true, (212877/500000)⟩⟩, ⟨.polynomial 52, [15, 75, 26], ⟨128, true, (107261/250000)⟩⟩, ⟨.polynomial 53, [21, 76, 17], ⟨278, true, (347683/1000000)⟩⟩, ⟨.polynomial 54, [66, 16, 12], ⟨146, true, (199729/500000)⟩⟩, ⟨.polynomial 55, [67, 16, 32], ⟨148, true, (381019/1000000)⟩⟩, ⟨.polynomial 56, [17, 67, 65], ⟨489, true, (353727/1000000)⟩⟩, ⟨.polynomial 57, [35, 23, 15], ⟨156, true, (182561/500000)⟩⟩, ⟨.polynomial 1, [99, 7, 97, 87, 51], ⟨24, true, (48601/200000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (48601/200000)⟩, ⟨156, true, (182561/500000)⟩, ⟨489, true, (353727/1000000)⟩, ⟨148, true, (381019/1000000)⟩, ⟨146, true, (199729/500000)⟩, ⟨278, true, (347683/1000000)⟩, ⟨128, true, (107261/250000)⟩, ⟨258, true, (212877/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 3, [11, 79, 95, 81, 65], ⟨358, true, (126531/1000000)⟩⟩, ⟨.polynomial 6, [12, 78, 97, 79, 64], ⟨356, true, (191861/1000000)⟩⟩, ⟨.polynomial 7, [33, 1, 97, 80, 66], ⟨138, true, (31647/125000)⟩⟩, ⟨.polynomial 8, [14, 88, 95, 33, 70], ⟨357, true, (165153/1000000)⟩⟩, ⟨.polynomial 9, [35, 73, 95, 82, 52], ⟨15, true, (150997/1000000)⟩⟩, ⟨.polynomial 9, [36, 74, 96, 83, 65], ⟨139, true, (70123/500000)⟩⟩, ⟨.polynomial 63, [12, 35, 89, 42, 49], ⟨189, true, (94479/1000000)⟩⟩, ⟨.polynomial 58, [85, 78, 20, 82, 58], ⟨157, true, (100923/1000000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (100923/1000000)⟩, ⟨189, true, (94479/1000000)⟩, ⟨139, true, (70123/500000)⟩, ⟨15, true, (150997/1000000)⟩, ⟨357, true, (165153/1000000)⟩, ⟨138, true, (31647/125000)⟩, ⟨356, true, (191861/1000000)⟩, ⟨358, true, (126531/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [96, 104, 12, 109, 95, 39, 73], ⟨126, true, (77149/500000)⟩⟩, ⟨.polynomial 13, [40, 96, 86, 9, 105, 97, 67], ⟨16, true, (8609/50000)⟩⟩, ⟨.polynomial 60, [78, 96, 3, 95, 39, 17, 63], ⟨178, true, (122357/1000000)⟩⟩, ⟨.polynomial 16, [92, 110, 105, 100, 22, 98, 76], ⟨256, true, (128471/1000000)⟩⟩, ⟨.polynomial 61, [100, 88, 15, 101, 20, 89, 64], ⟨346, true, (37687/250000)⟩⟩, ⟨.polynomial 62, [98, 16, 18, 88, 20, 84, 69], ⟨578, true, (17121/125000)⟩⟩, ⟨.polynomial 23, [13, 4, 26, 91, 109, 15, 78], ⟨168, true, (38253/200000)⟩⟩, ⟨.polynomial 25, [26, 44, 10, 47, 46, 34, 64], ⟨79, true, (78963/500000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (78963/500000)⟩, ⟨168, true, (38253/200000)⟩, ⟨578, true, (17121/125000)⟩, ⟨346, true, (37687/250000)⟩, ⟨256, true, (128471/1000000)⟩, ⟨178, true, (122357/1000000)⟩, ⟨16, true, (8609/50000)⟩, ⟨126, true, (77149/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [27, 84, 15, 0, 111, 35, 75], ⟨379, true, (71879/500000)⟩⟩, ⟨.polynomial 27, [105, 85, 23, 87, 25, 46, 64], ⟨279, true, (22961/125000)⟩⟩, ⟨.polynomial 31, [114, 8, 95], ⟨13, true, (17909/50000)⟩⟩, ⟨.polynomial 34, [108, 106, 6], ⟨234, true, (84187/250000)⟩⟩, ⟨.polynomial 35, [109, 8, 18], ⟨235, true, (103333/250000)⟩⟩, ⟨.polynomial 39, [12, 103, 6], ⟨128, true, (438563/1000000)⟩⟩, ⟨.polynomial 40, [18, 5, 41], ⟨359, true, (218687/500000)⟩⟩, ⟨.polynomial 41, [94, 43, 12], ⟨148, true, (95771/250000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (95771/250000)⟩, ⟨359, true, (218687/500000)⟩, ⟨128, true, (438563/1000000)⟩, ⟨235, true, (103333/250000)⟩, ⟨234, true, (84187/250000)⟩, ⟨13, true, (17909/50000)⟩, ⟨279, true, (22961/125000)⟩, ⟨379, true, (71879/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨148, true, (95771/250000)⟩, ⟨359, true, (218687/500000)⟩, ⟨128, true, (438563/1000000)⟩, ⟨235, true, (103333/250000)⟩, ⟨234, true, (84187/250000)⟩, ⟨13, true, (17909/50000)⟩, ⟨279, true, (22961/125000)⟩, ⟨379, true, (71879/500000)⟩, ⟨168, true, (38253/200000)⟩, ⟨578, true, (17121/125000)⟩, ⟨346, true, (37687/250000)⟩, ⟨256, true, (128471/1000000)⟩, ⟨178, true, (122357/1000000)⟩, ⟨16, true, (8609/50000)⟩, ⟨126, true, (77149/500000)⟩, ⟨157, true, (100923/1000000)⟩, ⟨139, true, (70123/500000)⟩, ⟨138, true, (31647/125000)⟩, ⟨356, true, (191861/1000000)⟩, ⟨358, true, (126531/1000000)⟩, ⟨489, true, (353727/1000000)⟩, ⟨278, true, (347683/1000000)⟩, ⟨248, true, (177791/500000)⟩, ⟨14, true, (43909/125000)⟩, ⟨25, true, (44329/125000)⟩, ⟨35, true, (718383/1000000)⟩, ⟨58, true, (114403/250000)⟩, ⟨137, true, (115143/500000)⟩, ⟨27, true, (21079/125000)⟩, ⟨37, true, (44953/125000)⟩, ⟨17, true, (20659/125000)⟩, ⟨579, true, (128463/1000000)⟩, ⟨56, true, (178857/500000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 26, 29, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [15, 9, 12], ⟨158, true, (45031/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 76, 83, 29, 26, 4], ⟨357, true, (82617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 74, 82, 91, 25, 80, 2], ⟨146, true, (101671/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 21, 35, 89, 84, 19, 62], ⟨169, true, (112447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 2, 86, 33, 85, 20, 63], ⟨179, true, (12257/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [58, 72, 18, 91, 31, 24, 4], ⟨568, true, (5177/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [57, 67, 36, 89, 95, 83, 20], ⟨267, true, (100597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [58, 68, 37, 90, 92, 76, 24], ⟨378, true, (135903/1000000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (135903/1000000)⟩, ⟨267, true, (100597/1000000)⟩, ⟨568, true, (5177/25000)⟩, ⟨179, true, (12257/125000)⟩, ⟨169, true, (112447/1000000)⟩, ⟨146, true, (101671/250000)⟩, ⟨357, true, (82617/500000)⟩, ⟨158, true, (45031/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 18, 85, 87, 32, 33, 92], ⟨56, true, (179859/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 19, 86, 88, 84, 7, 73], ⟨567, true, (827/8000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [57, 77, 24, 89, 32, 79, 10], ⟨468, true, (8591/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 78, 25, 90, 32, 3, 23], ⟨678, true, (157697/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [57, 1, 84, 89, 90, 14], ⟨126, true, (155419/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 28, 87, 88, 17, 84, 83], ⟨347, true, (207131/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [57, 45, 20, 89, 36, 77, 34], ⟨478, true, (2669/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 76, 42, 1, 16, 77, 74], ⟨579, true, (32439/250000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (32439/250000)⟩, ⟨478, true, (2669/15625)⟩, ⟨347, true, (207131/1000000)⟩, ⟨126, true, (155419/1000000)⟩, ⟨678, true, (157697/1000000)⟩, ⟨468, true, (8591/50000)⟩, ⟨567, true, (827/8000)⟩, ⟨56, true, (179859/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 76, 23, 2, 21, 39, 97], ⟨17, true, (169267/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [53, 75, 77, 2, 14, 25, 13], ⟨167, true, (20753/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 30, 27, 33, 43, 23, 103], ⟨37, true, (361919/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [54, 31, 28, 34, 37, 86, 85], ⟨367, true, (4341/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [54, 78, 4, 29, 44, 108, 107], ⟨27, true, (84897/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 79, 5, 30, 89, 38, 37], ⟨137, true, (115919/500000)⟩⟩, ⟨.polynomial 45, [47, 74], ⟨58, true, (28687/62500)⟩⟩, ⟨.polynomial 46, [3, 13], ⟨35, true, (23/32)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (23/32)⟩, ⟨58, true, (28687/62500)⟩, ⟨137, true, (115919/500000)⟩, ⟨27, true, (84897/500000)⟩, ⟨367, true, (4341/40000)⟩, ⟨37, true, (361919/1000000)⟩, ⟨167, true, (20753/125000)⟩, ⟨17, true, (169267/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨35, true, (23/32)⟩, ⟨58, true, (28687/62500)⟩, ⟨137, true, (115919/500000)⟩, ⟨27, true, (84897/500000)⟩, ⟨37, true, (361919/1000000)⟩, ⟨167, true, (20753/125000)⟩, ⟨17, true, (169267/1000000)⟩, ⟨579, true, (32439/250000)⟩, ⟨478, true, (2669/15625)⟩, ⟨126, true, (155419/1000000)⟩, ⟨678, true, (157697/1000000)⟩, ⟨468, true, (8591/50000)⟩, ⟨567, true, (827/8000)⟩, ⟨56, true, (179859/500000)⟩, ⟨267, true, (100597/1000000)⟩, ⟨568, true, (5177/25000)⟩, ⟨179, true, (12257/125000)⟩, ⟨235, true, (103333/250000)⟩, ⟨13, true, (17909/50000)⟩, ⟨379, true, (71879/500000)⟩, ⟨168, true, (38253/200000)⟩, ⟨256, true, (128471/1000000)⟩, ⟨178, true, (122357/1000000)⟩, ⟨157, true, (100923/1000000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 27, 29, 31, 32, 35, 36, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 47, [3, 73, 66], ⟨25, true, (177897/500000)⟩⟩, ⟨.polynomial 48, [75, 7, 53], ⟨14, true, (355267/1000000)⟩⟩, ⟨.polynomial 50, [70, 65, 13], ⟨248, true, (17891/50000)⟩⟩, ⟨.polynomial 51, [24, 66, 18], ⟨258, true, (428551/1000000)⟩⟩, ⟨.polynomial 52, [13, 67, 24], ⟨128, true, (109921/250000)⟩⟩, ⟨.polynomial 53, [19, 68, 15], ⟨278, true, (175647/500000)⟩⟩, ⟨.polynomial 55, [58, 14, 28], ⟨148, true, (386173/1000000)⟩⟩, ⟨.polynomial 56, [15, 58, 56], ⟨489, true, (22301/62500)⟩⟩]
def state25 : List Endpoint := [⟨489, true, (22301/62500)⟩, ⟨148, true, (386173/1000000)⟩, ⟨278, true, (175647/500000)⟩, ⟨128, true, (109921/250000)⟩, ⟨258, true, (428551/1000000)⟩, ⟨248, true, (17891/50000)⟩, ⟨14, true, (355267/1000000)⟩, ⟨25, true, (177897/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [31, 20, 13], ⟨156, true, (185161/500000)⟩⟩, ⟨.polynomial 1, [90, 6, 88, 78, 42], ⟨24, true, (243257/1000000)⟩⟩, ⟨.polynomial 2, [79, 73, 78, 5, 46], ⟨126, true, (155587/1000000)⟩⟩, ⟨.polynomial 3, [11, 71, 87, 73, 57], ⟨358, true, (126573/1000000)⟩⟩, ⟨.polynomial 6, [12, 70, 89, 71, 56], ⟨356, true, (95957/500000)⟩⟩, ⟨.polynomial 7, [31, 1, 89, 72, 58], ⟨138, true, (253443/1000000)⟩⟩, ⟨.polynomial 8, [14, 80, 87, 31, 62], ⟨357, true, (20661/125000)⟩⟩, ⟨.polynomial 9, [33, 65, 87, 74, 44], ⟨15, true, (7563/50000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (7563/50000)⟩, ⟨357, true, (20661/125000)⟩, ⟨138, true, (253443/1000000)⟩, ⟨356, true, (95957/500000)⟩, ⟨358, true, (126573/1000000)⟩, ⟨126, true, (155587/1000000)⟩, ⟨24, true, (243257/1000000)⟩, ⟨156, true, (185161/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 9, [34, 66, 88, 75, 57], ⟨139, true, (14049/100000)⟩⟩, ⟨.polynomial 63, [12, 33, 81, 39, 41], ⟨189, true, (48399/500000)⟩⟩, ⟨.polynomial 58, [77, 70, 20, 74, 50], ⟨157, true, (3161/31250)⟩⟩, ⟨.polynomial 13, [37, 87, 77, 9, 96, 88, 58], ⟨16, true, (86231/500000)⟩⟩, ⟨.polynomial 60, [69, 87, 2, 86, 36, 16, 54], ⟨178, true, (123107/1000000)⟩⟩, ⟨.polynomial 16, [83, 101, 96, 91, 21, 89, 67], ⟨256, true, (2008/15625)⟩⟩, ⟨.polynomial 61, [91, 79, 15, 92, 19, 80, 55], ⟨346, true, (75791/500000)⟩⟩, ⟨.polynomial 62, [89, 16, 17, 79, 19, 75, 60], ⟨578, true, (27669/200000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (27669/200000)⟩, ⟨346, true, (75791/500000)⟩, ⟨256, true, (2008/15625)⟩, ⟨178, true, (123107/1000000)⟩, ⟨16, true, (86231/500000)⟩, ⟨157, true, (3161/31250)⟩, ⟨189, true, (48399/500000)⟩, ⟨139, true, (14049/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [12, 4, 25, 82, 100, 15, 69], ⟨168, true, (48283/250000)⟩⟩, ⟨.polynomial 25, [25, 41, 9, 44, 43, 32, 55], ⟨79, true, (39901/250000)⟩⟩, ⟨.polynomial 26, [26, 75, 14, 0, 102, 33, 66], ⟨379, true, (72239/500000)⟩⟩, ⟨.polynomial 27, [96, 76, 22, 78, 24, 43, 55], ⟨279, true, (2898/15625)⟩⟩, ⟨.polynomial 31, [105, 8, 86], ⟨13, true, (179231/500000)⟩⟩, ⟨.polynomial 34, [99, 97, 6], ⟨234, true, (168791/500000)⟩⟩, ⟨.polynomial 35, [100, 8, 17], ⟨235, true, (206713/500000)⟩⟩, ⟨.polynomial 39, [20, 94, 6], ⟨128, true, (441719/1000000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (441719/1000000)⟩, ⟨235, true, (206713/500000)⟩, ⟨234, true, (168791/500000)⟩, ⟨13, true, (179231/500000)⟩, ⟨279, true, (2898/15625)⟩, ⟨379, true, (72239/500000)⟩, ⟨79, true, (39901/250000)⟩, ⟨168, true, (48283/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [17, 5, 39], ⟨359, true, (219761/500000)⟩⟩, ⟨.polynomial 41, [85, 41, 12], ⟨148, true, (386923/1000000)⟩⟩, ⟨.polynomial 64, [15, 10, 13], ⟨158, true, (90651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 101, 108, 38, 35, 4], ⟨357, true, (82651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 99, 107, 116, 34, 105, 2], ⟨146, true, (409857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 24, 50, 114, 109, 20, 87], ⟨169, true, (112657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 2, 111, 42, 110, 21, 88], ⟨179, true, (49041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [83, 97, 19, 116, 40, 27, 4], ⟨568, true, (207643/1000000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (207643/1000000)⟩, ⟨179, true, (49041/500000)⟩, ⟨169, true, (112657/1000000)⟩, ⟨146, true, (409857/1000000)⟩, ⟨357, true, (82651/500000)⟩, ⟨158, true, (90651/250000)⟩, ⟨148, true, (386923/1000000)⟩, ⟨359, true, (219761/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨568, true, (207643/1000000)⟩, ⟨179, true, (49041/500000)⟩, ⟨169, true, (112657/1000000)⟩, ⟨146, true, (409857/1000000)⟩, ⟨357, true, (82651/500000)⟩, ⟨148, true, (386923/1000000)⟩, ⟨359, true, (219761/500000)⟩, ⟨128, true, (441719/1000000)⟩, ⟨235, true, (206713/500000)⟩, ⟨234, true, (168791/500000)⟩, ⟨13, true, (179231/500000)⟩, ⟨279, true, (2898/15625)⟩, ⟨379, true, (72239/500000)⟩, ⟨168, true, (48283/250000)⟩, ⟨578, true, (27669/200000)⟩, ⟨346, true, (75791/500000)⟩, ⟨256, true, (2008/15625)⟩, ⟨178, true, (123107/1000000)⟩, ⟨157, true, (3161/31250)⟩, ⟨139, true, (14049/100000)⟩, ⟨138, true, (253443/1000000)⟩, ⟨356, true, (95957/500000)⟩, ⟨126, true, (155587/1000000)⟩, ⟨489, true, (22301/62500)⟩, ⟨278, true, (175647/500000)⟩, ⟨248, true, (17891/50000)⟩, ⟨14, true, (355267/1000000)⟩, ⟨25, true, (177897/500000)⟩, ⟨35, true, (23/32)⟩, ⟨137, true, (115919/500000)⟩, ⟨17, true, (169267/1000000)⟩, ⟨579, true, (32439/250000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 26, 27, 29, 32, 34, 37, 38, 39, 40, 42, 46, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 60, 30, 82, 88, 76, 22], ⟨267, true, (25189/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [51, 61, 31, 83, 85, 69, 21], ⟨378, true, (2124/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 17, 78, 80, 29, 30, 85], ⟨56, true, (18007/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 18, 79, 81, 77, 7, 66], ⟨567, true, (12923/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 70, 26, 82, 29, 72, 9], ⟨468, true, (86343/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [51, 71, 27, 83, 29, 3, 22], ⟨678, true, (158711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [50, 1, 77, 82, 83, 13], ⟨126, true, (155891/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 25, 80, 81, 16, 77, 76], ⟨347, true, (207293/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (207293/1000000)⟩, ⟨126, true, (155891/1000000)⟩, ⟨678, true, (158711/1000000)⟩, ⟨468, true, (86343/500000)⟩, ⟨567, true, (12923/125000)⟩, ⟨56, true, (18007/50000)⟩, ⟨378, true, (2124/15625)⟩, ⟨267, true, (25189/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [50, 39, 19, 82, 33, 70, 31], ⟨478, true, (172047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 69, 38, 1, 15, 70, 67], ⟨579, true, (25997/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 69, 22, 2, 20, 36, 90], ⟨17, true, (170241/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [46, 68, 70, 2, 14, 24, 13], ⟨167, true, (166897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 29, 26, 30, 40, 22, 96], ⟨37, true, (36259/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 30, 27, 31, 34, 79, 78], ⟨367, true, (27157/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [47, 71, 4, 28, 41, 101, 100], ⟨27, true, (170023/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 72, 5, 29, 82, 35, 34], ⟨137, true, (58023/250000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (58023/250000)⟩, ⟨27, true, (170023/1000000)⟩, ⟨367, true, (27157/250000)⟩, ⟨37, true, (36259/100000)⟩, ⟨167, true, (166897/1000000)⟩, ⟨17, true, (170241/1000000)⟩, ⟨579, true, (25997/200000)⟩, ⟨478, true, (172047/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [44, 67], ⟨58, true, (459227/1000000)⟩⟩, ⟨.polynomial 46, [3, 13], ⟨35, true, (359431/500000)⟩⟩, ⟨.polynomial 47, [3, 99, 92], ⟨25, true, (356023/1000000)⟩⟩, ⟨.polynomial 48, [101, 8, 79], ⟨14, true, (356241/1000000)⟩⟩, ⟨.polynomial 65, [98, 13, 86], ⟨123, true, (341891/1000000)⟩⟩, ⟨.polynomial 50, [97, 92, 16], ⟨248, true, (179343/500000)⟩⟩, ⟨.polynomial 51, [38, 93, 22], ⟨258, true, (85831/200000)⟩⟩, ⟨.polynomial 52, [16, 94, 36], ⟨128, true, (442023/1000000)⟩⟩]
def state32 : List Endpoint := [⟨128, true, (442023/1000000)⟩, ⟨258, true, (85831/200000)⟩, ⟨248, true, (179343/500000)⟩, ⟨123, true, (341891/1000000)⟩, ⟨14, true, (356241/1000000)⟩, ⟨25, true, (356023/1000000)⟩, ⟨35, true, (359431/500000)⟩, ⟨58, true, (459227/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨128, true, (442023/1000000)⟩, ⟨258, true, (85831/200000)⟩, ⟨248, true, (179343/500000)⟩, ⟨123, true, (341891/1000000)⟩, ⟨14, true, (356241/1000000)⟩, ⟨25, true, (356023/1000000)⟩, ⟨35, true, (359431/500000)⟩, ⟨58, true, (459227/1000000)⟩, ⟨137, true, (58023/250000)⟩, ⟨37, true, (36259/100000)⟩, ⟨167, true, (166897/1000000)⟩, ⟨17, true, (170241/1000000)⟩, ⟨579, true, (25997/200000)⟩, ⟨478, true, (172047/1000000)⟩, ⟨678, true, (158711/1000000)⟩, ⟨567, true, (12923/125000)⟩, ⟨56, true, (18007/50000)⟩, ⟨267, true, (25189/250000)⟩, ⟨179, true, (49041/500000)⟩, ⟨235, true, (206713/500000)⟩, ⟨13, true, (179231/500000)⟩, ⟨379, true, (72239/500000)⟩, ⟨178, true, (123107/1000000)⟩, ⟨157, true, (3161/31250)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 20, 21, 23, 25, 32, 34, 36, 41, 42, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [17, 63, 14], ⟨278, true, (352467/1000000)⟩⟩, ⟨.polynomial 55, [53, 14, 23], ⟨148, true, (194077/500000)⟩⟩, ⟨.polynomial 56, [15, 53, 51], ⟨489, true, (358047/1000000)⟩⟩, ⟨.polynomial 57, [26, 18, 13], ⟨156, true, (371433/1000000)⟩⟩, ⟨.polynomial 1, [85, 6, 83, 73, 37], ⟨24, true, (48671/200000)⟩⟩, ⟨.polynomial 2, [74, 68, 73, 5, 41], ⟨126, true, (155937/1000000)⟩⟩, ⟨.polynomial 3, [12, 66, 82, 68, 52], ⟨358, true, (63293/500000)⟩⟩, ⟨.polynomial 6, [13, 65, 84, 66, 51], ⟨356, true, (191929/1000000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (191929/1000000)⟩, ⟨358, true, (63293/500000)⟩, ⟨126, true, (155937/1000000)⟩, ⟨24, true, (48671/200000)⟩, ⟨156, true, (371433/1000000)⟩, ⟨489, true, (358047/1000000)⟩, ⟨148, true, (194077/500000)⟩, ⟨278, true, (352467/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 7, [28, 1, 84, 67, 53], ⟨138, true, (25349/100000)⟩⟩, ⟨.polynomial 8, [15, 75, 82, 28, 57], ⟨357, true, (82659/500000)⟩⟩, ⟨.polynomial 9, [30, 60, 82, 69, 39], ⟨15, true, (151303/1000000)⟩⟩, ⟨.polynomial 9, [31, 61, 83, 70, 52], ⟨139, true, (140531/1000000)⟩⟩, ⟨.polynomial 63, [12, 30, 76, 34, 36], ⟨189, true, (1947/20000)⟩⟩, ⟨.polynomial 58, [72, 65, 21, 69, 45], ⟨157, true, (101189/1000000)⟩⟩, ⟨.polynomial 13, [34, 82, 72, 9, 91, 83, 53], ⟨16, true, (172517/1000000)⟩⟩, ⟨.polynomial 60, [64, 82, 2, 81, 33, 16, 49], ⟨178, true, (123271/1000000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (123271/1000000)⟩, ⟨16, true, (172517/1000000)⟩, ⟨157, true, (101189/1000000)⟩, ⟨189, true, (1947/20000)⟩, ⟨139, true, (140531/1000000)⟩, ⟨15, true, (151303/1000000)⟩, ⟨357, true, (82659/500000)⟩, ⟨138, true, (25349/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [78, 96, 91, 86, 22, 84, 62], ⟨256, true, (5141/40000)⟩⟩, ⟨.polynomial 66, [22, 25, 83, 37, 90, 20, 47], ⟨27, true, (85017/500000)⟩⟩, ⟨.polynomial 61, [87, 75, 16, 88, 20, 76, 51], ⟨346, true, (151903/1000000)⟩⟩, ⟨.polynomial 62, [85, 17, 18, 75, 20, 71, 56], ⟨578, true, (138793/1000000)⟩⟩, ⟨.polynomial 23, [13, 5, 27, 78, 96, 16, 65], ⟨168, true, (48381/250000)⟩⟩, ⟨.polynomial 25, [27, 39, 10, 42, 41, 33, 51], ⟨79, true, (159907/1000000)⟩⟩, ⟨.polynomial 26, [28, 71, 15, 0, 98, 34, 62], ⟨379, true, (36153/250000)⟩⟩, ⟨.polynomial 27, [92, 72, 23, 74, 25, 41, 51], ⟨279, true, (185911/1000000)⟩⟩]
def state35 : List Endpoint := [⟨279, true, (185911/1000000)⟩, ⟨379, true, (36153/250000)⟩, ⟨79, true, (159907/1000000)⟩, ⟨168, true, (48381/250000)⟩, ⟨578, true, (138793/1000000)⟩, ⟨346, true, (151903/1000000)⟩, ⟨27, true, (85017/500000)⟩, ⟨256, true, (5141/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 29, [6, 97, 90], ⟨25, true, (178017/500000)⟩⟩, ⟨.polynomial 31, [102, 10, 83], ⟨13, true, (358517/1000000)⟩⟩, ⟨.polynomial 34, [96, 94, 7], ⟨234, true, (337903/1000000)⟩⟩, ⟨.polynomial 35, [97, 10, 19], ⟨235, true, (206727/500000)⟩⟩, ⟨.polynomial 39, [22, 91, 7], ⟨128, true, (442461/1000000)⟩⟩, ⟨.polynomial 40, [19, 6, 41], ⟨359, true, (87983/200000)⟩⟩, ⟨.polynomial 41, [82, 43, 14], ⟨148, true, (194159/500000)⟩⟩, ⟨.polynomial 64, [17, 11, 15], ⟨158, true, (363253/1000000)⟩⟩]
def state36 : List Endpoint := [⟨158, true, (363253/1000000)⟩, ⟨148, true, (194159/500000)⟩, ⟨359, true, (87983/200000)⟩, ⟨128, true, (442461/1000000)⟩, ⟨235, true, (206727/500000)⟩, ⟨234, true, (337903/1000000)⟩, ⟨13, true, (358517/1000000)⟩, ⟨25, true, (178017/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 98, 105, 14, 38, 4], ⟨357, true, (82661/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 96, 104, 113, 37, 102, 2], ⟨146, true, (410721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 26, 50, 111, 106, 22, 84], ⟨169, true, (112697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 2, 108, 44, 107, 23, 85], ⟨179, true, (49043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 94, 21, 113, 43, 29, 4], ⟨568, true, (103889/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [79, 89, 48, 111, 117, 105, 31], ⟨267, true, (63/625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [80, 90, 49, 112, 114, 98, 29], ⟨378, true, (67971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [78, 20, 107, 109, 14, 45, 114], ⟨56, true, (1441/4000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (1441/4000)⟩, ⟨378, true, (67971/500000)⟩, ⟨267, true, (63/625)⟩, ⟨568, true, (103889/500000)⟩, ⟨179, true, (49043/500000)⟩, ⟨169, true, (112697/1000000)⟩, ⟨146, true, (410721/1000000)⟩, ⟨357, true, (82661/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [79, 21, 108, 110, 106, 7, 95], ⟨567, true, (103387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [79, 99, 35, 111, 43, 101, 10], ⟨468, true, (173009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 100, 36, 112, 41, 3, 26], ⟨678, true, (39747/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [79, 1, 106, 111, 112, 14], ⟨126, true, (78001/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [79, 30, 109, 110, 17, 106, 105], ⟨347, true, (103671/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [79, 57, 21, 111, 47, 99, 42], ⟨478, true, (172433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [78, 98, 54, 1, 16, 99, 96], ⟨579, true, (130027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [78, 98, 24, 2, 21, 51, 119], ⟨17, true, (34093/200000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (34093/200000)⟩, ⟨579, true, (130027/1000000)⟩, ⟨478, true, (172433/1000000)⟩, ⟨347, true, (103671/500000)⟩, ⟨126, true, (78001/500000)⟩, ⟨678, true, (39747/250000)⟩, ⟨468, true, (173009/1000000)⟩, ⟨567, true, (103387/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨17, true, (34093/200000)⟩, ⟨579, true, (130027/1000000)⟩, ⟨478, true, (172433/1000000)⟩, ⟨126, true, (78001/500000)⟩, ⟨678, true, (39747/250000)⟩, ⟨468, true, (173009/1000000)⟩, ⟨567, true, (103387/1000000)⟩, ⟨56, true, (1441/4000)⟩, ⟨267, true, (63/625)⟩, ⟨568, true, (103889/500000)⟩, ⟨179, true, (49043/500000)⟩, ⟨169, true, (112697/1000000)⟩, ⟨146, true, (410721/1000000)⟩, ⟨235, true, (206727/500000)⟩, ⟨13, true, (358517/1000000)⟩, ⟨25, true, (178017/500000)⟩, ⟨379, true, (36153/250000)⟩, ⟨168, true, (48381/250000)⟩, ⟨578, true, (138793/1000000)⟩, ⟨256, true, (5141/40000)⟩, ⟨178, true, (123271/1000000)⟩, ⟨157, true, (101189/1000000)⟩, ⟨139, true, (140531/1000000)⟩, ⟨138, true, (25349/100000)⟩, ⟨356, true, (191929/1000000)⟩, ⟨35, true, (359431/500000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (19419449511/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 20, 22, 23, 25, 27, 28, 31, 32, 34, 36, 39, 40, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [29, 51, 53, 2, 12, 17, 11], ⟨167, true, (83553/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 21, 19, 22, 26, 15, 79], ⟨37, true, (90689/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 22, 20, 23, 26, 62, 61], ⟨367, true, (108651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [30, 54, 4, 21, 18, 84, 83], ⟨27, true, (42517/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [31, 55, 5, 22, 65, 27, 26], ⟨137, true, (46427/200000)⟩⟩, ⟨.polynomial 45, [30, 50], ⟨58, true, (229649/500000)⟩⟩, ⟨.polynomial 46, [3, 12], ⟨35, true, (89861/125000)⟩⟩, ⟨.polynomial 47, [3, 82, 75], ⟨25, true, (89017/250000)⟩⟩]
def state39 : List Endpoint := [⟨25, true, (89017/250000)⟩, ⟨35, true, (89861/125000)⟩, ⟨58, true, (229649/500000)⟩, ⟨137, true, (46427/200000)⟩, ⟨27, true, (42517/250000)⟩, ⟨367, true, (108651/1000000)⟩, ⟨37, true, (90689/250000)⟩, ⟨167, true, (83553/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [84, 8, 62], ⟨14, true, (71293/200000)⟩⟩, ⟨.polynomial 65, [81, 12, 69], ⟨123, true, (171001/500000)⟩⟩, ⟨.polynomial 50, [80, 75, 15], ⟨248, true, (359009/1000000)⟩⟩, ⟨.polynomial 51, [30, 76, 20], ⟨258, true, (429303/1000000)⟩⟩, ⟨.polynomial 52, [15, 77, 29], ⟨128, true, (221263/500000)⟩⟩, ⟨.polynomial 53, [21, 78, 17], ⟨278, true, (88197/250000)⟩⟩, ⟨.polynomial 55, [68, 16, 34], ⟨148, true, (12147/31250)⟩⟩, ⟨.polynomial 56, [17, 68, 66], ⟨489, true, (358433/1000000)⟩⟩]
def state40 : List Endpoint := [⟨489, true, (358433/1000000)⟩, ⟨148, true, (12147/31250)⟩, ⟨278, true, (88197/250000)⟩, ⟨128, true, (221263/500000)⟩, ⟨258, true, (429303/1000000)⟩, ⟨248, true, (359009/1000000)⟩, ⟨123, true, (171001/500000)⟩, ⟨14, true, (71293/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [37, 22, 15], ⟨156, true, (185841/500000)⟩⟩, ⟨.polynomial 1, [100, 6, 98, 88, 52], ⟨24, true, (3803/15625)⟩⟩, ⟨.polynomial 2, [89, 83, 88, 5, 56], ⟨126, true, (39003/250000)⟩⟩, ⟨.polynomial 3, [12, 81, 97, 83, 67], ⟨358, true, (126589/1000000)⟩⟩, ⟨.polynomial 6, [13, 80, 99, 81, 66], ⟨356, true, (191933/1000000)⟩⟩, ⟨.polynomial 7, [35, 1, 99, 82, 68], ⟨138, true, (253499/1000000)⟩⟩, ⟨.polynomial 8, [15, 90, 97, 35, 72], ⟨357, true, (82663/500000)⟩⟩, ⟨.polynomial 9, [37, 75, 97, 84, 54], ⟨15, true, (9457/62500)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (9457/62500)⟩, ⟨357, true, (82663/500000)⟩, ⟨138, true, (253499/1000000)⟩, ⟨356, true, (191933/1000000)⟩, ⟨358, true, (126589/1000000)⟩, ⟨126, true, (39003/250000)⟩, ⟨24, true, (3803/15625)⟩, ⟨156, true, (185841/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 9, [38, 76, 98, 85, 67], ⟨139, true, (140539/1000000)⟩⟩, ⟨.polynomial 63, [12, 35, 91, 45, 51], ⟨189, true, (24367/250000)⟩⟩, ⟨.polynomial 58, [87, 80, 21, 84, 60], ⟨157, true, (25299/250000)⟩⟩, ⟨.polynomial 13, [41, 97, 87, 9, 106, 98, 68], ⟨16, true, (17253/100000)⟩⟩, ⟨.polynomial 60, [79, 97, 2, 96, 38, 16, 64], ⟨178, true, (123307/1000000)⟩⟩, ⟨.polynomial 16, [93, 111, 106, 101, 22, 99, 77], ⟨256, true, (8033/62500)⟩⟩, ⟨.polynomial 66, [22, 25, 98, 44, 105, 20, 62], ⟨27, true, (85041/500000)⟩⟩, ⟨.polynomial 61, [102, 90, 16, 103, 20, 91, 66], ⟨346, true, (76001/500000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (76001/500000)⟩, ⟨27, true, (85041/500000)⟩, ⟨256, true, (8033/62500)⟩, ⟨178, true, (123307/1000000)⟩, ⟨16, true, (17253/100000)⟩, ⟨157, true, (25299/250000)⟩, ⟨189, true, (24367/250000)⟩, ⟨139, true, (140539/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 62, [100, 17, 18, 90, 20, 86, 71], ⟨578, true, (69457/500000)⟩⟩, ⟨.polynomial 23, [13, 5, 27, 93, 111, 16, 80], ⟨168, true, (96807/500000)⟩⟩, ⟨.polynomial 25, [27, 44, 10, 50, 48, 35, 66], ⟨79, true, (159963/1000000)⟩⟩, ⟨.polynomial 26, [28, 86, 15, 0, 113, 36, 77], ⟨379, true, (72319/500000)⟩⟩, ⟨.polynomial 27, [107, 87, 23, 89, 25, 46, 66], ⟨279, true, (186023/1000000)⟩⟩, ⟨.polynomial 29, [6, 112, 105], ⟨25, true, (178041/500000)⟩⟩, ⟨.polynomial 31, [117, 10, 98], ⟨13, true, (35853/100000)⟩⟩, ⟨.polynomial 34, [111, 109, 7], ⟨234, true, (169001/500000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (169001/500000)⟩, ⟨13, true, (35853/100000)⟩, ⟨25, true, (178041/500000)⟩, ⟨279, true, (186023/1000000)⟩, ⟨379, true, (72319/500000)⟩, ⟨79, true, (159963/1000000)⟩, ⟨168, true, (96807/500000)⟩, ⟨578, true, (69457/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨234, true, (169001/500000)⟩, ⟨13, true, (35853/100000)⟩, ⟨25, true, (178041/500000)⟩, ⟨279, true, (186023/1000000)⟩, ⟨379, true, (72319/500000)⟩, ⟨168, true, (96807/500000)⟩, ⟨578, true, (69457/500000)⟩, ⟨346, true, (76001/500000)⟩, ⟨27, true, (85041/500000)⟩, ⟨256, true, (8033/62500)⟩, ⟨178, true, (123307/1000000)⟩, ⟨16, true, (17253/100000)⟩, ⟨157, true, (25299/250000)⟩, ⟨139, true, (140539/1000000)⟩, ⟨357, true, (82663/500000)⟩, ⟨138, true, (253499/1000000)⟩, ⟨356, true, (191933/1000000)⟩, ⟨358, true, (126589/1000000)⟩, ⟨126, true, (39003/250000)⟩, ⟨489, true, (358433/1000000)⟩, ⟨278, true, (88197/250000)⟩, ⟨248, true, (359009/1000000)⟩, ⟨14, true, (71293/200000)⟩, ⟨35, true, (89861/125000)⟩, ⟨58, true, (229649/500000)⟩, ⟨137, true, (46427/200000)⟩, ⟨37, true, (90689/250000)⟩, ⟨17, true, (34093/200000)⟩, ⟨579, true, (130027/1000000)⟩, ⟨478, true, (172433/1000000)⟩, ⟨56, true, (1441/4000)⟩, ⟨127, false, (70369/125000)⟩, ⟨589, false, (327067685859/500000000000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 24, 26, 29, 31, 33, 34, 35, 38, 40, 41, 42, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [77, 9, 16], ⟨235, true, (413461/1000000)⟩⟩, ⟨.polynomial 39, [19, 71, 6], ⟨128, true, (221313/500000)⟩⟩, ⟨.polynomial 40, [16, 6, 30], ⟨359, true, (439991/1000000)⟩⟩, ⟨.polynomial 41, [62, 32, 13], ⟨148, true, (19437/50000)⟩⟩, ⟨.polynomial 64, [16, 10, 14], ⟨158, true, (363417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 78, 85, 13, 28, 4], ⟨357, true, (165327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 76, 84, 92, 28, 82, 2], ⟨146, true, (20547/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 23, 37, 91, 86, 20, 64], ⟨169, true, (112707/1000000)⟩⟩]
def state44 : List Endpoint := [⟨169, true, (112707/1000000)⟩, ⟨146, true, (20547/50000)⟩, ⟨357, true, (165327/1000000)⟩, ⟨158, true, (363417/1000000)⟩, ⟨148, true, (19437/50000)⟩, ⟨359, true, (439991/1000000)⟩, ⟨128, true, (221313/500000)⟩, ⟨235, true, (413461/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 2, 88, 34, 87, 21, 65], ⟨179, true, (98087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [60, 74, 20, 93, 33, 26, 4], ⟨568, true, (103907/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 69, 37, 91, 96, 85, 28], ⟨267, true, (100809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [60, 70, 38, 92, 94, 78, 26], ⟨378, true, (135943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 19, 87, 89, 14, 35, 94], ⟨56, true, (360277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 20, 88, 90, 86, 7, 75], ⟨567, true, (25847/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 79, 32, 91, 35, 81, 10], ⟨468, true, (34623/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 80, 33, 92, 35, 3, 25], ⟨678, true, (79529/500000)⟩⟩]
def state45 : List Endpoint := [⟨678, true, (79529/500000)⟩, ⟨468, true, (34623/200000)⟩, ⟨567, true, (25847/250000)⟩, ⟨56, true, (360277/1000000)⟩, ⟨378, true, (135943/1000000)⟩, ⟨267, true, (100809/1000000)⟩, ⟨568, true, (103907/500000)⟩, ⟨179, true, (98087/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [59, 1, 86, 91, 92, 14], ⟨126, true, (156027/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 29, 89, 90, 17, 86, 85], ⟨347, true, (51839/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [59, 46, 21, 91, 39, 79, 37], ⟨478, true, (172553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 78, 44, 1, 16, 79, 76], ⟨579, true, (26007/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 78, 24, 2, 21, 42, 99], ⟨17, true, (34103/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 77, 79, 2, 14, 26, 13], ⟨167, true, (83579/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 32, 28, 34, 38, 87, 86], ⟨367, true, (6791/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 79, 3, 29, 89, 38, 36], ⟨137, true, (14509/62500)⟩⟩]
def state46 : List Endpoint := [⟨137, true, (14509/62500)⟩, ⟨367, true, (6791/62500)⟩, ⟨167, true, (83579/500000)⟩, ⟨17, true, (34103/200000)⟩, ⟨579, true, (26007/200000)⟩, ⟨478, true, (172553/1000000)⟩, ⟨347, true, (51839/250000)⟩, ⟨126, true, (156027/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨137, true, (14509/62500)⟩, ⟨367, true, (6791/62500)⟩, ⟨167, true, (83579/500000)⟩, ⟨17, true, (34103/200000)⟩, ⟨579, true, (26007/200000)⟩, ⟨478, true, (172553/1000000)⟩, ⟨126, true, (156027/1000000)⟩, ⟨678, true, (79529/500000)⟩, ⟨468, true, (34623/200000)⟩, ⟨567, true, (25847/250000)⟩, ⟨56, true, (360277/1000000)⟩, ⟨378, true, (135943/1000000)⟩, ⟨267, true, (100809/1000000)⟩, ⟨568, true, (103907/500000)⟩, ⟨179, true, (98087/1000000)⟩, ⟨235, true, (413461/1000000)⟩, ⟨13, true, (35853/100000)⟩, ⟨379, true, (72319/500000)⟩, ⟨168, true, (96807/500000)⟩, ⟨256, true, (8033/62500)⟩, ⟨178, true, (123307/1000000)⟩, ⟨157, true, (25299/250000)⟩, ⟨35, true, (89861/125000)⟩, ⟨127, false, (70369/125000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨139, false, (30283599673/50000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨15, false, (8151261453/12500000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨34, false, (10210285069/12500000000)⟩, ⟨28, false, (46964053089/100000000000)⟩, ⟨25, false, (79621127337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (15673/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 25, 28, 29, 33, 34, 36, 47, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [22, 41], ⟨58, true, (91863/200000)⟩⟩, ⟨.polynomial 46, [2, 10], ⟨35, true, (359447/500000)⟩⟩, ⟨.polynomial 48, [73, 5, 52], ⟨14, true, (71303/200000)⟩⟩, ⟨.polynomial 50, [68, 63, 11], ⟨248, true, (71823/200000)⟩⟩, ⟨.polynomial 51, [23, 64, 17], ⟨258, true, (214671/500000)⟩⟩, ⟨.polynomial 52, [11, 65, 23], ⟨128, true, (442641/1000000)⟩⟩, ⟨.polynomial 53, [18, 66, 13], ⟨278, true, (352867/1000000)⟩⟩, ⟨.polynomial 55, [57, 12, 27], ⟨148, true, (19443/50000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (19443/50000)⟩, ⟨278, true, (352867/1000000)⟩, ⟨128, true, (442641/1000000)⟩, ⟨258, true, (214671/500000)⟩, ⟨248, true, (71823/200000)⟩, ⟨14, true, (71303/200000)⟩, ⟨35, true, (359447/500000)⟩, ⟨58, true, (91863/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [13, 57, 55], ⟨489, true, (358553/1000000)⟩⟩, ⟨.polynomial 57, [30, 18, 11], ⟨156, true, (185871/500000)⟩⟩, ⟨.polynomial 1, [87, 6, 85, 76, 41], ⟨24, true, (243403/1000000)⟩⟩, ⟨.polynomial 2, [77, 71, 76, 5, 45], ⟨126, true, (156029/1000000)⟩⟩, ⟨.polynomial 3, [10, 69, 85, 71, 56], ⟨358, true, (12659/100000)⟩⟩, ⟨.polynomial 6, [11, 68, 87, 69, 55], ⟨356, true, (95967/500000)⟩⟩, ⟨.polynomial 8, [12, 77, 84, 29, 60], ⟨357, true, (10333/62500)⟩⟩, ⟨.polynomial 9, [31, 63, 84, 71, 42], ⟨15, true, (75657/500000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (75657/500000)⟩, ⟨357, true, (10333/62500)⟩, ⟨356, true, (95967/500000)⟩, ⟨358, true, (12659/100000)⟩, ⟨126, true, (156029/1000000)⟩, ⟨24, true, (243403/1000000)⟩, ⟨156, true, (185871/500000)⟩, ⟨489, true, (358553/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 9, [32, 64, 85, 72, 55], ⟨139, true, (7027/50000)⟩⟩, ⟨.polynomial 63, [11, 31, 78, 37, 40], ⟨189, true, (48747/500000)⟩⟩, ⟨.polynomial 58, [74, 68, 18, 71, 48], ⟨157, true, (101197/1000000)⟩⟩, ⟨.polynomial 13, [35, 84, 74, 8, 93, 85, 56], ⟨16, true, (172533/1000000)⟩⟩, ⟨.polynomial 60, [67, 84, 2, 83, 34, 15, 52], ⟨178, true, (30829/250000)⟩⟩, ⟨.polynomial 16, [80, 97, 93, 88, 19, 86, 65], ⟨256, true, (128529/1000000)⟩⟩, ⟨.polynomial 61, [88, 76, 14, 89, 18, 77, 53], ⟨346, true, (152031/1000000)⟩⟩, ⟨.polynomial 62, [86, 15, 16, 76, 18, 73, 58], ⟨578, true, (69473/500000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (69473/500000)⟩, ⟨346, true, (152031/1000000)⟩, ⟨256, true, (128529/1000000)⟩, ⟨178, true, (30829/250000)⟩, ⟨16, true, (172533/1000000)⟩, ⟨157, true, (101197/1000000)⟩, ⟨189, true, (48747/500000)⟩, ⟨139, true, (7027/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 23, [11, 4, 23, 79, 97, 14, 67], ⟨168, true, (48409/250000)⟩⟩, ⟨.polynomial 25, [23, 39, 9, 42, 41, 29, 53], ⟨79, true, (6399/40000)⟩⟩, ⟨.polynomial 26, [24, 73, 13, 0, 99, 30, 64], ⟨379, true, (144643/1000000)⟩⟩, ⟨.polynomial 27, [93, 74, 21, 76, 23, 41, 53], ⟨279, true, (186053/1000000)⟩⟩, ⟨.polynomial 31, [102, 8, 83], ⟨13, true, (358533/1000000)⟩⟩, ⟨.polynomial 34, [96, 94, 6], ⟨234, true, (338031/1000000)⟩⟩, ⟨.polynomial 39, [18, 90, 5], ⟨128, true, (88533/200000)⟩⟩, ⟨.polynomial 40, [16, 4, 35], ⟨359, true, (220003/500000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (220003/500000)⟩, ⟨128, true, (88533/200000)⟩, ⟨234, true, (338031/1000000)⟩, ⟨13, true, (358533/1000000)⟩, ⟨279, true, (186053/1000000)⟩, ⟨379, true, (144643/1000000)⟩, ⟨79, true, (6399/40000)⟩, ⟨168, true, (48409/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [82, 37, 11], ⟨148, true, (388869/1000000)⟩⟩, ⟨.polynomial 64, [14, 9, 12], ⟨158, true, (363459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 94, 102, 110, 31, 100, 1], ⟨146, true, (102749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 21, 45, 109, 104, 18, 83], ⟨169, true, (112709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 91, 16, 110, 35, 23, 2], ⟨568, true, (207823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [77, 87, 40, 108, 113, 102, 25], ⟨267, true, (100811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [74, 93, 26, 105, 34, 95, 5], ⟨468, true, (173149/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [75, 94, 27, 106, 32, 50, 18], ⟨678, true, (6363/40000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (6363/40000)⟩, ⟨468, true, (173149/1000000)⟩, ⟨267, true, (100811/1000000)⟩, ⟨568, true, (207823/1000000)⟩, ⟨169, true, (112709/1000000)⟩, ⟨146, true, (102749/250000)⟩, ⟨158, true, (363459/1000000)⟩, ⟨148, true, (388869/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨678, true, (6363/40000)⟩, ⟨468, true, (173149/1000000)⟩, ⟨267, true, (100811/1000000)⟩, ⟨568, true, (207823/1000000)⟩, ⟨169, true, (112709/1000000)⟩, ⟨146, true, (102749/250000)⟩, ⟨359, true, (220003/500000)⟩, ⟨128, true, (88533/200000)⟩, ⟨234, true, (338031/1000000)⟩, ⟨13, true, (358533/1000000)⟩, ⟨279, true, (186053/1000000)⟩, ⟨379, true, (144643/1000000)⟩, ⟨168, true, (48409/250000)⟩, ⟨578, true, (69473/500000)⟩, ⟨256, true, (128529/1000000)⟩, ⟨178, true, (30829/250000)⟩, ⟨157, true, (101197/1000000)⟩, ⟨15, true, (75657/500000)⟩, ⟨357, true, (10333/62500)⟩, ⟨356, true, (95967/500000)⟩, ⟨358, true, (12659/100000)⟩, ⟨489, true, (358553/1000000)⟩, ⟨248, true, (71823/200000)⟩, ⟨14, true, (71303/200000)⟩, ⟨35, true, (359447/500000)⟩, ⟨137, true, (14509/62500)⟩, ⟨579, true, (26007/200000)⟩, ⟨567, true, (25847/250000)⟩, ⟨378, true, (135943/1000000)⟩, ⟨179, true, (98087/1000000)⟩, ⟨127, false, (70369/125000)⟩, ⟨158, false, (3043554723/3906250000)⟩, ⟨489, false, (518042531/800000000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨349, false, (20254550319/25000000000)⟩, ⟨134, false, (21783031533/25000000000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨125, false, (40715848191/50000000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨38, false, (5824571531/12500000000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4487883791/7812500000)⟩, ⟨345, true, (16373/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (117502534037/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 24, 25, 26, 27, 31, 36, 37, 38, 40, 44, 49, 51, 54, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [40, 1, 61, 66, 67, 7], ⟨126, true, (156033/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [40, 17, 64, 65, 9, 61, 60], ⟨347, true, (648/3125)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [40, 28, 12, 66, 24, 56, 23], ⟨478, true, (172589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 55, 28, 1, 9, 56, 53], ⟨579, true, (130037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 55, 15, 2, 13, 27, 74], ⟨17, true, (6821/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [37, 54, 56, 2, 10, 17, 9], ⟨167, true, (16717/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 21, 19, 22, 25, 63, 62], ⟨367, true, (54329/500000)⟩⟩, ⟨.polynomial 45, [31, 53], ⟨58, true, (459319/1000000)⟩⟩]
def state52 : List Endpoint := [⟨58, true, (459319/1000000)⟩, ⟨367, true, (54329/500000)⟩, ⟨167, true, (16717/100000)⟩, ⟨17, true, (6821/40000)⟩, ⟨579, true, (130037/1000000)⟩, ⟨478, true, (172589/1000000)⟩, ⟨347, true, (648/3125)⟩, ⟨126, true, (156033/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [1, 35], ⟨35, true, (44931/62500)⟩⟩, ⟨.polynomial 50, [75, 70, 10], ⟨248, true, (359149/1000000)⟩⟩, ⟨.polynomial 51, [24, 71, 13], ⟨258, true, (53669/125000)⟩⟩, ⟨.polynomial 52, [10, 72, 23], ⟨128, true, (442669/1000000)⟩⟩, ⟨.polynomial 53, [14, 73, 12], ⟨278, true, (176443/500000)⟩⟩, ⟨.polynomial 55, [65, 10, 28], ⟨148, true, (77781/200000)⟩⟩, ⟨.polynomial 56, [11, 65, 63], ⟨489, true, (358589/1000000)⟩⟩, ⟨.polynomial 57, [31, 42, 9], ⟨156, true, (74351/200000)⟩⟩]
def state53 : List Endpoint := [⟨156, true, (74351/200000)⟩, ⟨489, true, (358589/1000000)⟩, ⟨148, true, (77781/200000)⟩, ⟨278, true, (176443/500000)⟩, ⟨128, true, (442669/1000000)⟩, ⟨258, true, (53669/125000)⟩, ⟨248, true, (359149/1000000)⟩, ⟨35, true, (44931/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨156, true, (74351/200000)⟩, ⟨489, true, (358589/1000000)⟩, ⟨148, true, (77781/200000)⟩, ⟨278, true, (176443/500000)⟩, ⟨128, true, (442669/1000000)⟩, ⟨258, true, (53669/125000)⟩, ⟨248, true, (359149/1000000)⟩, ⟨35, true, (44931/62500)⟩, ⟨58, true, (459319/1000000)⟩, ⟨17, true, (6821/40000)⟩, ⟨579, true, (130037/1000000)⟩, ⟨478, true, (172589/1000000)⟩, ⟨13, true, (358533/1000000)⟩, ⟨379, true, (144643/1000000)⟩, ⟨256, true, (128529/1000000)⟩, ⟨178, true, (30829/250000)⟩, ⟨157, true, (101197/1000000)⟩, ⟨15, true, (75657/500000)⟩, ⟨357, true, (10333/62500)⟩, ⟨358, true, (12659/100000)⟩, ⟨378, true, (135943/1000000)⟩, ⟨179, true, (98087/1000000)⟩, ⟨127, false, (70369/125000)⟩, ⟨148, false, (71013718571/100000000000)⟩, ⟨135, false, (108627/125000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨248, false, (62103021359/100000000000)⟩, ⟨124, false, (174885841127/200000000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨58, false, (853049051/1000000000)⟩, ⟨14, false, (75039/100000)⟩, ⟨13, false, (8151261453/12500000000)⟩, ⟨35, false, (108627/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3216968467/25000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 25, 27, 30, 31, 32, 33, 34, 36, 44, 45, 46, 49, 50, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 1, [57, 6, 55, 48, 25], ⟨24, true, (243407/1000000)⟩⟩, ⟨.polynomial 2, [49, 44, 48, 5, 28], ⟨126, true, (78017/500000)⟩⟩, ⟨.polynomial 63, [6, 23, 46, 17, 24], ⟨189, true, (97501/1000000)⟩⟩, ⟨.polynomial 13, [15, 50, 44, 2, 57, 51, 33], ⟨16, true, (86267/500000)⟩⟩, ⟨.polynomial 60, [39, 50, 1, 49, 25, 9, 30], ⟨178, true, (61659/500000)⟩⟩, ⟨.polynomial 62, [50, 7, 8, 45, 10, 43, 33], ⟨578, true, (27791/200000)⟩⟩, ⟨.polynomial 23, [25, 2, 14, 47, 59, 6, 40], ⟨168, true, (193641/1000000)⟩⟩, ⟨.polynomial 25, [14, 28, 24, 20, 19, 17, 31], ⟨79, true, (159977/1000000)⟩⟩]
def state54 : List Endpoint := [⟨79, true, (159977/1000000)⟩, ⟨168, true, (193641/1000000)⟩, ⟨578, true, (27791/200000)⟩, ⟨178, true, (61659/500000)⟩, ⟨16, true, (86267/500000)⟩, ⟨189, true, (97501/1000000)⟩, ⟨126, true, (78017/500000)⟩, ⟨24, true, (243407/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 26, [15, 43, 27, 0, 61, 18, 39], ⟨379, true, (36161/250000)⟩⟩, ⟨.polynomial 27, [57, 44, 13, 46, 15, 30, 32], ⟨279, true, (93031/500000)⟩⟩, ⟨.polynomial 31, [64, 6, 51], ⟨13, true, (179267/500000)⟩⟩, ⟨.polynomial 39, [9, 54, 4], ⟨128, true, (17707/40000)⟩⟩, ⟨.polynomial 40, [30, 3, 22], ⟨359, true, (440009/1000000)⟩⟩, ⟨.polynomial 41, [51, 24, 8], ⟨148, true, (388907/1000000)⟩⟩, ⟨.polynomial 64, [30, 8, 9], ⟨158, true, (36347/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 56, 11, 69, 23, 34, 0], ⟨568, true, (8313/40000)⟩⟩]
def state55 : List Endpoint := [⟨568, true, (8313/40000)⟩, ⟨158, true, (36347/100000)⟩, ⟨148, true, (388907/1000000)⟩, ⟨359, true, (440009/1000000)⟩, ⟨128, true, (17707/40000)⟩, ⟨13, true, (179267/500000)⟩, ⟨279, true, (93031/500000)⟩, ⟨379, true, (36161/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 54, 25, 68, 72, 63, 14], ⟨267, true, (25203/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 58, 15, 66, 23, 59, 3], ⟨468, true, (173159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [47, 59, 16, 67, 21, 38, 13], ⟨678, true, (159079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [46, 1, 62, 66, 67, 7], ⟨126, true, (31207/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [46, 30, 10, 65, 26, 59, 21], ⟨478, true, (863/5000)⟩⟩, ⟨.polynomial 50, [68, 64, 3], ⟨248, true, (359159/1000000)⟩⟩, ⟨.polynomial 51, [36, 65, 6], ⟨258, true, (214677/500000)⟩⟩, ⟨.polynomial 52, [3, 66, 16], ⟨128, true, (110669/250000)⟩⟩]
def state56 : List Endpoint := [⟨128, true, (110669/250000)⟩, ⟨258, true, (214677/500000)⟩, ⟨248, true, (359159/1000000)⟩, ⟨478, true, (863/5000)⟩, ⟨126, true, (31207/200000)⟩, ⟨678, true, (159079/1000000)⟩, ⟨468, true, (173159/1000000)⟩, ⟨267, true, (25203/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨128, true, (110669/250000)⟩, ⟨258, true, (214677/500000)⟩, ⟨248, true, (359159/1000000)⟩, ⟨478, true, (863/5000)⟩, ⟨126, true, (31207/200000)⟩, ⟨678, true, (159079/1000000)⟩, ⟨267, true, (25203/250000)⟩, ⟨359, true, (440009/1000000)⟩, ⟨13, true, (179267/500000)⟩, ⟨178, true, (61659/500000)⟩, ⟨378, true, (135943/1000000)⟩, ⟨179, true, (98087/1000000)⟩, ⟨127, false, (70369/125000)⟩, ⟨128, false, (32965574283/40000000000)⟩, ⟨259, false, (745081/1000000)⟩, ⟨123, false, (130418233159/200000000000)⟩, ⟨234, false, (80935913787/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43764573853/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (468193049/781250000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 11, 13, 19, 44, 45, 46, 49, 50, 53, 54, 59, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 53, [6, 22, 5], ⟨278, true, (352891/1000000)⟩⟩, ⟨.polynomial 1, [35, 3, 34, 28, 14], ⟨24, true, (15213/62500)⟩⟩, ⟨.polynomial 63, [2, 13, 25, 11, 14], ⟨189, true, (48751/500000)⟩⟩, ⟨.polynomial 13, [11, 29, 23, 1, 35, 30, 19], ⟨16, true, (34507/200000)⟩⟩, ⟨.polynomial 60, [21, 29, 1, 28, 15, 5, 18], ⟨178, true, (123319/1000000)⟩⟩, ⟨.polynomial 31, [37, 1, 25], ⟨13, true, (71707/200000)⟩⟩, ⟨.polynomial 41, [25, 9, 1], ⟨148, true, (388919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [22, 27, 11, 35, 9, 28, 0], ⟨468, true, (86581/500000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (86581/500000)⟩, ⟨148, true, (388919/1000000)⟩, ⟨13, true, (71707/200000)⟩, ⟨178, true, (123319/1000000)⟩, ⟨16, true, (34507/200000)⟩, ⟨189, true, (48751/500000)⟩, ⟨24, true, (15213/62500)⟩, ⟨278, true, (352891/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [23, 28, 12, 36, 7, 18, 3], ⟨678, true, (3977/25000)⟩⟩, ⟨.polynomial 50, [35, 31, 1], ⟨248, true, (179581/500000)⟩⟩, ⟨.polynomial 53, [16, 32, 1], ⟨278, true, (88223/250000)⟩⟩]
def state58 : List Endpoint := [⟨278, true, (88223/250000)⟩, ⟨248, true, (179581/500000)⟩, ⟨678, true, (3977/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-71707/200000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-179581/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-440009/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-88223/250000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (71707/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((71707/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨248, true, (179581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((179581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨359, true, (440009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((440009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (88223/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((88223/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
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

def terminalBox : Box := [((3989/25000),(460117/1000000)), ((130253/1000000),(395139/1000000)), ((637813/1000000),(865647/1000000)), ((587109/1000000),(865647/1000000)), ((637813/1000000),(865647/1000000)), ((5009/8000),(17471/20000)), ((24441/62500),(121849/200000)), ((15293/100000),(5696/15625)), ((490723/1000000),(668357/1000000)), ((477911/1000000),(388553/500000)), ((40793/50000),1), ((174193/1000000),(453481/1000000)), ((130253/1000000),(106597/250000)), ((394591/500000),1)]

def box0 : Box := [((139591/1000000),(23131/50000)), ((63213/500000),(21537/50000)), ((15673/25000),(108627/125000)), ((576151/1000000),(108627/125000)), ((15673/25000),(108627/125000)), ((311849/500000),(175039/200000)), ((186499/500000),(125769/200000)), ((28257/200000),(374889/1000000)), ((490723/1000000),(136077/200000)), ((458731/1000000),(24369/31250)), ((79751/100000),1), ((165011/1000000),(114469/250000)), ((63213/500000),(223393/500000)), ((783453/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62409/500000)⟩, ⟨1,0,true,(139591/1000000)⟩, ⟨2,1,true,(63213/500000)⟩, ⟨3,11,true,(165011/1000000)⟩, ⟨4,0,false,(23131/50000)⟩, ⟨5,12,true,(63213/500000)⟩, ⟨6,3,true,(576151/1000000)⟩, ⟨6,11,false,(114469/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((139591/1000000),(23131/50000)), ((63213/500000),(21537/50000)), ((15673/25000),(867899/1000000)), ((576151/1000000),(108627/125000)), ((15673/25000),(108627/125000)), ((311849/500000),(874763/1000000)), ((186499/500000),(621409/1000000)), ((367/2500),(374889/1000000)), ((490723/1000000),(136077/200000)), ((458731/1000000),(778943/1000000)), ((402389/500000),1), ((165011/1000000),(114469/250000)), ((63213/500000),(429007/1000000)), ((39273/50000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(867899/1000000)⟩, ⟨7,10,true,(402389/500000)⟩, ⟨8,12,false,(429007/1000000)⟩, ⟨9,5,false,(874763/1000000)⟩, ⟨9,13,true,(39273/50000)⟩, ⟨10,6,false,(621409/1000000)⟩, ⟨11,9,false,(778943/1000000)⟩, ⟨12,7,true,(367/2500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((139591/1000000),(23131/50000)), ((63213/500000),(207843/500000)), ((63141/100000),(867899/1000000)), ((576151/1000000),(108627/125000)), ((63141/100000),(867899/1000000)), ((311849/500000),(874763/1000000)), ((381013/1000000),(621409/1000000)), ((367/2500),(367851/1000000)), ((490723/1000000),(135161/200000)), ((59097/125000),(778943/1000000)), ((402389/500000),1), ((165011/1000000),(114469/250000)), ((63213/500000),(429007/1000000)), ((39273/50000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(367851/1000000)⟩, ⟨14,1,false,(207843/500000)⟩, ⟨14,6,true,(381013/1000000)⟩, ⟨15,4,true,(63141/100000)⟩, ⟨15,8,false,(135161/200000)⟩, ⟨16,9,true,(59097/125000)⟩, ⟨17,2,true,(63141/100000)⟩, ⟨17,4,false,(867899/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((75873/500000),(23131/50000)), ((128661/1000000),(207843/500000)), ((63141/100000),(867899/1000000)), ((576151/1000000),(867899/1000000)), ((63141/100000),(867899/1000000)), ((624501/1000000),(437287/500000)), ((381013/1000000),(621409/1000000)), ((367/2500),(367851/1000000)), ((490723/1000000),(135161/200000)), ((59097/125000),(778943/1000000)), ((402389/500000),1), ((17181/100000),(114469/250000)), ((126533/1000000),(429007/1000000)), ((39273/50000),1)]
def cutGroup3 : List Cut := [⟨18,5,false,(437287/500000)⟩, ⟨19,12,true,(126533/1000000)⟩, ⟨20,1,true,(126533/1000000)⟩, ⟨21,5,true,(624501/1000000)⟩, ⟨22,3,false,(867899/1000000)⟩, ⟨1,0,true,(75873/500000)⟩, ⟨2,1,true,(128661/1000000)⟩, ⟨3,11,true,(17181/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((75873/500000),(115367/250000)), ((128661/1000000),(207843/500000)), ((63141/100000),(866397/1000000)), ((116801/200000),(867899/1000000)), ((63141/100000),(867899/1000000)), ((624501/1000000),(174839/200000)), ((381013/1000000),(621409/1000000)), ((367/2500),(367851/1000000)), ((490723/1000000),(135161/200000)), ((59097/125000),(778943/1000000)), ((811531/1000000),1), ((17181/100000),(56963/125000)), ((128661/1000000),(42789/100000)), ((39273/50000),1)]
def cutGroup4 : List Cut := [⟨4,0,false,(115367/250000)⟩, ⟨5,12,true,(128661/1000000)⟩, ⟨6,3,true,(116801/200000)⟩, ⟨6,11,false,(56963/125000)⟩, ⟨7,2,false,(866397/1000000)⟩, ⟨7,10,true,(811531/1000000)⟩, ⟨8,12,false,(42789/100000)⟩, ⟨9,5,false,(174839/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((75873/500000),(115367/250000)), ((128661/1000000),(403317/1000000)), ((63141/100000),(866397/1000000)), ((116801/200000),(867899/1000000)), ((635169/1000000),(867899/1000000)), ((624501/1000000),(174839/200000)), ((387763/1000000),(614523/1000000)), ((151347/1000000),(5723/15625)), ((490723/1000000),(135161/200000)), ((59097/125000),(389053/500000)), ((811531/1000000),1), ((17181/100000),(56963/125000)), ((128661/1000000),(42789/100000)), ((787321/1000000),1)]
def cutGroup5 : List Cut := [⟨9,13,true,(787321/1000000)⟩, ⟨10,6,false,(614523/1000000)⟩, ⟨11,9,false,(389053/500000)⟩, ⟨12,7,true,(151347/1000000)⟩, ⟨13,7,false,(5723/15625)⟩, ⟨14,1,false,(403317/1000000)⟩, ⟨14,6,true,(387763/1000000)⟩, ⟨15,4,true,(635169/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((75873/500000),(115367/250000)), ((64387/500000),(403317/1000000)), ((635169/1000000),(866397/1000000)), ((116801/200000),(867899/1000000)), ((635169/1000000),(866397/1000000)), ((625583/1000000),(873939/1000000)), ((387763/1000000),(614523/1000000)), ((151347/1000000),(5723/15625)), ((490723/1000000),(167953/250000)), ((47639/100000),(389053/500000)), ((811531/1000000),1), ((17181/100000),(56963/125000)), ((64387/500000),(42789/100000)), ((787321/1000000),1)]
def cutGroup6 : List Cut := [⟨15,8,false,(167953/250000)⟩, ⟨16,9,true,(47639/100000)⟩, ⟨17,2,true,(635169/1000000)⟩, ⟨17,4,false,(866397/1000000)⟩, ⟨18,5,false,(873939/1000000)⟩, ⟨19,12,true,(64387/500000)⟩, ⟨20,1,true,(64387/500000)⟩, ⟨21,5,true,(625583/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3989/25000),(460117/1000000)), ((65091/500000),(403317/1000000)), ((635169/1000000),(866397/1000000)), ((587109/1000000),(866397/1000000)), ((635169/1000000),(866397/1000000)), ((625583/1000000),(873939/1000000)), ((387763/1000000),(614523/1000000)), ((151347/1000000),(5723/15625)), ((490723/1000000),(167953/250000)), ((47639/100000),(389053/500000)), ((811531/1000000),1), ((174193/1000000),(453481/1000000)), ((65091/500000),(42789/100000)), ((787321/1000000),1)]
def cutGroup7 : List Cut := [⟨22,3,false,(866397/1000000)⟩, ⟨1,0,true,(3989/25000)⟩, ⟨2,1,true,(65091/500000)⟩, ⟨3,11,true,(174193/1000000)⟩, ⟨4,0,false,(460117/1000000)⟩, ⟨5,12,true,(65091/500000)⟩, ⟨6,3,true,(587109/1000000)⟩, ⟨6,11,false,(453481/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((3989/25000),(460117/1000000)), ((65091/500000),(403317/1000000)), ((635169/1000000),(865647/1000000)), ((587109/1000000),(866397/1000000)), ((635169/1000000),(866397/1000000)), ((625583/1000000),(873679/1000000)), ((387763/1000000),(121849/200000)), ((15293/100000),(5723/15625)), ((490723/1000000),(167953/250000)), ((47639/100000),(388553/500000)), ((40793/50000),1), ((174193/1000000),(453481/1000000)), ((65091/500000),(106597/250000)), ((394591/500000),1)]
def cutGroup8 : List Cut := [⟨7,2,false,(865647/1000000)⟩, ⟨7,10,true,(40793/50000)⟩, ⟨8,12,false,(106597/250000)⟩, ⟨9,5,false,(873679/1000000)⟩, ⟨9,13,true,(394591/500000)⟩, ⟨10,6,false,(121849/200000)⟩, ⟨11,9,false,(388553/500000)⟩, ⟨12,7,true,(15293/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((3989/25000),(460117/1000000)), ((65091/500000),(395139/1000000)), ((637813/1000000),(865647/1000000)), ((587109/1000000),(866397/1000000)), ((637813/1000000),(865647/1000000)), ((625583/1000000),(873679/1000000)), ((24441/62500),(121849/200000)), ((15293/100000),(5696/15625)), ((490723/1000000),(668357/1000000)), ((477911/1000000),(388553/500000)), ((40793/50000),1), ((174193/1000000),(453481/1000000)), ((65091/500000),(106597/250000)), ((394591/500000),1)]
def cutGroup9 : List Cut := [⟨13,7,false,(5696/15625)⟩, ⟨14,1,false,(395139/1000000)⟩, ⟨14,6,true,(24441/62500)⟩, ⟨15,4,true,(637813/1000000)⟩, ⟨15,8,false,(668357/1000000)⟩, ⟨16,9,true,(477911/1000000)⟩, ⟨17,2,true,(637813/1000000)⟩, ⟨17,4,false,(865647/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,5,false,(17471/20000)⟩, ⟨19,12,true,(130253/1000000)⟩, ⟨20,1,true,(130253/1000000)⟩, ⟨21,5,true,(5009/8000)⟩, ⟨22,3,false,(865647/1000000)⟩]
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-237139239113/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-141131512609/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-4443462667/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-26319458263/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((50146454771/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-248688806629/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-77168021973/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5945267427/25000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-41325397979/200000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-24488872637/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1446215901/100000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((1548095917/25000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1720012911/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨378, false, (43520026389/125000000000)⟩, ⟨139, false, (4724927669/8000000000)⟩, ⟨359, false, (367697/500000)⟩, ⟨357, false, (93731/250000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨125, false, (4030756317/5000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨45, false, (567743689663/1000000000000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (371090966097/1000000000000)⟩, ⟨156, true, (313045824353/1000000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨349, true, (363921881477/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (20765898997/62500000000)⟩, ⟨127, true, (248688806629/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨249, true, (430040302609/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (16833458113/62500000000)⟩, ⟨69, true, (141131512609/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (431249546513/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (432256310337/1000000000000)⟩, ⟨29, true, (51396661523/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (19863048241/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((19863048241/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (191272145001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((191272145001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (313064901779/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((313064901779/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (34645462921/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((34645462921/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (43520026389/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((43520026389/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4724927669/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4724927669/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (367697/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((367697/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (93731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((93731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (865647/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((865647/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20038869783/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20038869783/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (868509363861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((868509363861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (818834752543/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((818834752543/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (367697/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((367697/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (19533340023/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((19533340023/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (4030756317/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((4030756317/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (300695021069/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((300695021069/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (872520610541/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((872520610541/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (6424034287/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((6424034287/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (367697/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((367697/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (318295804959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((318295804959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (831106882371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((831106882371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (61806330153/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((61806330153/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (71399/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((71399/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (567743689663/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((567743689663/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (19888970849/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((19888970849/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (113971118233/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((113971118233/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (61806330153/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((61806330153/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (865647/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((865647/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (81116282791/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((81116282791/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (114813160273/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((114813160273/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (152906932359/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((152906932359/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (371090966097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-371090966097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (313045824353/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-313045824353/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (131490636139/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-131490636139/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (637813/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-637813/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (363921881477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-363921881477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (74043864581/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-74043864581/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (134353/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-134353/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (20765898997/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-20765898997/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (248688806629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-248688806629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (89609801/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-89609801/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (430040302609/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-430040302609/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (76338532097/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-76338532097/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (49391790331/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-49391790331/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (16833458113/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-16833458113/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (141131512609/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-141131512609/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (431249546513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-431249546513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (432256310337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-432256310337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (51396661523/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-51396661523/500000000000))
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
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
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (-1,[179, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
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
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [85, 74, 50], ⟨39, true, (327131/1000000)⟩⟩, ⟨.polynomial 1, [93, 67, 91, 69, 12], ⟨24, true, (239773/1000000)⟩⟩, ⟨.polynomial 2, [70, 61, 69, 63, 17], ⟨126, true, (145821/1000000)⟩⟩, ⟨.polynomial 3, [90, 59, 86, 61, 31], ⟨358, true, (62889/500000)⟩⟩, ⟨.polynomial 4, [92, 57, 89, 61, 30], ⟨346, true, (38543/250000)⟩⟩, ⟨.polynomial 5, [88, 60, 4, 61, 33], ⟨389, true, (40669/250000)⟩⟩, ⟨.polynomial 6, [93, 59, 91, 60, 32], ⟨356, true, (200397/1000000)⟩⟩, ⟨.polynomial 7, [93, 3, 90, 61, 34], ⟨138, true, (246107/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (246107/1000000)⟩, ⟨356, true, (200397/1000000)⟩, ⟨389, true, (40669/250000)⟩, ⟨346, true, (38543/250000)⟩, ⟨358, true, (62889/500000)⟩, ⟨126, true, (145821/1000000)⟩, ⟨24, true, (239773/1000000)⟩, ⟨39, true, (327131/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 71, 86, 80, 38], ⟨357, true, (147947/1000000)⟩⟩, ⟨.polynomial 9, [95, 46, 85, 63, 14], ⟨15, true, (144363/1000000)⟩⟩, ⟨.polynomial 9, [96, 47, 86, 64, 31], ⟨139, true, (4311/31250)⟩⟩, ⟨.polynomial 10, [95, 74, 89, 81, 18], ⟨27, true, (34603/250000)⟩⟩, ⟨.polynomial 11, [81, 95, 58, 105, 78, 99, 40], ⟨258, true, (317317/1000000)⟩⟩, ⟨.polynomial 12, [81, 96, 56, 106, 79, 99, 41], ⟨128, true, (338003/1000000)⟩⟩, ⟨.polynomial 13, [100, 81, 67, 12, 99, 82, 33], ⟨16, true, (82503/500000)⟩⟩, ⟨.polynomial 14, [100, 80, 65, 13, 14, 82, 34], ⟨69, true, (36411/250000)⟩⟩]
def state1 : List Endpoint := [⟨69, true, (36411/250000)⟩, ⟨16, true, (82503/500000)⟩, ⟨128, true, (338003/1000000)⟩, ⟨258, true, (317317/1000000)⟩, ⟨27, true, (34603/250000)⟩, ⟨139, true, (4311/31250)⟩, ⟨15, true, (144363/1000000)⟩, ⟨357, true, (147947/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [47, 85, 56, 79, 57, 3, 28], ⟨478, true, (25099/250000)⟩⟩, ⟨.polynomial 16, [75, 108, 99, 88, 104, 84, 45], ⟨256, true, (63479/500000)⟩⟩, ⟨.polynomial 17, [106, 81, 76, 6, 100, 88, 45], ⟨247, true, (157843/1000000)⟩⟩, ⟨.polynomial 18, [50, 73, 51, 10, 52, 15, 25], ⟨178, true, (4611/40000)⟩⟩, ⟨.polynomial 19, [87, 12, 79, 77, 86, 73, 37], ⟨468, true, (161773/1000000)⟩⟩, ⟨.polynomial 20, [3, 13, 80, 75, 8, 74, 38], ⟨568, true, (186911/1000000)⟩⟩, ⟨.polynomial 21, [71, 64, 53, 79, 16, 66, 25], ⟨379, true, (113819/1000000)⟩⟩, ⟨.polynomial 22, [19, 8, 100, 76, 106, 62, 50], ⟨168, true, (171201/1000000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (171201/1000000)⟩, ⟨379, true, (113819/1000000)⟩, ⟨568, true, (186911/1000000)⟩, ⟨468, true, (161773/1000000)⟩, ⟨178, true, (4611/40000)⟩, ⟨247, true, (157843/1000000)⟩, ⟨256, true, (63479/500000)⟩, ⟨478, true, (25099/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [20, 8, 101, 74, 107, 59, 51], ⟨689, true, (31483/200000)⟩⟩, ⟨.polynomial 24, [112, 58, 15, 2, 111, 59, 33], ⟨79, true, (61757/500000)⟩⟩, ⟨.polynomial 25, [113, 57, 22, 0, 109, 60, 46], ⟨379, true, (12757/100000)⟩⟩, ⟨.polynomial 26, [95, 58, 13, 68, 93, 60, 30], ⟨279, true, (164779/1000000)⟩⟩, ⟨.polynomial 27, [109, 59, 72, 101, 108, 60, 30], ⟨17, true, (47629/500000)⟩⟩, ⟨.polynomial 28, [108, 60, 65, 102, 107, 4, 29], ⟨67, true, (103261/1000000)⟩⟩, ⟨.polynomial 29, [18, 108, 93], ⟨25, true, (81103/250000)⟩⟩, ⟨.polynomial 30, [58, 109, 22], ⟨37, false, (6247/10000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (6247/10000)⟩, ⟨25, true, (81103/250000)⟩, ⟨67, true, (103261/1000000)⟩, ⟨17, true, (47629/500000)⟩, ⟨279, true, (164779/1000000)⟩, ⟨379, true, (12757/100000)⟩, ⟨79, true, (61757/500000)⟩, ⟨689, true, (31483/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, false, (6247/10000)⟩, ⟨25, true, (81103/250000)⟩, ⟨67, true, (103261/1000000)⟩, ⟨17, true, (47629/500000)⟩, ⟨279, true, (164779/1000000)⟩, ⟨379, true, (12757/100000)⟩, ⟨168, true, (171201/1000000)⟩, ⟨568, true, (186911/1000000)⟩, ⟨468, true, (161773/1000000)⟩, ⟨178, true, (4611/40000)⟩, ⟨247, true, (157843/1000000)⟩, ⟨256, true, (63479/500000)⟩, ⟨478, true, (25099/250000)⟩, ⟨16, true, (82503/500000)⟩, ⟨27, true, (34603/250000)⟩, ⟨139, true, (4311/31250)⟩, ⟨15, true, (144363/1000000)⟩, ⟨357, true, (147947/1000000)⟩, ⟨138, true, (246107/1000000)⟩, ⟨356, true, (200397/1000000)⟩, ⟨346, true, (38543/250000)⟩, ⟨358, true, (62889/500000)⟩, ⟨126, true, (145821/1000000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨378, false, (43520026389/125000000000)⟩, ⟨139, false, (4724927669/8000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨125, false, (4030756317/5000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨45, false, (567743689663/1000000000000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (371090966097/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (248688806629/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (431249546513/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (432256310337/1000000000000)⟩, ⟨29, true, (51396661523/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 73, 76, 77, 78, 79, 80, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 99, 100, 101, 103, 107, 108, 109, 110, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [86, 13, 65], ⟨13, true, (175503/500000)⟩⟩, ⟨.polynomial 32, [87, 3, 65], ⟨37, true, (289261/1000000)⟩⟩, ⟨.polynomial 33, [85, 5, 60], ⟨14, true, (140629/500000)⟩⟩, ⟨.polynomial 34, [85, 5, 57], ⟨56, true, (289261/1000000)⟩⟩, ⟨.polynomial 35, [82, 79, 24], ⟨234, true, (85043/250000)⟩⟩, ⟨.polynomial 36, [83, 16, 24], ⟨235, true, (84071/200000)⟩⟩, ⟨.polynomial 37, [81, 76, 14], ⟨248, true, (347773/1000000)⟩⟩, ⟨.polynomial 38, [18, 77, 14], ⟨258, true, (406869/1000000)⟩⟩]
def state4 : List Endpoint := [⟨258, true, (406869/1000000)⟩, ⟨248, true, (347773/1000000)⟩, ⟨235, true, (84071/200000)⟩, ⟨234, true, (85043/250000)⟩, ⟨56, true, (289261/1000000)⟩, ⟨14, true, (140629/500000)⟩, ⟨37, true, (289261/1000000)⟩, ⟨13, true, (175503/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [81, 12, 61], ⟨259, true, (350779/1000000)⟩⟩, ⟨.polynomial 40, [31, 79, 15], ⟨128, true, (205011/500000)⟩⟩, ⟨.polynomial 41, [27, 15, 63], ⟨359, true, (368517/1000000)⟩⟩, ⟨.polynomial 42, [69, 23, 20], ⟨148, true, (308671/1000000)⟩⟩, ⟨.polynomial 43, [24, 69, 64], ⟨489, true, (71599/250000)⟩⟩, ⟨.polynomial 44, [12, 13], ⟨17, true, (68331/500000)⟩⟩, ⟨.polynomial 45, [32, 41], ⟨137, true, (40587/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [66, 88, 97, 29, 108, 63], ⟨37, false, (294129/500000)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (294129/500000)⟩, ⟨137, true, (40587/250000)⟩, ⟨17, true, (68331/500000)⟩, ⟨489, true, (71599/250000)⟩, ⟨148, true, (308671/1000000)⟩, ⟨359, true, (368517/1000000)⟩, ⟨128, true, (205011/500000)⟩, ⟨259, true, (350779/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,1, false⟩, [67, 89, 98, 30, 108, 51], ⟨127, false, (109371/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 90, 99, 31, 104, 11], ⟨357, true, (169441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 91, 100, 32, 99, 10], ⟨578, true, (63719/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 89, 98, 110, 16, 95, 7], ⟨146, true, (353523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 39, 16, 106, 100, 35, 75], ⟨169, true, (5401/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 3, 103, 19, 37, 87], ⟨157, true, (4839/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 4, 104, 20, 102, 37, 77], ⟨179, true, (97829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 88, 36, 109, 104, 44, 79], ⟨568, true, (104327/500000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (104327/500000)⟩, ⟨179, true, (97829/1000000)⟩, ⟨157, true, (4839/50000)⟩, ⟨169, true, (5401/50000)⟩, ⟨146, true, (353523/1000000)⟩, ⟨578, true, (63719/500000)⟩, ⟨357, true, (169441/1000000)⟩, ⟨127, false, (109371/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [68, 85, 106, 107, 114, 17, 16], ⟨278, true, (311211/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 83, 11, 108, 116, 100, 47], ⟨267, true, (2497/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 84, 12, 109, 111, 93, 44], ⟨378, true, (13717/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 47, 102, 105, 28, 114, 111], ⟨56, true, (561/1600)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 48, 103, 106, 101, 10, 89], ⟨567, true, (104167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [68, 48, 40, 107, 22, 96, 89], ⟨468, true, (81213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 95, 52, 108, 5, 3, 39], ⟨678, true, (14861/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 89, 103, 41, 22, 90, 86], ⟨579, true, (30119/250000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (30119/250000)⟩, ⟨678, true, (14861/100000)⟩, ⟨468, true, (81213/500000)⟩, ⟨567, true, (104167/1000000)⟩, ⟨56, true, (561/1600)⟩, ⟨378, true, (13717/100000)⟩, ⟨267, true, (2497/25000)⟩, ⟨278, true, (311211/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [68, 2, 102, 107, 108, 22], ⟨126, true, (157847/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 11, 105, 106, 28, 102, 101], ⟨347, true, (211897/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [67, 2, 38, 107, 27, 94, 21], ⟨478, true, (31839/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 93, 20, 1, 24, 94, 90], ⟨579, true, (61251/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 93, 41, 2, 35, 33, 116], ⟨17, true, (2389/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 89, 94, 2, 17, 43, 16], ⟨167, true, (153869/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [62, 47, 19, 16, 125, 37, 123], ⟨37, true, (353521/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 48, 20, 17, 58, 104, 102], ⟨367, true, (109181/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (109181/1000000)⟩, ⟨37, true, (353521/1000000)⟩, ⟨167, true, (153869/1000000)⟩, ⟨17, true, (2389/15625)⟩, ⟨579, true, (61251/500000)⟩, ⟨478, true, (31839/200000)⟩, ⟨347, true, (211897/1000000)⟩, ⟨126, true, (157847/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (109181/1000000)⟩, ⟨37, true, (353521/1000000)⟩, ⟨167, true, (153869/1000000)⟩, ⟨17, true, (2389/15625)⟩, ⟨579, true, (61251/500000)⟩, ⟨478, true, (31839/200000)⟩, ⟨126, true, (157847/1000000)⟩, ⟨678, true, (14861/100000)⟩, ⟨468, true, (81213/500000)⟩, ⟨567, true, (104167/1000000)⟩, ⟨56, true, (561/1600)⟩, ⟨267, true, (2497/25000)⟩, ⟨568, true, (104327/500000)⟩, ⟨179, true, (97829/1000000)⟩, ⟨157, true, (4839/50000)⟩, ⟨578, true, (63719/500000)⟩, ⟨127, false, (109371/200000)⟩, ⟨37, false, (294129/500000)⟩, ⟨235, true, (84071/200000)⟩, ⟨234, true, (85043/250000)⟩, ⟨13, true, (175503/500000)⟩, ⟨25, true, (81103/250000)⟩, ⟨379, true, (12757/100000)⟩, ⟨168, true, (171201/1000000)⟩, ⟨178, true, (4611/40000)⟩, ⟨256, true, (63479/500000)⟩, ⟨139, true, (4311/31250)⟩, ⟨138, true, (246107/1000000)⟩, ⟨346, true, (38543/250000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨139, false, (4724927669/8000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨125, false, (4030756317/5000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (371090966097/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (248688806629/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (432256310337/1000000000000)⟩, ⟨29, true, (51396661523/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 16, 17, 18, 21, 23, 24, 34, 35, 39, 41, 45, 46, 49, 51, 55, 58, 60, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [29, 56, 4, 15, 21, 90, 89], ⟨27, true, (169179/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [30, 57, 5, 16, 68, 28, 27], ⟨137, true, (231933/1000000)⟩⟩, ⟨.polynomial 46, [89, 52], ⟨58, true, (89767/200000)⟩⟩, ⟨.polynomial 47, [23, 53], ⟨18, true, (26449/100000)⟩⟩, ⟨.polynomial 48, [4, 13], ⟨35, true, (360099/500000)⟩⟩, ⟨.polynomial 49, [4, 87, 79], ⟨25, true, (355179/1000000)⟩⟩, ⟨.polynomial 50, [89, 9, 66], ⟨14, true, (21181/62500)⟩⟩, ⟨.polynomial 51, [86, 13, 73], ⟨123, true, (343847/1000000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (343847/1000000)⟩, ⟨14, true, (21181/62500)⟩, ⟨25, true, (355179/1000000)⟩, ⟨35, true, (360099/500000)⟩, ⟨18, true, (26449/100000)⟩, ⟨58, true, (89767/200000)⟩, ⟨137, true, (231933/1000000)⟩, ⟨27, true, (169179/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [87, 19, 8], ⟨237, true, (302061/1000000)⟩⟩, ⟨.polynomial 53, [85, 80, 17], ⟨248, true, (174213/500000)⟩⟩, ⟨.polynomial 54, [35, 81, 22], ⟨258, true, (107153/250000)⟩⟩, ⟨.polynomial 55, [17, 82, 34], ⟨128, true, (13189/31250)⟩⟩, ⟨.polynomial 56, [23, 83, 19], ⟨278, true, (34149/100000)⟩⟩, ⟨.polynomial 57, [73, 18, 37], ⟨148, true, (36747/100000)⟩⟩, ⟨.polynomial 58, [19, 73, 70], ⟨489, true, (69039/200000)⟩⟩, ⟨.polynomial 59, [29, 24, 17], ⟨156, true, (5544/15625)⟩⟩]
def state10 : List Endpoint := [⟨156, true, (5544/15625)⟩, ⟨489, true, (69039/200000)⟩, ⟨148, true, (36747/100000)⟩, ⟨278, true, (34149/100000)⟩, ⟨128, true, (13189/31250)⟩, ⟨258, true, (107153/250000)⟩, ⟨248, true, (174213/500000)⟩, ⟨237, true, (302061/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 1, [108, 6, 106, 93, 53], ⟨24, true, (123829/500000)⟩⟩, ⟨.polynomial 2, [94, 88, 93, 5, 58], ⟨126, true, (159707/1000000)⟩⟩, ⟨.polynomial 3, [13, 86, 103, 88, 71], ⟨358, true, (128781/1000000)⟩⟩, ⟨.polynomial 6, [14, 85, 105, 86, 70], ⟨356, true, (204339/1000000)⟩⟩, ⟨.polynomial 7, [40, 1, 105, 87, 72], ⟨138, true, (257787/1000000)⟩⟩, ⟨.polynomial 8, [16, 95, 103, 39, 76], ⟨357, true, (10839/62500)⟩⟩, ⟨.polynomial 9, [42, 79, 103, 89, 55], ⟨15, true, (77851/500000)⟩⟩, ⟨.polynomial 9, [43, 80, 104, 90, 70], ⟨139, true, (148787/1000000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (148787/1000000)⟩, ⟨15, true, (77851/500000)⟩, ⟨357, true, (10839/62500)⟩, ⟨138, true, (257787/1000000)⟩, ⟨356, true, (204339/1000000)⟩, ⟨358, true, (128781/1000000)⟩, ⟨126, true, (159707/1000000)⟩, ⟨24, true, (123829/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [20, 81, 105, 82, 71], ⟨189, true, (19127/200000)⟩⟩, ⟨.polynomial 61, [92, 85, 23, 89, 61], ⟨157, true, (103411/1000000)⟩⟩, ⟨.polynomial 62, [104, 106, 88, 117, 16, 36, 65], ⟨46, true, (95471/500000)⟩⟩, ⟨.polynomial 13, [47, 103, 93, 10, 113, 104, 72], ⟨16, true, (176677/1000000)⟩⟩, ⟨.polynomial 63, [84, 103, 3, 102, 41, 17, 66], ⟨178, true, (125773/1000000)⟩⟩, ⟨.polynomial 16, [99, 120, 113, 108, 24, 105, 82], ⟨256, true, (129961/1000000)⟩⟩, ⟨.polynomial 17, [118, 104, 100, 29, 114, 21, 82], ⟨247, true, (170051/1000000)⟩⟩, ⟨.polynomial 64, [25, 29, 105, 51, 113, 23, 65], ⟨27, true, (84907/500000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (84907/500000)⟩, ⟨247, true, (170051/1000000)⟩, ⟨256, true, (129961/1000000)⟩, ⟨178, true, (125773/1000000)⟩, ⟨16, true, (176677/1000000)⟩, ⟨46, true, (95471/500000)⟩, ⟨157, true, (103411/1000000)⟩, ⟨189, true, (19127/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [108, 11, 103, 101, 22, 98, 75], ⟨468, true, (86757/500000)⟩⟩, ⟨.polynomial 65, [107, 19, 20, 97, 22, 93, 75], ⟨578, true, (27263/200000)⟩⟩, ⟨.polynomial 22, [15, 6, 31, 100, 119, 18, 86], ⟨168, true, (94431/500000)⟩⟩, ⟨.polynomial 24, [30, 48, 12, 57, 55, 39, 69], ⟨79, true, (154009/1000000)⟩⟩, ⟨.polynomial 25, [31, 92, 17, 0, 121, 40, 82], ⟨379, true, (18197/125000)⟩⟩, ⟨.polynomial 26, [114, 93, 25, 96, 27, 50, 69], ⟨279, true, (37561/200000)⟩⟩, ⟨.polynomial 29, [6, 120, 112], ⟨25, true, (177907/500000)⟩⟩, ⟨.polynomial 66, [125, 12, 67], ⟨34, true, (219057/500000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (219057/500000)⟩, ⟨25, true, (177907/500000)⟩, ⟨279, true, (37561/200000)⟩, ⟨379, true, (18197/125000)⟩, ⟨79, true, (154009/1000000)⟩, ⟨168, true, (94431/500000)⟩, ⟨578, true, (27263/200000)⟩, ⟨468, true, (86757/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (219057/500000)⟩, ⟨25, true, (177907/500000)⟩, ⟨279, true, (37561/200000)⟩, ⟨379, true, (18197/125000)⟩, ⟨168, true, (94431/500000)⟩, ⟨578, true, (27263/200000)⟩, ⟨468, true, (86757/500000)⟩, ⟨27, true, (84907/500000)⟩, ⟨247, true, (170051/1000000)⟩, ⟨256, true, (129961/1000000)⟩, ⟨178, true, (125773/1000000)⟩, ⟨16, true, (176677/1000000)⟩, ⟨46, true, (95471/500000)⟩, ⟨157, true, (103411/1000000)⟩, ⟨139, true, (148787/1000000)⟩, ⟨357, true, (10839/62500)⟩, ⟨138, true, (257787/1000000)⟩, ⟨356, true, (204339/1000000)⟩, ⟨358, true, (128781/1000000)⟩, ⟨126, true, (159707/1000000)⟩, ⟨489, true, (69039/200000)⟩, ⟨278, true, (34149/100000)⟩, ⟨14, true, (21181/62500)⟩, ⟨35, true, (360099/500000)⟩, ⟨58, true, (89767/200000)⟩, ⟨137, true, (231933/1000000)⟩, ⟨37, true, (353521/1000000)⟩, ⟨579, true, (61251/500000)⟩, ⟨478, true, (31839/200000)⟩, ⟨56, true, (561/1600)⟩, ⟨127, false, (109371/200000)⟩, ⟨37, false, (294129/500000)⟩, ⟨234, true, (85043/250000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨125, false, (4030756317/5000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (371090966097/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (248688806629/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (51396661523/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 25, 27, 33, 35, 37, 38, 41, 44, 45, 50, 56, 57, 59, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [89, 11, 69], ⟨13, true, (362677/1000000)⟩⟩, ⟨.polynomial 36, [83, 10, 18], ⟨235, true, (4273/10000)⟩⟩, ⟨.polynomial 37, [81, 76, 8], ⟨248, true, (179757/500000)⟩⟩, ⟨.polynomial 39, [80, 5, 30], ⟨259, true, (403307/1000000)⟩⟩, ⟨.polynomial 40, [23, 78, 8], ⟨128, true, (441569/1000000)⟩⟩, ⟨.polynomial 41, [20, 8, 32], ⟨359, true, (220751/500000)⟩⟩, ⟨.polynomial 42, [69, 34, 16], ⟨148, true, (23623/62500)⟩⟩, ⟨.polynomial 67, [3, 65], ⟨59, true, (162179/1000000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (162179/1000000)⟩, ⟨148, true, (23623/62500)⟩, ⟨359, true, (220751/500000)⟩, ⟨128, true, (441569/1000000)⟩, ⟨259, true, (403307/1000000)⟩, ⟨248, true, (179757/500000)⟩, ⟨235, true, (4273/10000)⟩, ⟨13, true, (362677/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [7, 39], ⟨17, true, (77063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 86, 94, 16, 32, 7], ⟨357, true, (2181/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 84, 93, 102, 32, 90, 3], ⟨146, true, (8037/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 28, 40, 100, 95, 25, 71], ⟨169, true, (28899/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 2, 97, 38, 96, 26, 72], ⟨179, true, (98993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [67, 82, 24, 102, 13, 85], ⟨346, true, (77527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 83, 25, 103, 38, 32, 75], ⟨568, true, (213399/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [66, 78, 6, 101, 107, 94, 34], ⟨267, true, (12711/125000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (12711/125000)⟩, ⟨568, true, (213399/1000000)⟩, ⟨346, true, (77527/500000)⟩, ⟨179, true, (98993/1000000)⟩, ⟨169, true, (28899/250000)⟩, ⟨146, true, (8037/20000)⟩, ⟨357, true, (2181/12500)⟩, ⟨17, true, (77063/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [67, 79, 7, 102, 104, 87, 32], ⟨378, true, (138691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 3, 96, 99, 18, 40, 104], ⟨56, true, (90541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 4, 97, 100, 95, 8, 84], ⟨567, true, (104903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [65, 88, 38, 101, 40, 2, 29], ⟨678, true, (160213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 83, 96, 28, 16, 84, 80], ⟨579, true, (63037/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [65, 27, 95, 100, 101, 16], ⟨126, true, (6509/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 35, 98, 99, 54, 95, 94], ⟨347, true, (21359/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [64, 2, 25, 100, 20, 88, 43], ⟨478, true, (170583/1000000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (170583/1000000)⟩, ⟨347, true, (21359/100000)⟩, ⟨126, true, (6509/40000)⟩, ⟨579, true, (63037/500000)⟩, ⟨678, true, (160213/1000000)⟩, ⟨567, true, (104903/1000000)⟩, ⟨56, true, (90541/250000)⟩, ⟨378, true, (138691/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 87, 49, 1, 18, 88, 84], ⟨579, true, (130317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 87, 28, 2, 24, 47, 109], ⟨17, true, (42237/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [61, 85, 88, 2, 15, 30, 14], ⟨167, true, (42249/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [61, 37, 32, 40, 50, 26, 115], ⟨37, true, (366437/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 38, 33, 41, 45, 97, 96], ⟨367, true, (111303/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [62, 88, 4, 34, 30, 120, 119], ⟨27, true, (8797/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 89, 5, 35, 100, 46, 44], ⟨137, true, (121343/500000)⟩⟩, ⟨.polynomial 46, [54, 84], ⟨58, true, (232889/500000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (232889/500000)⟩, ⟨137, true, (121343/500000)⟩, ⟨27, true, (8797/50000)⟩, ⟨367, true, (111303/1000000)⟩, ⟨37, true, (366437/1000000)⟩, ⟨167, true, (42249/250000)⟩, ⟨17, true, (42237/250000)⟩, ⟨579, true, (130317/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨58, true, (232889/500000)⟩, ⟨137, true, (121343/500000)⟩, ⟨27, true, (8797/50000)⟩, ⟨367, true, (111303/1000000)⟩, ⟨37, true, (366437/1000000)⟩, ⟨167, true, (42249/250000)⟩, ⟨17, true, (42237/250000)⟩, ⟨579, true, (130317/1000000)⟩, ⟨478, true, (170583/1000000)⟩, ⟨126, true, (6509/40000)⟩, ⟨678, true, (160213/1000000)⟩, ⟨567, true, (104903/1000000)⟩, ⟨56, true, (90541/250000)⟩, ⟨267, true, (12711/125000)⟩, ⟨568, true, (213399/1000000)⟩, ⟨346, true, (77527/500000)⟩, ⟨179, true, (98993/1000000)⟩, ⟨59, true, (162179/1000000)⟩, ⟨248, true, (179757/500000)⟩, ⟨235, true, (4273/10000)⟩, ⟨13, true, (362677/1000000)⟩, ⟨379, true, (18197/125000)⟩, ⟨168, true, (94431/500000)⟩, ⟨256, true, (129961/1000000)⟩, ⟨178, true, (125773/1000000)⟩, ⟨46, true, (95471/500000)⟩, ⟨157, true, (103411/1000000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨125, false, (4030756317/5000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (248688806629/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 24, 29, 30, 31, 35, 36, 41, 42, 44, 45, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [3, 11], ⟨35, true, (45191/62500)⟩⟩, ⟨.polynomial 49, [3, 80, 72], ⟨25, true, (18097/50000)⟩⟩, ⟨.polynomial 68, [85, 27, 17], ⟨34, true, (109749/250000)⟩⟩, ⟨.polynomial 50, [83, 9, 60], ⟨14, true, (88737/250000)⟩⟩, ⟨.polynomial 51, [80, 13, 67], ⟨123, true, (13949/40000)⟩⟩, ⟨.polynomial 54, [28, 73, 19], ⟨258, true, (10909/25000)⟩⟩, ⟨.polynomial 55, [15, 74, 28], ⟨128, true, (444587/1000000)⟩⟩, ⟨.polynomial 56, [20, 75, 17], ⟨278, true, (354901/1000000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (354901/1000000)⟩, ⟨128, true, (444587/1000000)⟩, ⟨258, true, (10909/25000)⟩, ⟨123, true, (13949/40000)⟩, ⟨14, true, (88737/250000)⟩, ⟨34, true, (109749/250000)⟩, ⟨25, true, (18097/50000)⟩, ⟨35, true, (45191/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [65, 16, 32], ⟨148, true, (97339/250000)⟩⟩, ⟨.polynomial 58, [17, 65, 63], ⟨489, true, (356583/1000000)⟩⟩, ⟨.polynomial 59, [36, 21, 15], ⟨156, true, (37731/100000)⟩⟩, ⟨.polynomial 69, [10, 89, 31, 28, 58], ⟨15, true, (79229/500000)⟩⟩, ⟨.polynomial 1, [98, 30, 96, 86, 47], ⟨24, true, (248917/1000000)⟩⟩, ⟨.polynomial 2, [87, 81, 86, 6, 52], ⟨126, true, (20399/125000)⟩⟩, ⟨.polynomial 3, [13, 79, 96, 81, 65], ⟨358, true, (129109/1000000)⟩⟩, ⟨.polynomial 4, [12, 78, 98, 81, 64], ⟨346, true, (77593/500000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (77593/500000)⟩, ⟨358, true, (129109/1000000)⟩, ⟨126, true, (20399/125000)⟩, ⟨24, true, (248917/1000000)⟩, ⟨15, true, (79229/500000)⟩, ⟨156, true, (37731/100000)⟩, ⟨489, true, (356583/1000000)⟩, ⟨148, true, (97339/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [15, 79, 99, 80, 65], ⟨356, true, (204769/1000000)⟩⟩, ⟨.polynomial 7, [37, 2, 99, 81, 67], ⟨138, true, (12983/50000)⟩⟩, ⟨.polynomial 8, [17, 89, 97, 37, 71], ⟨357, true, (34983/200000)⟩⟩, ⟨.polynomial 9, [39, 74, 97, 83, 64], ⟨139, true, (150543/1000000)⟩⟩, ⟨.polynomial 70, [13, 36, 89, 44, 47], ⟨189, true, (101869/1000000)⟩⟩, ⟨.polynomial 61, [85, 78, 22, 82, 55], ⟨157, true, (105039/1000000)⟩⟩, ⟨.polynomial 62, [97, 99, 81, 107, 40, 34, 59], ⟨46, true, (201227/1000000)⟩⟩, ⟨.polynomial 13, [43, 96, 86, 10, 106, 97, 66], ⟨16, true, (89283/500000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (89283/500000)⟩, ⟨46, true, (201227/1000000)⟩, ⟨157, true, (105039/1000000)⟩, ⟨189, true, (101869/1000000)⟩, ⟨139, true, (150543/1000000)⟩, ⟨357, true, (34983/200000)⟩, ⟨138, true, (12983/50000)⟩, ⟨356, true, (204769/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [78, 96, 3, 95, 40, 18, 60], ⟨178, true, (128283/1000000)⟩⟩, ⟨.polynomial 16, [92, 110, 106, 101, 24, 98, 76], ⟨256, true, (130289/1000000)⟩⟩, ⟨.polynomial 64, [24, 27, 97, 46, 105, 21, 58], ⟨27, true, (177899/1000000)⟩⟩, ⟨.polynomial 19, [100, 9, 95, 93, 45, 90, 68], ⟨468, true, (175391/1000000)⟩⟩, ⟨.polynomial 65, [99, 19, 20, 89, 22, 85, 68], ⟨578, true, (28299/200000)⟩⟩, ⟨.polynomial 22, [14, 5, 29, 92, 111, 18, 79], ⟨168, true, (4957/25000)⟩⟩, ⟨.polynomial 24, [29, 46, 18, 51, 50, 37, 62], ⟨79, true, (163933/1000000)⟩⟩, ⟨.polynomial 25, [30, 85, 16, 0, 113, 38, 75], ⟨379, true, (75061/500000)⟩⟩]
def state21 : List Endpoint := [⟨379, true, (75061/500000)⟩, ⟨79, true, (163933/1000000)⟩, ⟨168, true, (4957/25000)⟩, ⟨578, true, (28299/200000)⟩, ⟨468, true, (175391/1000000)⟩, ⟨27, true, (177899/1000000)⟩, ⟨256, true, (130289/1000000)⟩, ⟨178, true, (128283/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [106, 86, 25, 88, 50, 48, 63], ⟨279, true, (193/1000)⟩⟩, ⟨.polynomial 29, [6, 112, 104], ⟨25, true, (363899/1000000)⟩⟩, ⟨.polynomial 66, [117, 11, 18], ⟨34, true, (449413/1000000)⟩⟩, ⟨.polynomial 31, [118, 11, 98], ⟨13, true, (182283/500000)⟩⟩, ⟨.polynomial 35, [112, 109, 20], ⟨234, true, (170593/500000)⟩⟩, ⟨.polynomial 36, [113, 11, 20], ⟨235, true, (214029/500000)⟩⟩, ⟨.polynomial 37, [111, 106, 10], ⟨248, true, (361391/1000000)⟩⟩, ⟨.polynomial 39, [110, 6, 46], ⟨259, true, (416317/1000000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (416317/1000000)⟩, ⟨248, true, (361391/1000000)⟩, ⟨235, true, (214029/500000)⟩, ⟨234, true, (170593/500000)⟩, ⟨13, true, (182283/500000)⟩, ⟨34, true, (449413/1000000)⟩, ⟨25, true, (363899/1000000)⟩, ⟨279, true, (193/1000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨259, true, (416317/1000000)⟩, ⟨248, true, (361391/1000000)⟩, ⟨235, true, (214029/500000)⟩, ⟨234, true, (170593/500000)⟩, ⟨13, true, (182283/500000)⟩, ⟨34, true, (449413/1000000)⟩, ⟨25, true, (363899/1000000)⟩, ⟨279, true, (193/1000)⟩, ⟨379, true, (75061/500000)⟩, ⟨168, true, (4957/25000)⟩, ⟨578, true, (28299/200000)⟩, ⟨468, true, (175391/1000000)⟩, ⟨27, true, (177899/1000000)⟩, ⟨256, true, (130289/1000000)⟩, ⟨178, true, (128283/1000000)⟩, ⟨16, true, (89283/500000)⟩, ⟨46, true, (201227/1000000)⟩, ⟨157, true, (105039/1000000)⟩, ⟨139, true, (150543/1000000)⟩, ⟨357, true, (34983/200000)⟩, ⟨138, true, (12983/50000)⟩, ⟨356, true, (204769/1000000)⟩, ⟨358, true, (129109/1000000)⟩, ⟨126, true, (20399/125000)⟩, ⟨489, true, (356583/1000000)⟩, ⟨278, true, (354901/1000000)⟩, ⟨14, true, (88737/250000)⟩, ⟨35, true, (45191/62500)⟩, ⟨58, true, (232889/500000)⟩, ⟨137, true, (121343/500000)⟩, ⟨37, true, (366437/1000000)⟩, ⟨17, true, (42237/250000)⟩, ⟨579, true, (130317/1000000)⟩, ⟨478, true, (170583/1000000)⟩, ⟨56, true, (90541/250000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨125, false, (4030756317/5000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (248688806629/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 30, 32, 36, 39, 40, 41, 44, 46, 47, 48, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [23, 76, 9], ⟨128, true, (56809/125000)⟩⟩, ⟨.polynomial 41, [20, 9, 33], ⟨359, true, (227677/500000)⟩⟩, ⟨.polynomial 42, [67, 35, 16], ⟨148, true, (195933/500000)⟩⟩, ⟨.polynomial 71, [20, 13, 17], ⟨158, true, (374817/1000000)⟩⟩, ⟨.polynomial 67, [4, 65], ⟨59, true, (16741/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 84, 92, 17, 32, 7], ⟨357, true, (17503/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 82, 91, 99, 32, 88, 3], ⟨146, true, (51777/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 28, 41, 98, 93, 25, 70], ⟨169, true, (58537/500000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (58537/500000)⟩, ⟨146, true, (51777/125000)⟩, ⟨357, true, (17503/100000)⟩, ⟨59, true, (16741/100000)⟩, ⟨158, true, (374817/1000000)⟩, ⟨148, true, (195933/500000)⟩, ⟨359, true, (227677/500000)⟩, ⟨128, true, (56809/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 95, 38, 94, 26, 71], ⟨179, true, (49591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [66, 80, 24, 100, 14, 83], ⟨346, true, (78377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 81, 25, 101, 38, 32, 6], ⟨568, true, (216739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 76, 42, 99, 104, 92, 34], ⟨267, true, (51071/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 77, 43, 100, 102, 85, 32], ⟨378, true, (27787/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 3, 94, 97, 19, 40, 102], ⟨56, true, (364777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 4, 95, 98, 93, 8, 82], ⟨567, true, (104983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 86, 38, 99, 40, 2, 29], ⟨678, true, (40949/250000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (40949/250000)⟩, ⟨567, true, (104983/1000000)⟩, ⟨56, true, (364777/1000000)⟩, ⟨378, true, (27787/200000)⟩, ⟨267, true, (51071/500000)⟩, ⟨568, true, (216739/1000000)⟩, ⟨346, true, (78377/500000)⟩, ⟨179, true, (49591/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 27, 92, 97, 98, 15], ⟨126, true, (164721/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 34, 95, 96, 20, 92, 91], ⟨347, true, (107069/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [62, 50, 25, 97, 19, 85, 42], ⟨478, true, (86947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 84, 48, 1, 17, 85, 82], ⟨579, true, (659/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 84, 28, 2, 24, 46, 106], ⟨17, true, (2712/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 83, 85, 2, 14, 30, 13], ⟨167, true, (17327/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 36, 32, 39, 49, 26, 112], ⟨37, true, (369279/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 37, 33, 40, 44, 94, 93], ⟨367, true, (5587/50000)⟩⟩]
def state25 : List Endpoint := [⟨367, true, (5587/50000)⟩, ⟨37, true, (369279/1000000)⟩, ⟨167, true, (17327/100000)⟩, ⟨17, true, (2712/15625)⟩, ⟨579, true, (659/5000)⟩, ⟨478, true, (86947/500000)⟩, ⟨347, true, (107069/500000)⟩, ⟨126, true, (164721/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨367, true, (5587/50000)⟩, ⟨37, true, (369279/1000000)⟩, ⟨167, true, (17327/100000)⟩, ⟨17, true, (2712/15625)⟩, ⟨579, true, (659/5000)⟩, ⟨478, true, (86947/500000)⟩, ⟨126, true, (164721/1000000)⟩, ⟨678, true, (40949/250000)⟩, ⟨567, true, (104983/1000000)⟩, ⟨56, true, (364777/1000000)⟩, ⟨267, true, (51071/500000)⟩, ⟨568, true, (216739/1000000)⟩, ⟨346, true, (78377/500000)⟩, ⟨179, true, (49591/500000)⟩, ⟨59, true, (16741/100000)⟩, ⟨248, true, (361391/1000000)⟩, ⟨235, true, (214029/500000)⟩, ⟨13, true, (182283/500000)⟩, ⟨25, true, (363899/1000000)⟩, ⟨379, true, (75061/500000)⟩, ⟨168, true, (4957/25000)⟩, ⟨578, true, (28299/200000)⟩, ⟨256, true, (130289/1000000)⟩, ⟨178, true, (128283/1000000)⟩, ⟨46, true, (201227/1000000)⟩, ⟨157, true, (105039/1000000)⟩, ⟨139, true, (150543/1000000)⟩, ⟨138, true, (12983/50000)⟩, ⟨35, true, (45191/62500)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 19, 25, 26, 28, 30, 32, 33, 34, 37, 38, 40, 41, 42, 44, 51, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [30, 55, 4, 21, 65, 27, 26], ⟨137, true, (244463/1000000)⟩⟩, ⟨.polynomial 46, [29, 50], ⟨58, true, (467627/1000000)⟩⟩, ⟨.polynomial 48, [2, 10], ⟨35, true, (723573/1000000)⟩⟩, ⟨.polynomial 68, [86, 27, 15], ⟨34, true, (450981/1000000)⟩⟩, ⟨.polynomial 50, [84, 7, 62], ⟨14, true, (22473/62500)⟩⟩, ⟨.polynomial 51, [81, 11, 69], ⟨123, true, (350721/1000000)⟩⟩, ⟨.polynomial 54, [28, 75, 17], ⟨258, true, (110007/250000)⟩⟩, ⟨.polynomial 55, [13, 76, 27], ⟨128, true, (456001/1000000)⟩⟩]
def state26 : List Endpoint := [⟨128, true, (456001/1000000)⟩, ⟨258, true, (110007/250000)⟩, ⟨123, true, (350721/1000000)⟩, ⟨14, true, (22473/62500)⟩, ⟨34, true, (450981/1000000)⟩, ⟨35, true, (723573/1000000)⟩, ⟨58, true, (467627/1000000)⟩, ⟨137, true, (244463/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [18, 77, 15], ⟨278, true, (179469/500000)⟩⟩, ⟨.polynomial 57, [67, 14, 32], ⟨148, true, (395177/1000000)⟩⟩, ⟨.polynomial 58, [15, 67, 65], ⟨489, true, (179947/500000)⟩⟩, ⟨.polynomial 59, [36, 19, 13], ⟨156, true, (95823/250000)⟩⟩, ⟨.polynomial 69, [9, 90, 29, 26, 60], ⟨15, true, (1613/10000)⟩⟩, ⟨.polynomial 1, [99, 28, 97, 87, 50], ⟨24, true, (24913/100000)⟩⟩, ⟨.polynomial 2, [88, 83, 87, 6, 54], ⟨126, true, (164957/1000000)⟩⟩, ⟨.polynomial 3, [12, 81, 97, 83, 67], ⟨358, true, (8073/62500)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (8073/62500)⟩, ⟨126, true, (164957/1000000)⟩, ⟨24, true, (24913/100000)⟩, ⟨15, true, (1613/10000)⟩, ⟨156, true, (95823/250000)⟩, ⟨489, true, (179947/500000)⟩, ⟨148, true, (395177/1000000)⟩, ⟨278, true, (179469/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [12, 80, 99, 83, 66], ⟨346, true, (15699/100000)⟩⟩, ⟨.polynomial 6, [14, 81, 100, 82, 67], ⟨356, true, (204847/1000000)⟩⟩, ⟨.polynomial 7, [35, 2, 100, 83, 69], ⟨138, true, (259967/1000000)⟩⟩, ⟨.polynomial 8, [16, 90, 98, 35, 73], ⟨357, true, (175109/1000000)⟩⟩, ⟨.polynomial 9, [37, 76, 98, 85, 66], ⟨139, true, (150827/1000000)⟩⟩, ⟨.polynomial 70, [13, 34, 91, 44, 50], ⟨189, true, (2613/25000)⟩⟩, ⟨.polynomial 61, [87, 80, 21, 84, 58], ⟨157, true, (26327/250000)⟩⟩, ⟨.polynomial 62, [98, 100, 83, 108, 38, 32, 62], ⟨46, true, (101653/500000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (101653/500000)⟩, ⟨157, true, (26327/250000)⟩, ⟨189, true, (2613/25000)⟩, ⟨139, true, (150827/1000000)⟩, ⟨357, true, (175109/1000000)⟩, ⟨138, true, (259967/1000000)⟩, ⟨356, true, (204847/1000000)⟩, ⟨346, true, (15699/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [41, 97, 88, 10, 107, 98, 68], ⟨16, true, (178873/1000000)⟩⟩, ⟨.polynomial 63, [80, 97, 3, 96, 38, 18, 63], ⟨178, true, (5169/40000)⟩⟩, ⟨.polynomial 16, [94, 111, 107, 102, 23, 99, 78], ⟨256, true, (32587/250000)⟩⟩, ⟨.polynomial 64, [45, 26, 98, 44, 106, 21, 61], ⟨27, true, (179613/1000000)⟩⟩, ⟨.polynomial 19, [101, 9, 97, 95, 43, 92, 70], ⟨468, true, (175707/1000000)⟩⟩, ⟨.polynomial 65, [100, 19, 20, 91, 22, 87, 70], ⟨578, true, (28623/200000)⟩⟩, ⟨.polynomial 22, [14, 5, 28, 94, 112, 18, 81], ⟨168, true, (40093/200000)⟩⟩, ⟨.polynomial 24, [28, 44, 18, 50, 48, 35, 65], ⟨79, true, (10399/62500)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (10399/62500)⟩, ⟨168, true, (40093/200000)⟩, ⟨578, true, (28623/200000)⟩, ⟨468, true, (175707/1000000)⟩, ⟨27, true, (179613/1000000)⟩, ⟨256, true, (32587/250000)⟩, ⟨178, true, (5169/40000)⟩, ⟨16, true, (178873/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [29, 87, 16, 0, 114, 36, 77], ⟨379, true, (15107/100000)⟩⟩, ⟨.polynomial 26, [107, 88, 25, 90, 48, 46, 66], ⟨279, true, (194899/1000000)⟩⟩, ⟨.polynomial 29, [6, 113, 105], ⟨25, true, (365613/1000000)⟩⟩, ⟨.polynomial 66, [118, 11, 18], ⟨34, true, (28331/62500)⟩⟩, ⟨.polynomial 31, [119, 11, 100], ⟨13, true, (364873/1000000)⟩⟩, ⟨.polynomial 35, [113, 110, 20], ⟨234, true, (34299/100000)⟩⟩, ⟨.polynomial 36, [114, 11, 20], ⟨235, true, (85639/200000)⟩⟩, ⟨.polynomial 37, [112, 108, 10], ⟨248, true, (361707/1000000)⟩⟩]
def state30 : List Endpoint := [⟨248, true, (361707/1000000)⟩, ⟨235, true, (85639/200000)⟩, ⟨234, true, (34299/100000)⟩, ⟨13, true, (364873/1000000)⟩, ⟨34, true, (28331/62500)⟩, ⟨25, true, (365613/1000000)⟩, ⟨279, true, (194899/1000000)⟩, ⟨379, true, (15107/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨248, true, (361707/1000000)⟩, ⟨235, true, (85639/200000)⟩, ⟨234, true, (34299/100000)⟩, ⟨13, true, (364873/1000000)⟩, ⟨34, true, (28331/62500)⟩, ⟨25, true, (365613/1000000)⟩, ⟨279, true, (194899/1000000)⟩, ⟨379, true, (15107/100000)⟩, ⟨168, true, (40093/200000)⟩, ⟨578, true, (28623/200000)⟩, ⟨27, true, (179613/1000000)⟩, ⟨256, true, (32587/250000)⟩, ⟨178, true, (5169/40000)⟩, ⟨16, true, (178873/1000000)⟩, ⟨46, true, (101653/500000)⟩, ⟨157, true, (26327/250000)⟩, ⟨139, true, (150827/1000000)⟩, ⟨357, true, (175109/1000000)⟩, ⟨138, true, (259967/1000000)⟩, ⟨356, true, (204847/1000000)⟩, ⟨358, true, (8073/62500)⟩, ⟨126, true, (164957/1000000)⟩, ⟨489, true, (179947/500000)⟩, ⟨278, true, (179469/500000)⟩, ⟨14, true, (22473/62500)⟩, ⟨35, true, (723573/1000000)⟩, ⟨58, true, (467627/1000000)⟩, ⟨137, true, (244463/1000000)⟩, ⟨37, true, (369279/1000000)⟩, ⟨17, true, (2712/15625)⟩, ⟨579, true, (659/5000)⟩, ⟨478, true, (86947/500000)⟩, ⟨56, true, (364777/1000000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 29, 31, 35, 37, 38, 39, 41, 43, 44, 45, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 39, [75, 6, 30], ⟨259, true, (419699/1000000)⟩⟩, ⟨.polynomial 40, [22, 74, 9], ⟨128, true, (229211/500000)⟩⟩, ⟨.polynomial 41, [19, 9, 32], ⟨359, true, (457979/1000000)⟩⟩, ⟨.polynomial 42, [65, 34, 15], ⟨148, true, (396119/1000000)⟩⟩, ⟨.polynomial 71, [19, 13, 16], ⟨158, true, (23603/62500)⟩⟩, ⟨.polynomial 67, [4, 63], ⟨59, true, (16877/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [64, 81, 89, 16, 10, 8, 78], ⟨347, true, (214573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 82, 90, 17, 32, 8], ⟨357, true, (17513/100000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (17513/100000)⟩, ⟨347, true, (214573/1000000)⟩, ⟨59, true, (16877/100000)⟩, ⟨158, true, (23603/62500)⟩, ⟨148, true, (396119/1000000)⟩, ⟨359, true, (457979/1000000)⟩, ⟨128, true, (229211/500000)⟩, ⟨259, true, (419699/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 81, 89, 97, 32, 86, 4], ⟨146, true, (208913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 28, 41, 96, 91, 25, 69], ⟨169, true, (117367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 2, 93, 38, 92, 26, 70], ⟨179, true, (24803/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [65, 79, 24, 98, 15, 82], ⟨346, true, (78669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 80, 25, 99, 38, 32, 7], ⟨568, true, (54371/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 75, 42, 97, 102, 90, 34], ⟨267, true, (25593/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [65, 76, 43, 98, 100, 84, 32], ⟨378, true, (5559/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 3, 92, 95, 20, 40, 100], ⟨56, true, (182677/500000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (182677/500000)⟩, ⟨378, true, (5559/40000)⟩, ⟨267, true, (25593/250000)⟩, ⟨568, true, (54371/250000)⟩, ⟨346, true, (78669/500000)⟩, ⟨179, true, (24803/250000)⟩, ⟨169, true, (117367/1000000)⟩, ⟨146, true, (208913/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 4, 93, 96, 91, 8, 81], ⟨567, true, (52499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [63, 85, 38, 97, 17, 87, 13], ⟨468, true, (87891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 86, 39, 98, 41, 3, 30], ⟨678, true, (164983/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 1, 92, 96, 97, 17], ⟨126, true, (41333/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [62, 50, 26, 95, 20, 84, 42], ⟨478, true, (17491/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 83, 48, 14, 18, 84, 81], ⟨579, true, (132081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 83, 29, 15, 25, 46, 104], ⟨17, true, (2731/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 82, 84, 2, 14, 31, 13], ⟨167, true, (174337/1000000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (174337/1000000)⟩, ⟨17, true, (2731/15625)⟩, ⟨579, true, (132081/1000000)⟩, ⟨478, true, (17491/100000)⟩, ⟨126, true, (41333/250000)⟩, ⟨678, true, (164983/1000000)⟩, ⟨468, true, (87891/500000)⟩, ⟨567, true, (52499/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 36, 33, 39, 49, 27, 110], ⟨37, true, (46269/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 37, 34, 40, 44, 93, 92], ⟨367, true, (111891/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 85, 4, 35, 95, 44, 42], ⟨137, true, (244759/1000000)⟩⟩, ⟨.polynomial 46, [52, 80], ⟨58, true, (467961/1000000)⟩⟩, ⟨.polynomial 48, [2, 11], ⟨35, true, (723739/1000000)⟩⟩, ⟨.polynomial 68, [116, 43, 17], ⟨34, true, (113411/250000)⟩⟩, ⟨.polynomial 50, [114, 7, 92], ⟨14, true, (22549/62500)⟩⟩, ⟨.polynomial 51, [111, 11, 99], ⟨123, true, (87833/250000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (87833/250000)⟩, ⟨14, true, (22549/62500)⟩, ⟨34, true, (113411/250000)⟩, ⟨35, true, (723739/1000000)⟩, ⟨58, true, (467961/1000000)⟩, ⟨137, true, (244759/1000000)⟩, ⟨367, true, (111891/1000000)⟩, ⟨37, true, (46269/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨123, true, (87833/250000)⟩, ⟨14, true, (22549/62500)⟩, ⟨34, true, (113411/250000)⟩, ⟨35, true, (723739/1000000)⟩, ⟨58, true, (467961/1000000)⟩, ⟨137, true, (244759/1000000)⟩, ⟨37, true, (46269/125000)⟩, ⟨167, true, (174337/1000000)⟩, ⟨17, true, (2731/15625)⟩, ⟨579, true, (132081/1000000)⟩, ⟨478, true, (17491/100000)⟩, ⟨126, true, (41333/250000)⟩, ⟨678, true, (164983/1000000)⟩, ⟨468, true, (87891/500000)⟩, ⟨567, true, (52499/500000)⟩, ⟨56, true, (182677/500000)⟩, ⟨267, true, (25593/250000)⟩, ⟨568, true, (54371/250000)⟩, ⟨179, true, (24803/250000)⟩, ⟨59, true, (16877/100000)⟩, ⟨235, true, (85639/200000)⟩, ⟨13, true, (364873/1000000)⟩, ⟨25, true, (365613/1000000)⟩, ⟨379, true, (15107/100000)⟩, ⟨168, true, (40093/200000)⟩, ⟨256, true, (32587/250000)⟩, ⟨178, true, (5169/40000)⟩, ⟨157, true, (26327/250000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 26, 33, 35, 37, 39, 40, 43, 44, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 53, [72, 68, 13], ⟨248, true, (180891/500000)⟩⟩, ⟨.polynomial 54, [26, 69, 18], ⟨258, true, (6888/15625)⟩⟩, ⟨.polynomial 55, [13, 70, 26], ⟨128, true, (458797/1000000)⟩⟩, ⟨.polynomial 56, [19, 71, 15], ⟨278, true, (72071/200000)⟩⟩, ⟨.polynomial 57, [61, 14, 30], ⟨148, true, (79427/200000)⟩⟩, ⟨.polynomial 58, [15, 61, 59], ⟨489, true, (36091/100000)⟩⟩, ⟨.polynomial 59, [33, 20, 13], ⟨156, true, (384643/1000000)⟩⟩, ⟨.polynomial 69, [10, 84, 28, 26, 54], ⟨15, true, (20251/125000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (20251/125000)⟩, ⟨156, true, (384643/1000000)⟩, ⟨489, true, (36091/100000)⟩, ⟨148, true, (79427/200000)⟩, ⟨278, true, (72071/200000)⟩, ⟨128, true, (458797/1000000)⟩, ⟨258, true, (6888/15625)⟩, ⟨248, true, (180891/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 1, [93, 7, 91, 81, 44], ⟨24, true, (9967/40000)⟩⟩, ⟨.polynomial 2, [82, 77, 81, 6, 48], ⟨126, true, (16539/100000)⟩⟩, ⟨.polynomial 3, [13, 75, 91, 77, 61], ⟨358, true, (129187/1000000)⟩⟩, ⟨.polynomial 4, [13, 74, 93, 77, 60], ⟨346, true, (15739/100000)⟩⟩, ⟨.polynomial 6, [15, 75, 94, 76, 61], ⟨356, true, (25609/125000)⟩⟩, ⟨.polynomial 7, [34, 2, 94, 77, 63], ⟨138, true, (260021/1000000)⟩⟩, ⟨.polynomial 8, [17, 84, 92, 34, 67], ⟨357, true, (35031/200000)⟩⟩, ⟨.polynomial 9, [36, 70, 92, 79, 60], ⟨139, true, (75437/500000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (75437/500000)⟩, ⟨357, true, (35031/200000)⟩, ⟨138, true, (260021/1000000)⟩, ⟨356, true, (25609/125000)⟩, ⟨346, true, (15739/100000)⟩, ⟨358, true, (129187/1000000)⟩, ⟨126, true, (16539/100000)⟩, ⟨24, true, (9967/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [13, 34, 85, 42, 44], ⟨189, true, (26303/250000)⟩⟩, ⟨.polynomial 61, [81, 74, 22, 78, 52], ⟨157, true, (105353/1000000)⟩⟩, ⟨.polynomial 62, [92, 94, 77, 102, 17, 33, 56], ⟨46, true, (40751/200000)⟩⟩, ⟨.polynomial 13, [40, 91, 82, 10, 101, 92, 62], ⟨16, true, (7157/40000)⟩⟩, ⟨.polynomial 63, [74, 91, 3, 90, 38, 18, 57], ⟨178, true, (129439/1000000)⟩⟩, ⟨.polynomial 16, [88, 105, 101, 96, 24, 93, 72], ⟨256, true, (130367/1000000)⟩⟩, ⟨.polynomial 64, [44, 27, 92, 43, 100, 22, 55], ⟨27, true, (1127/6250)⟩⟩, ⟨.polynomial 65, [93, 18, 19, 84, 21, 80, 63], ⟨578, true, (143623/1000000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (143623/1000000)⟩, ⟨27, true, (1127/6250)⟩, ⟨256, true, (130367/1000000)⟩, ⟨178, true, (129439/1000000)⟩, ⟨16, true, (7157/40000)⟩, ⟨46, true, (40751/200000)⟩, ⟨157, true, (105353/1000000)⟩, ⟨189, true, (26303/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 22, [13, 4, 28, 87, 105, 17, 74], ⟨168, true, (50237/250000)⟩⟩, ⟨.polynomial 24, [28, 43, 17, 48, 46, 34, 58], ⟨79, true, (166893/1000000)⟩⟩, ⟨.polynomial 25, [29, 80, 15, 0, 107, 35, 70], ⟨379, true, (75633/500000)⟩⟩, ⟨.polynomial 26, [100, 81, 24, 83, 26, 45, 59], ⟨279, true, (97673/500000)⟩⟩, ⟨.polynomial 29, [5, 106, 98], ⟨25, true, (4579/12500)⟩⟩, ⟨.polynomial 66, [111, 10, 17], ⟨34, true, (90829/200000)⟩⟩, ⟨.polynomial 31, [112, 10, 93], ⟨13, true, (14597/40000)⟩⟩, ⟨.polynomial 35, [106, 103, 19], ⟨234, true, (34339/100000)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (34339/100000)⟩, ⟨13, true, (14597/40000)⟩, ⟨34, true, (90829/200000)⟩, ⟨25, true, (4579/12500)⟩, ⟨279, true, (97673/500000)⟩, ⟨379, true, (75633/500000)⟩, ⟨79, true, (166893/1000000)⟩, ⟨168, true, (50237/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [107, 10, 19], ⟨235, true, (428239/1000000)⟩⟩, ⟨.polynomial 39, [103, 5, 42], ⟨259, true, (420427/1000000)⟩⟩, ⟨.polynomial 40, [24, 102, 9], ⟨128, true, (229669/500000)⟩⟩, ⟨.polynomial 41, [20, 8, 44], ⟨359, true, (229251/500000)⟩⟩, ⟨.polynomial 42, [93, 46, 15], ⟨148, true, (397349/1000000)⟩⟩, ⟨.polynomial 71, [19, 13, 16], ⟨158, true, (75683/200000)⟩⟩, ⟨.polynomial 67, [4, 91], ⟨59, true, (169063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [92, 109, 117, 16, 9, 7, 106], ⟨347, true, (214763/1000000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (214763/1000000)⟩, ⟨59, true, (169063/1000000)⟩, ⟨158, true, (75683/200000)⟩, ⟨148, true, (397349/1000000)⟩, ⟨359, true, (229251/500000)⟩, ⟨128, true, (229669/500000)⟩, ⟨259, true, (420427/1000000)⟩, ⟨235, true, (428239/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨347, true, (214763/1000000)⟩, ⟨59, true, (169063/1000000)⟩, ⟨158, true, (75683/200000)⟩, ⟨148, true, (397349/1000000)⟩, ⟨359, true, (229251/500000)⟩, ⟨128, true, (229669/500000)⟩, ⟨235, true, (428239/1000000)⟩, ⟨13, true, (14597/40000)⟩, ⟨34, true, (90829/200000)⟩, ⟨25, true, (4579/12500)⟩, ⟨279, true, (97673/500000)⟩, ⟨379, true, (75633/500000)⟩, ⟨168, true, (50237/250000)⟩, ⟨578, true, (143623/1000000)⟩, ⟨27, true, (1127/6250)⟩, ⟨256, true, (130367/1000000)⟩, ⟨178, true, (129439/1000000)⟩, ⟨16, true, (7157/40000)⟩, ⟨46, true, (40751/200000)⟩, ⟨157, true, (105353/1000000)⟩, ⟨139, true, (75437/500000)⟩, ⟨138, true, (260021/1000000)⟩, ⟨356, true, (25609/125000)⟩, ⟨358, true, (129187/1000000)⟩, ⟨126, true, (16539/100000)⟩, ⟨489, true, (36091/100000)⟩, ⟨278, true, (72071/200000)⟩, ⟨248, true, (180891/500000)⟩, ⟨14, true, (22549/62500)⟩, ⟨35, true, (723739/1000000)⟩, ⟨58, true, (467961/1000000)⟩, ⟨137, true, (244759/1000000)⟩, ⟨37, true, (46269/125000)⟩, ⟨17, true, (2731/15625)⟩, ⟨579, true, (132081/1000000)⟩, ⟨56, true, (182677/500000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 34, 36, 39, 41, 43, 44, 45, 46, 48, 49, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 78, 86, 14, 29, 6], ⟨357, true, (87581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 77, 85, 93, 29, 82, 4], ⟨146, true, (209399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 24, 37, 92, 87, 22, 65], ⟨169, true, (58713/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 2, 89, 35, 88, 23, 66], ⟨179, true, (99217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [61, 75, 21, 94, 12, 78], ⟨346, true, (78733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 76, 22, 95, 35, 28, 7], ⟨568, true, (217663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 71, 39, 93, 98, 86, 30], ⟨267, true, (102429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [61, 72, 40, 94, 96, 80, 28], ⟨378, true, (69491/500000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (69491/500000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨568, true, (217663/1000000)⟩, ⟨346, true, (78733/500000)⟩, ⟨179, true, (99217/1000000)⟩, ⟨169, true, (58713/500000)⟩, ⟨146, true, (209399/500000)⟩, ⟨357, true, (87581/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 3, 88, 91, 17, 37, 96], ⟨56, true, (365571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 4, 89, 92, 87, 8, 77], ⟨567, true, (105003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 81, 34, 93, 37, 83, 13], ⟨468, true, (175971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 82, 35, 94, 37, 3, 27], ⟨678, true, (6613/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [59, 1, 88, 92, 93, 17], ⟨126, true, (165473/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [58, 47, 23, 91, 40, 80, 38], ⟨478, true, (35031/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 79, 45, 14, 18, 80, 77], ⟨579, true, (132137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 79, 26, 15, 22, 43, 100], ⟨17, true, (35017/200000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (35017/200000)⟩, ⟨579, true, (132137/1000000)⟩, ⟨478, true, (35031/200000)⟩, ⟨126, true, (165473/1000000)⟩, ⟨678, true, (6613/40000)⟩, ⟨468, true, (175971/1000000)⟩, ⟨567, true, (105003/1000000)⟩, ⟨56, true, (365571/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 78, 80, 2, 14, 28, 13], ⟨167, true, (87297/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [55, 33, 30, 36, 46, 24, 106], ⟨37, true, (370371/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 34, 31, 37, 40, 89, 88], ⟨367, true, (55963/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 81, 4, 32, 91, 40, 39], ⟨137, true, (24481/100000)⟩⟩, ⟨.polynomial 46, [49, 76], ⟨58, true, (117017/250000)⟩⟩, ⟨.polynomial 48, [2, 11], ⟨35, true, (723779/1000000)⟩⟩, ⟨.polynomial 68, [112, 40, 17], ⟨34, true, (454221/1000000)⟩⟩, ⟨.polynomial 50, [110, 7, 88], ⟨14, true, (72217/200000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (72217/200000)⟩, ⟨34, true, (454221/1000000)⟩, ⟨35, true, (723779/1000000)⟩, ⟨58, true, (117017/250000)⟩, ⟨137, true, (24481/100000)⟩, ⟨367, true, (55963/500000)⟩, ⟨37, true, (370371/1000000)⟩, ⟨167, true, (87297/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨14, true, (72217/200000)⟩, ⟨34, true, (454221/1000000)⟩, ⟨35, true, (723779/1000000)⟩, ⟨58, true, (117017/250000)⟩, ⟨137, true, (24481/100000)⟩, ⟨37, true, (370371/1000000)⟩, ⟨167, true, (87297/500000)⟩, ⟨17, true, (35017/200000)⟩, ⟨579, true, (132137/1000000)⟩, ⟨478, true, (35031/200000)⟩, ⟨126, true, (165473/1000000)⟩, ⟨678, true, (6613/40000)⟩, ⟨468, true, (175971/1000000)⟩, ⟨567, true, (105003/1000000)⟩, ⟨56, true, (365571/1000000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨568, true, (217663/1000000)⟩, ⟨179, true, (99217/1000000)⟩, ⟨59, true, (169063/1000000)⟩, ⟨235, true, (428239/1000000)⟩, ⟨13, true, (14597/40000)⟩, ⟨25, true, (4579/12500)⟩, ⟨379, true, (75633/500000)⟩, ⟨168, true, (50237/250000)⟩, ⟨256, true, (130367/1000000)⟩, ⟨178, true, (129439/1000000)⟩, ⟨157, true, (105353/1000000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨148, false, (34645462921/50000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨15, false, (61806330153/100000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 25, 30, 31, 33, 35, 36, 39, 40, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [74, 10, 62], ⟨123, true, (351473/1000000)⟩⟩, ⟨.polynomial 53, [72, 68, 13], ⟨248, true, (361971/1000000)⟩⟩, ⟨.polynomial 54, [26, 69, 18], ⟨258, true, (44103/100000)⟩⟩, ⟨.polynomial 55, [13, 70, 26], ⟨128, true, (459421/1000000)⟩⟩, ⟨.polynomial 56, [19, 71, 15], ⟨278, true, (180377/500000)⟩⟩, ⟨.polynomial 57, [61, 14, 30], ⟨148, true, (198797/500000)⟩⟩, ⟨.polynomial 58, [15, 61, 59], ⟨489, true, (72231/200000)⟩⟩, ⟨.polynomial 59, [33, 20, 13], ⟨156, true, (7699/20000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (7699/20000)⟩, ⟨489, true, (72231/200000)⟩, ⟨148, true, (198797/500000)⟩, ⟨278, true, (180377/500000)⟩, ⟨128, true, (459421/1000000)⟩, ⟨258, true, (44103/100000)⟩, ⟨248, true, (361971/1000000)⟩, ⟨123, true, (351473/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [10, 84, 28, 26, 54], ⟨15, true, (81079/500000)⟩⟩, ⟨.polynomial 1, [93, 7, 91, 81, 44], ⟨24, true, (62299/250000)⟩⟩, ⟨.polynomial 2, [82, 77, 81, 6, 48], ⟨126, true, (82743/500000)⟩⟩, ⟨.polynomial 3, [13, 75, 91, 77, 61], ⟨358, true, (16149/125000)⟩⟩, ⟨.polynomial 4, [13, 74, 93, 77, 60], ⟨346, true, (157477/1000000)⟩⟩, ⟨.polynomial 6, [15, 75, 94, 76, 61], ⟨356, true, (102439/500000)⟩⟩, ⟨.polynomial 7, [34, 2, 94, 77, 63], ⟨138, true, (260031/1000000)⟩⟩, ⟨.polynomial 8, [17, 84, 92, 34, 67], ⟨357, true, (2737/15625)⟩⟩]
def state44 : List Endpoint := [⟨357, true, (2737/15625)⟩, ⟨138, true, (260031/1000000)⟩, ⟨356, true, (102439/500000)⟩, ⟨346, true, (157477/1000000)⟩, ⟨358, true, (16149/125000)⟩, ⟨126, true, (82743/500000)⟩, ⟨24, true, (62299/250000)⟩, ⟨15, true, (81079/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 9, [36, 70, 92, 79, 60], ⟨139, true, (75441/500000)⟩⟩, ⟨.polynomial 70, [13, 34, 85, 42, 44], ⟨189, true, (52683/500000)⟩⟩, ⟨.polynomial 61, [81, 74, 22, 78, 52], ⟨157, true, (1317/12500)⟩⟩, ⟨.polynomial 62, [92, 94, 77, 102, 17, 33, 56], ⟨46, true, (25493/125000)⟩⟩, ⟨.polynomial 13, [40, 91, 82, 10, 101, 92, 62], ⟨16, true, (35787/200000)⟩⟩, ⟨.polynomial 63, [74, 91, 3, 90, 38, 18, 57], ⟨178, true, (8093/62500)⟩⟩, ⟨.polynomial 16, [88, 105, 101, 96, 24, 93, 72], ⟨256, true, (32593/250000)⟩⟩, ⟨.polynomial 64, [44, 27, 92, 43, 100, 22, 55], ⟨27, true, (90281/500000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (90281/500000)⟩, ⟨256, true, (32593/250000)⟩, ⟨178, true, (8093/62500)⟩, ⟨16, true, (35787/200000)⟩, ⟨46, true, (25493/125000)⟩, ⟨157, true, (1317/12500)⟩, ⟨189, true, (52683/500000)⟩, ⟨139, true, (75441/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [93, 18, 19, 84, 21, 80, 63], ⟨578, true, (143753/1000000)⟩⟩, ⟨.polynomial 22, [13, 4, 28, 87, 105, 17, 74], ⟨168, true, (201061/1000000)⟩⟩, ⟨.polynomial 24, [28, 43, 17, 48, 46, 34, 58], ⟨79, true, (41749/250000)⟩⟩, ⟨.polynomial 25, [29, 80, 15, 0, 107, 35, 70], ⟨379, true, (75653/500000)⟩⟩, ⟨.polynomial 26, [100, 81, 24, 83, 26, 45, 59], ⟨279, true, (195459/1000000)⟩⟩, ⟨.polynomial 29, [5, 106, 98], ⟨25, true, (183281/500000)⟩⟩, ⟨.polynomial 66, [111, 10, 17], ⟨34, true, (454421/1000000)⟩⟩, ⟨.polynomial 31, [112, 10, 93], ⟨13, true, (72987/200000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (72987/200000)⟩, ⟨34, true, (454421/1000000)⟩, ⟨25, true, (183281/500000)⟩, ⟨279, true, (195459/1000000)⟩, ⟨379, true, (75653/500000)⟩, ⟨79, true, (41749/250000)⟩, ⟨168, true, (201061/1000000)⟩, ⟨578, true, (143753/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [106, 103, 19], ⟨234, true, (343477/1000000)⟩⟩, ⟨.polynomial 36, [107, 10, 19], ⟨235, true, (1713/4000)⟩⟩, ⟨.polynomial 39, [103, 5, 42], ⟨259, true, (105149/250000)⟩⟩, ⟨.polynomial 40, [24, 102, 9], ⟨128, true, (459547/1000000)⟩⟩, ⟨.polynomial 41, [20, 8, 44], ⟨359, true, (458611/1000000)⟩⟩, ⟨.polynomial 42, [93, 46, 15], ⟨148, true, (397643/1000000)⟩⟩, ⟨.polynomial 71, [19, 13, 16], ⟨158, true, (378601/1000000)⟩⟩, ⟨.polynomial 67, [4, 91], ⟨59, true, (169131/1000000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (169131/1000000)⟩, ⟨158, true, (378601/1000000)⟩, ⟨148, true, (397643/1000000)⟩, ⟨359, true, (458611/1000000)⟩, ⟨128, true, (459547/1000000)⟩, ⟨259, true, (105149/250000)⟩, ⟨235, true, (1713/4000)⟩, ⟨234, true, (343477/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨59, true, (169131/1000000)⟩, ⟨158, true, (378601/1000000)⟩, ⟨148, true, (397643/1000000)⟩, ⟨359, true, (458611/1000000)⟩, ⟨128, true, (459547/1000000)⟩, ⟨235, true, (1713/4000)⟩, ⟨234, true, (343477/1000000)⟩, ⟨13, true, (72987/200000)⟩, ⟨34, true, (454421/1000000)⟩, ⟨25, true, (183281/500000)⟩, ⟨279, true, (195459/1000000)⟩, ⟨379, true, (75653/500000)⟩, ⟨168, true, (201061/1000000)⟩, ⟨578, true, (143753/1000000)⟩, ⟨27, true, (90281/500000)⟩, ⟨256, true, (32593/250000)⟩, ⟨178, true, (8093/62500)⟩, ⟨16, true, (35787/200000)⟩, ⟨46, true, (25493/125000)⟩, ⟨157, true, (1317/12500)⟩, ⟨139, true, (75441/500000)⟩, ⟨138, true, (260031/1000000)⟩, ⟨356, true, (102439/500000)⟩, ⟨358, true, (16149/125000)⟩, ⟨126, true, (82743/500000)⟩, ⟨489, true, (72231/200000)⟩, ⟨278, true, (180377/500000)⟩, ⟨248, true, (361971/1000000)⟩, ⟨14, true, (72217/200000)⟩, ⟨35, true, (723779/1000000)⟩, ⟨58, true, (117017/250000)⟩, ⟨137, true, (24481/100000)⟩, ⟨37, true, (370371/1000000)⟩, ⟨17, true, (35017/200000)⟩, ⟨579, true, (132137/1000000)⟩, ⟨56, true, (365571/1000000)⟩, ⟨127, false, (109371/200000)⟩, ⟨589, false, (19863048241/31250000000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨489, false, (313064901779/500000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨38, false, (113971118233/250000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨28, false, (114813160273/250000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 33, 35, 38, 40, 42, 43, 44, 45, 47, 48, 54, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [59, 76, 84, 14, 8, 6, 73], ⟨347, true, (107409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 77, 85, 15, 30, 6], ⟨357, true, (175169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 76, 84, 92, 30, 81, 4], ⟨146, true, (419037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 25, 38, 91, 86, 23, 64], ⟨169, true, (29361/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 2, 88, 36, 87, 24, 65], ⟨179, true, (49609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [60, 74, 22, 93, 13, 77], ⟨346, true, (157507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 75, 23, 94, 36, 29, 7], ⟨568, true, (217711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 70, 40, 92, 97, 85, 31], ⟨267, true, (102441/1000000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (102441/1000000)⟩, ⟨568, true, (217711/1000000)⟩, ⟨346, true, (157507/1000000)⟩, ⟨179, true, (49609/500000)⟩, ⟨169, true, (29361/250000)⟩, ⟨146, true, (419037/1000000)⟩, ⟨357, true, (175169/1000000)⟩, ⟨347, true, (107409/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [60, 71, 41, 93, 95, 79, 29], ⟨378, true, (138983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 3, 87, 90, 18, 38, 95], ⟨56, true, (182821/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 4, 88, 91, 86, 8, 76], ⟨567, true, (26251/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 80, 35, 92, 38, 82, 13], ⟨468, true, (176041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 81, 36, 93, 38, 3, 28], ⟨678, true, (82707/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [59, 1, 87, 91, 92, 17], ⟨126, true, (82753/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [58, 48, 24, 90, 41, 79, 39], ⟨478, true, (4381/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 78, 46, 14, 18, 79, 76], ⟨579, true, (132149/1000000)⟩⟩]
def state49 : List Endpoint := [⟨579, true, (132149/1000000)⟩, ⟨478, true, (4381/25000)⟩, ⟨126, true, (82753/500000)⟩, ⟨678, true, (82707/500000)⟩, ⟨468, true, (176041/1000000)⟩, ⟨567, true, (26251/250000)⟩, ⟨56, true, (182821/500000)⟩, ⟨378, true, (138983/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 78, 27, 15, 23, 44, 99], ⟨17, true, (43789/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 77, 79, 2, 14, 29, 13], ⟨167, true, (174659/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 34, 31, 37, 40, 87, 86], ⟨367, true, (55967/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 79, 3, 32, 89, 40, 39], ⟨137, true, (244819/1000000)⟩⟩, ⟨.polynomial 46, [49, 74], ⟨58, true, (234047/500000)⟩⟩, ⟨.polynomial 48, [2, 10], ⟨35, true, (180947/250000)⟩⟩, ⟨.polynomial 68, [110, 40, 16], ⟨34, true, (454451/1000000)⟩⟩, ⟨.polynomial 50, [108, 6, 86], ⟨14, true, (90289/250000)⟩⟩]
def state50 : List Endpoint := [⟨14, true, (90289/250000)⟩, ⟨34, true, (454451/1000000)⟩, ⟨35, true, (180947/250000)⟩, ⟨58, true, (234047/500000)⟩, ⟨137, true, (244819/1000000)⟩, ⟨367, true, (55967/500000)⟩, ⟨167, true, (174659/1000000)⟩, ⟨17, true, (43789/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨14, true, (90289/250000)⟩, ⟨34, true, (454451/1000000)⟩, ⟨35, true, (180947/250000)⟩, ⟨58, true, (234047/500000)⟩, ⟨137, true, (244819/1000000)⟩, ⟨167, true, (174659/1000000)⟩, ⟨579, true, (132149/1000000)⟩, ⟨478, true, (4381/25000)⟩, ⟨126, true, (82753/500000)⟩, ⟨678, true, (82707/500000)⟩, ⟨468, true, (176041/1000000)⟩, ⟨567, true, (26251/250000)⟩, ⟨56, true, (182821/500000)⟩, ⟨267, true, (102441/1000000)⟩, ⟨568, true, (217711/1000000)⟩, ⟨179, true, (49609/500000)⟩, ⟨59, true, (169131/1000000)⟩, ⟨13, true, (72987/200000)⟩, ⟨25, true, (183281/500000)⟩, ⟨379, true, (75653/500000)⟩, ⟨168, true, (201061/1000000)⟩, ⟨256, true, (32593/250000)⟩, ⟨178, true, (8093/62500)⟩, ⟨157, true, (1317/12500)⟩, ⟨127, false, (109371/200000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨135, false, (865647/1000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨134, false, (868509363861/1000000000000)⟩, ⟨128, false, (818834752543/1000000000000)⟩, ⟨259, false, (367697/500000)⟩, ⟨258, false, (19533340023/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨124, false, (872520610541/1000000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨234, false, (318295804959/500000000000)⟩, ⟨58, false, (831106882371/1000000000000)⟩, ⟨14, false, (71399/100000)⟩, ⟨39, false, (19888970849/25000000000)⟩, ⟨13, false, (61806330153/100000000000)⟩, ⟨35, false, (865647/1000000)⟩, ⟨34, false, (81116282791/100000000000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131490636139/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (637813/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (74043864581/125000000000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (89609801/200000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨245, true, (49391790331/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 24, 31, 33, 35, 36, 39, 40, 43, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [63, 8, 51], ⟨123, true, (175753/500000)⟩⟩, ⟨.polynomial 53, [61, 57, 11], ⟨248, true, (362041/1000000)⟩⟩, ⟨.polynomial 54, [23, 58, 16], ⟨258, true, (441083/1000000)⟩⟩, ⟨.polynomial 55, [11, 59, 23], ⟨128, true, (459567/1000000)⟩⟩, ⟨.polynomial 56, [17, 60, 13], ⟨278, true, (72171/200000)⟩⟩, ⟨.polynomial 57, [52, 12, 27], ⟨148, true, (12429/31250)⟩⟩, ⟨.polynomial 59, [29, 17, 11], ⟨156, true, (385023/1000000)⟩⟩, ⟨.polynomial 69, [9, 72, 24, 23, 46], ⟨15, true, (162193/1000000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (162193/1000000)⟩, ⟨156, true, (385023/1000000)⟩, ⟨148, true, (12429/31250)⟩, ⟨278, true, (72171/200000)⟩, ⟨128, true, (459567/1000000)⟩, ⟨258, true, (441083/1000000)⟩, ⟨248, true, (362041/1000000)⟩, ⟨123, true, (175753/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 1, [81, 6, 79, 69, 37], ⟨24, true, (62301/250000)⟩⟩, ⟨.polynomial 2, [70, 65, 69, 5, 41], ⟨126, true, (165509/1000000)⟩⟩, ⟨.polynomial 3, [12, 63, 79, 65, 52], ⟨358, true, (129193/1000000)⟩⟩, ⟨.polynomial 4, [12, 62, 81, 65, 51], ⟨346, true, (19689/125000)⟩⟩, ⟨.polynomial 6, [14, 63, 82, 64, 52], ⟨356, true, (2561/12500)⟩⟩, ⟨.polynomial 70, [9, 28, 70, 35, 37], ⟨189, true, (52701/500000)⟩⟩, ⟨.polynomial 61, [66, 61, 18, 63, 42], ⟨157, true, (52681/500000)⟩⟩, ⟨.polynomial 62, [77, 79, 63, 87, 13, 27, 46], ⟨46, true, (20401/100000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (20401/100000)⟩, ⟨157, true, (52681/500000)⟩, ⟨189, true, (52701/500000)⟩, ⟨356, true, (2561/12500)⟩, ⟨346, true, (19689/125000)⟩, ⟨358, true, (129193/1000000)⟩, ⟨126, true, (165509/1000000)⟩, ⟨24, true, (62301/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 13, [33, 76, 67, 7, 86, 77, 52], ⟨16, true, (89469/500000)⟩⟩, ⟨.polynomial 63, [61, 76, 3, 75, 32, 14, 47], ⟨178, true, (129501/1000000)⟩⟩, ⟨.polynomial 64, [36, 22, 76, 35, 84, 17, 44], ⟨27, true, (180639/1000000)⟩⟩, ⟨.polynomial 65, [77, 13, 14, 68, 16, 66, 52], ⟨578, true, (35947/250000)⟩⟩, ⟨.polynomial 22, [9, 3, 23, 71, 89, 13, 61], ⟨168, true, (3142/15625)⟩⟩, ⟨.polynomial 24, [23, 36, 13, 40, 38, 27, 47], ⟨79, true, (83509/500000)⟩⟩, ⟨.polynomial 25, [24, 66, 11, 0, 91, 28, 59], ⟨379, true, (30263/200000)⟩⟩, ⟨.polynomial 66, [93, 7, 11], ⟨34, true, (227261/500000)⟩⟩]
def state53 : List Endpoint := [⟨34, true, (227261/500000)⟩, ⟨379, true, (30263/200000)⟩, ⟨79, true, (83509/500000)⟩, ⟨168, true, (3142/15625)⟩, ⟨578, true, (35947/250000)⟩, ⟨27, true, (180639/1000000)⟩, ⟨178, true, (129501/1000000)⟩, ⟨16, true, (89469/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨34, true, (227261/500000)⟩, ⟨379, true, (30263/200000)⟩, ⟨168, true, (3142/15625)⟩, ⟨578, true, (35947/250000)⟩, ⟨27, true, (180639/1000000)⟩, ⟨178, true, (129501/1000000)⟩, ⟨16, true, (89469/500000)⟩, ⟨157, true, (52681/500000)⟩, ⟨356, true, (2561/12500)⟩, ⟨346, true, (19689/125000)⟩, ⟨126, true, (165509/1000000)⟩, ⟨248, true, (362041/1000000)⟩, ⟨14, true, (90289/250000)⟩, ⟨478, true, (4381/25000)⟩, ⟨158, false, (191272145001/250000000000)⟩, ⟨349, false, (20038869783/25000000000)⟩, ⟨248, false, (300695021069/500000000000)⟩, ⟨123, false, (6424034287/10000000000)⟩, ⟨235, false, (367697/500000)⟩, ⟨14, false, (71399/100000)⟩, ⟨25, false, (152906932359/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (134353/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (76338532097/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 6, 7, 9, 11, 12, 14, 22, 24, 31, 49, 51, 56, 58, 59, 62, 67, 68, 69, 70, 71, 74, 75, 77, 79, 80, 82, 84, 85, 87, 88, 89, 90, 91, 92, 94, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [39, 6, 26], ⟨13, true, (182469/500000)⟩⟩, ⟨.polynomial 35, [34, 32, 10], ⟨234, true, (42939/125000)⟩⟩, ⟨.polynomial 40, [12, 31, 4], ⟨128, true, (459597/1000000)⟩⟩, ⟨.polynomial 42, [27, 16, 8], ⟨148, true, (397741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [24, 34, 40, 8, 4, 2, 32], ⟨347, true, (214839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [22, 31, 15, 38, 16, 32, 1], ⟨468, true, (35213/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [22, 0, 35, 37, 38, 3], ⟨126, true, (165513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [22, 30, 8, 2, 6, 19, 42], ⟨17, true, (175173/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (175173/1000000)⟩, ⟨126, true, (165513/1000000)⟩, ⟨468, true, (35213/200000)⟩, ⟨347, true, (214839/1000000)⟩, ⟨148, true, (397741/1000000)⟩, ⟨128, true, (459597/1000000)⟩, ⟨234, true, (42939/125000)⟩, ⟨13, true, (182469/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [22, 13, 11, 15, 16, 34, 33], ⟨367, true, (111937/1000000)⟩⟩, ⟨.polynomial 55, [2, 38, 11], ⟨128, true, (459601/1000000)⟩⟩, ⟨.polynomial 2, [42, 39, 41, 0, 26], ⟨126, true, (82757/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [30, 35, 3, 48, 51, 42, 0], ⟨267, true, (20489/200000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (20489/200000)⟩, ⟨126, true, (82757/500000)⟩, ⟨128, true, (459601/1000000)⟩, ⟨367, true, (111937/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[7]), ((-107191/367697),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [((721/1000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[0]), ((460117/1000000),[])]
def factor17 : Polynomial := [(-1,[2]), ((865647/1000000),[])]
def factor18 : Polynomial := [(-1,[1]), ((395139/1000000),[])]
def factor19 : Polynomial := [(-1,[3]), ((865647/1000000),[])]
def factor20 : Polynomial := [(1,[0]), ((-3989/25000),[])]
def factor21 : Polynomial := [(-1,[4]), ((865647/1000000),[])]
def factor22 : Polynomial := [(1,[1]), ((-130253/1000000),[])]
def factor23 : Polynomial := [(1,[7]), ((-15293/100000),[])]
def factor24 : Polynomial := [(1,[6]), ((-24441/62500),[])]
def factor25 : Polynomial := [(-1,[9]), ((388553/500000),[])]
def factor26 : Polynomial := [(-1,[8]), ((668357/1000000),[])]
def factor27 : Polynomial := [(-1,[11]), ((453481/1000000),[])]
def factor28 : Polynomial := [(-1,[10]), (1,[])]
def factor29 : Polynomial := [(1,[12]), ((-130253/1000000),[])]
def factor30 : Polynomial := [(1,[11]), ((-174193/1000000),[])]
def factor31 : Polynomial := [(1,[3]), ((-587109/1000000),[])]
def factor32 : Polynomial := [(-1,[5]), ((17471/20000),[])]
def factor33 : Polynomial := [(1,[13]), ((-394591/500000),[])]
def factor34 : Polynomial := [(-1,[6]), ((121849/200000),[])]
def factor35 : Polynomial := [(1,[8]), ((-490723/1000000),[])]
def factor36 : Polynomial := [(1,[9]), ((-477911/1000000),[])]
def factor37 : Polynomial := [(-1,[13]), (1,[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37], [(69,[16, 17]), (31,[18, 19]), (55,[20, 21]), (6,[22, 23]), (20,[16, 24]), (49,[18, 25]), (52,[16, 26]), (37,[22, 27]), (49,[20, 28]), (3,[20, 29]), (20,[17, 19]), (51,[17, 23]), (20,[17, 30]), (7,[19, 21]), (31,[19, 24]), (13,[31, 28]), (15,[21, 32]), (3,[21, 25]), (3,[21, 30]), (15,[21, 33]), (18,[32, 29]), (12,[34, 30]), (25,[35, 30]), (13,[36, 28]), (25,[35, 37]), (25,[36, 29]), (25,[28, 37]), (25,[27, 29]), (7,[0]), (3,[1]), (3,[2]), (31,[3, 20]), (49,[3, 32]), (12,[4, 28]), (100,[5]), (3,[6]), (52,[7]), (49,[8]), (31,[9]), (49,[10]), (37,[11]), (13,[12]), (49,[13]), (15,[14]), (25,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := p.projected_budgets.2.t8
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hd := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).2-(X 0).2 := by linarith only [hd]
    have hu := hb (⟨235, false, (367697/500000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (2,3,5)) ≤ (((367697/500000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨267, true, (20489/200000)⟩) (by decide +kernel)
    change (((20489/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,2)) at hl
    rw [← signed_areaVars_index (6,7,2) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨367, true, (111937/1000000)⟩) (by decide +kernel)
    change (((111937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,3)) at hr
    rw [← signed_areaVars_index (6,7,3) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : c-b ≤ (((367697/500000):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := bc_line_difference b c (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (460117/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (865647/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (395139/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (865647/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (3989/25000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (865647/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (130253/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (15293/100000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (24441/62500) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (388553/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (668357/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (453481/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (130253/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (174193/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (587109/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (17471/20000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (394591/500000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (121849/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (490723/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (477911/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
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
  exact weighted_false p hbox hs hstate55


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(490723/1000000),false⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpmmh
