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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpmmmp

/-! The scalar contradiction of the HA/RE route Rmpmpmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmpp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,8) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-47348266557/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-49243987443/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-175222974811/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((9462117771/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-5060834903/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-21217724571/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-255460692277/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2249956097/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((5979641389/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((12745958093/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-75109410007/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht11 (by rfl)
  let tb20 := (Bracket.fact (7,9,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht19 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨168, false, (17018469909/31250000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (10102200253/15625000000)⟩, ⟨358, false, (29172846251/62500000000)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨129, false, (4820624319/8593750000)⟩, ⟨128, false, (25505876159/31250000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨125, false, (20519925161/25000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨18, false, (743887/1000000)⟩, ⟨58, false, (875997/1000000)⟩, ⟨48, false, (743887/1000000)⟩, ⟨14, false, (743887/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81714210851/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (5122382001/50000000000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (13325433563/25000000000)⟩, ⟨34, true, (42719782761/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43716376833/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,6,8) true (17018469909/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((17018469909/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (29321/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((29321/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (29321/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((29321/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (10102200253/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((10102200253/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (29172846251/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((29172846251/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (86789/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((86789/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (5857026427/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((5857026427/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (4820624319/8593750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((4820624319/8593750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25505876159/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25505876159/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (206165283611/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((206165283611/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20519925161/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20519925161/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (162723049589/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((162723049589/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875997/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875997/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (743887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((743887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875997/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875997/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (743887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((743887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (743887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((743887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41250571381/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41250571381/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (162723049589/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((162723049589/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (81714210851/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-81714210851/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (5122382001/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-5122382001/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (13211/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13211/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (6642973573/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-6642973573/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (33179/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-33179/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5319753377/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5319753377/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (33179/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-33179/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (13325433563/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-13325433563/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (42719782761/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-42719782761/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (43716376833/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-43716376833/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(-1,[12, 168]), (1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (1,[17, 138]), (-1,[18, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,6,8⟩
def clause : Clause := [[(-1,[124, 168]), (-1,[126, 148]), (1,[128, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,5,6,8⟩
def clause : Clause := [[(-1,[125, 168]), (-1,[126, 158]), (1,[128, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(-1,[28, 168]), (1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (-1,[68, 178]), (1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(1,[18, 789]), (-1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,2,1,6,7⟩
def clause : Clause := [[(-1,[128, 678]), (-1,[268, 178]), (1,[278, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 2 3 4 5 7
def clause : Clause := [[(1,[345, 27]), (-1,[457, 23]), (-1,[357, 24]), (-1,[347, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 7 2 1 6 8
def clause : Clause := [[(-1,[126, 78]), (-1,[168, 27]), (1,[268, 17]), (-1,[128, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(1,[17, 358]), (-1,[178, 35]), (-1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 2 1 7 8
def clause : Clause := [[(1,[127, 358]), (-1,[178, 235]), (-1,[278, 135]), (-1,[128, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(1,[147, 358]), (-1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (-1,[168, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 5 0 1 7 8
def clause : Clause := [[(-1,[17, 458]), (-1,[178, 45]), (-1,[78, 145]), (1,[18, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 8 3 4 5 7
def clause : Clause := [[(-1,[345, 178]), (1,[457, 138]), (-1,[357, 148]), (-1,[347, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 0 4 6 9
def clause : Clause := [[(-1,[46, 789]), (1,[469, 78]), (-1,[69, 478]), (-1,[49, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 1 6 9
def clause : Clause := [[(-1,[126, 789]), (1,[169, 278]), (-1,[269, 178]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportQuad (8,1,0,2) [6, 7] true 2
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(-1,[26, 168]), (1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(1,[26, 169]), (-1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (-1,[56, 468]), (1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (-1,[16, 468]), (1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(-1,[56, 169]), (-1,[16, 569]), (1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (1,[267, 369]), (-1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [[(-1,[456, 169]), (-1,[146, 569]), (1,[469, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (-1,[467, 168]), (1,[468, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(1,[156, 689]), (-1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,1,7,8,9⟩
def clause : Clause := [[(1,[167, 689]), (-1,[168, 679]), (-1,[169, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (-1,[67, 579]), (1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨8,2,3,1,6⟩
def clause : Clause := [[(-1,[238, 168]), (1,[128, 368]), (-1,[268, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨8,3,5,6,9⟩
def clause : Clause := [[(-1,[358, 689]), (-1,[368, 589]), (1,[389, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,4,5,6,9⟩
def clause : Clause := [[(-1,[458, 689]), (-1,[468, 589]), (1,[489, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,1,6,7,9⟩
def clause : Clause := [[(1,[168, 789]), (-1,[178, 689]), (-1,[189, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,3,5,1,6⟩
def clause : Clause := [[(-1,[359, 169]), (1,[139, 569]), (-1,[369, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨9,3,5,1,8⟩
def clause : Clause := [[(1,[359, 189]), (-1,[139, 589]), (-1,[389, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨9,4,5,6,8⟩
def clause : Clause := [[(-1,[459, 689]), (1,[469, 589]), (-1,[489, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (8,1,0,2) [6, 7] true 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 7) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 63, 32], ⟨45, true, (288447/1000000)⟩⟩, ⟨.polynomial 1, [16, 56, 23], ⟨17, false, (557887/1000000)⟩⟩, ⟨.polynomial 2, [12, 44, 24], ⟨127, false, (630189/1000000)⟩⟩, ⟨.polynomial 3, [4, 25, 24], ⟨167, false, (5603/15625)⟩⟩, ⟨.polynomial 4, [79, 63, 76, 71, 24], ⟨28, true, (112447/1000000)⟩⟩, ⟨.polynomial 5, [75, 68, 74, 71, 24], ⟨36, true, (61631/500000)⟩⟩, ⟨.polynomial 6, [72, 68, 71, 69, 25], ⟨68, true, (68551/500000)⟩⟩, ⟨.polynomial 7, [60, 44, 59, 48, 14], ⟨235, true, (26053/100000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (26053/100000)⟩, ⟨68, true, (68551/500000)⟩, ⟨36, true, (61631/500000)⟩, ⟨28, true, (112447/1000000)⟩, ⟨167, false, (5603/15625)⟩, ⟨127, false, (630189/1000000)⟩, ⟨17, false, (557887/1000000)⟩, ⟨45, true, (288447/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 44, 0, 47, 16], ⟨237, true, (21417/200000)⟩⟩, ⟨.polynomial 9, [49, 45, 48, 46, 17], ⟨137, true, (42169/200000)⟩⟩, ⟨.polynomial 10, [50, 40, 48, 43, 18], ⟨148, true, (65793/500000)⟩⟩, ⟨.polynomial 11, [73, 40, 72, 41, 30], ⟨589, true, (110893/1000000)⟩⟩, ⟨.polynomial 12, [53, 37, 49, 41, 15], ⟨359, true, (80329/500000)⟩⟩, ⟨.polynomial 13, [85, 36, 72, 59, 23], ⟨16, true, (110867/1000000)⟩⟩, ⟨.polynomial 14, [82, 36, 73, 4, 12], ⟨138, true, (77199/250000)⟩⟩, ⟨.polynomial 15, [65, 40, 59, 48, 27], ⟨149, true, (21011/200000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (21011/200000)⟩, ⟨138, true, (77199/250000)⟩, ⟨16, true, (110867/1000000)⟩, ⟨359, true, (80329/500000)⟩, ⟨589, true, (110893/1000000)⟩, ⟨148, true, (65793/500000)⟩, ⟨137, true, (42169/200000)⟩, ⟨237, true, (21417/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 39, 62, 5, 26], ⟨146, true, (9823/50000)⟩⟩, ⟨.polynomial 17, [64, 40, 63, 43, 27], ⟨156, true, (1229/8000)⟩⟩, ⟨.polynomial 18, [63, 43, 62, 44, 30], ⟨189, true, (23717/125000)⟩⟩, ⟨.polynomial 19, [79, 40, 76, 41, 15], ⟨78, true, (96477/1000000)⟩⟩, ⟨.polynomial 20, [15, 5, 79, 71, 30], ⟨38, true, (6081/50000)⟩⟩, ⟨.polynomial 21, [16, 44, 14, 66, 36], ⟨268, true, (170081/1000000)⟩⟩, ⟨.polynomial 22, [87, 10, 76, 52, 38], ⟨489, true, (108997/1000000)⟩⟩, ⟨.polynomial 23, [85, 45, 3, 49, 38], ⟨578, true, (64577/500000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (64577/500000)⟩, ⟨489, true, (108997/1000000)⟩, ⟨268, true, (170081/1000000)⟩, ⟨38, true, (6081/50000)⟩, ⟨78, true, (96477/1000000)⟩, ⟨189, true, (23717/125000)⟩, ⟨156, true, (1229/8000)⟩, ⟨146, true, (9823/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [83, 45, 17, 46, 25], ⟨78, true, (141927/1000000)⟩⟩, ⟨.polynomial 25, [0, 6, 79, 47, 40], ⟨789, true, (122963/1000000)⟩⟩, ⟨.polynomial 26, [74, 52, 71, 56, 37], ⟨148, true, (188847/1000000)⟩⟩, ⟨.polynomial 27, [72, 48, 5, 49, 28], ⟨278, true, (147559/1000000)⟩⟩, ⟨.polynomial 28, [86, 16, 82, 53, 28], ⟨59, true, (21697/200000)⟩⟩, ⟨.polynomial 29, [60, 104, 65, 103, 68, 102, 37], ⟨27, true, (108541/1000000)⟩⟩, ⟨.polynomial 30, [76, 5, 53, 0, 75, 87, 28], ⟨268, true, (19363/100000)⟩⟩, ⟨.polynomial 31, [68, 24, 13, 10, 66, 93, 46], ⟨356, true, (104913/500000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (104913/500000)⟩, ⟨268, true, (19363/100000)⟩, ⟨27, true, (108541/1000000)⟩, ⟨59, true, (21697/200000)⟩, ⟨278, true, (147559/1000000)⟩, ⟨148, true, (188847/1000000)⟩, ⟨789, true, (122963/1000000)⟩, ⟨78, true, (141927/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 86, 56, 11, 19, 7, 48], ⟨379, true, (112619/1000000)⟩⟩, ⟨.polynomial 33, [95, 76, 21, 104, 4, 2, 47], ⟨256, true, (10943/100000)⟩⟩, ⟨.polynomial 34, [56, 103, 9, 71, 93, 70, 40], ⟨17, true, (203033/500000)⟩⟩, ⟨.polynomial 34, [33, 41, 57, 104, 94, 71, 72], ⟨78, false, (34409/125000)⟩⟩, ⟨.polynomial 35, [33, 42, 58, 28, 81, 72, 73], ⟨278, false, (19323/50000)⟩⟩, ⟨.polynomial 36, [59, 78, 64, 74, 10, 73, 43], ⟨147, true, (199101/1000000)⟩⟩, ⟨.polynomial 37, [59, 75, 60, 6, 61, 74, 44], ⟨167, true, (2541/12500)⟩⟩, ⟨.polynomial 38, [38, 74, 102, 79, 105, 76, 59], ⟨456, true, (48249/250000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (48249/250000)⟩, ⟨167, true, (2541/12500)⟩, ⟨147, true, (199101/1000000)⟩, ⟨278, false, (19323/50000)⟩, ⟨78, false, (34409/125000)⟩, ⟨17, true, (203033/500000)⟩, ⟨256, true, (10943/100000)⟩, ⟨379, true, (112619/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨456, true, (48249/250000)⟩, ⟨167, true, (2541/12500)⟩, ⟨147, true, (199101/1000000)⟩, ⟨278, false, (19323/50000)⟩, ⟨78, false, (34409/125000)⟩, ⟨17, true, (203033/500000)⟩, ⟨256, true, (10943/100000)⟩, ⟨379, true, (112619/1000000)⟩, ⟨59, true, (21697/200000)⟩, ⟨278, true, (147559/1000000)⟩, ⟨148, true, (188847/1000000)⟩, ⟨789, true, (122963/1000000)⟩, ⟨78, true, (141927/1000000)⟩, ⟨578, true, (64577/500000)⟩, ⟨489, true, (108997/1000000)⟩, ⟨189, true, (23717/125000)⟩, ⟨156, true, (1229/8000)⟩, ⟨146, true, (9823/50000)⟩, ⟨149, true, (21011/200000)⟩, ⟨16, true, (110867/1000000)⟩, ⟨359, true, (80329/500000)⟩, ⟨589, true, (110893/1000000)⟩, ⟨137, true, (42169/200000)⟩, ⟨237, true, (21417/200000)⟩, ⟨36, true, (61631/500000)⟩, ⟨28, true, (112447/1000000)⟩, ⟨45, true, (288447/1000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (10102200253/15625000000)⟩, ⟨129, false, (4820624319/8593750000)⟩, ⟨128, false, (25505876159/31250000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨18, false, (743887/1000000)⟩, ⟨58, false, (875997/1000000)⟩, ⟨48, false, (743887/1000000)⟩, ⟨14, false, (743887/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81714210851/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 26, 27, 28, 30, 31, 34, 35, 39, 42, 43, 44, 45, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 79, 81, 83, 84, 85, 86, 89, 91, 96, 97, 99, 102, 103, 104, 106, 111, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [5, 49, 43, 26, 12, 50, 36], ⟨457, true, (3501/31250)⟩⟩, ⟨.polynomial 40, [73, 47, 67, 62, 26, 0, 34], ⟨47, true, (31251/250000)⟩⟩, ⟨.polynomial 41, [58, 45, 55, 12, 57, 47, 32], ⟨457, true, (14289/125000)⟩⟩, ⟨.polynomial 42, [72, 14, 66, 49, 71, 45, 7], ⟨469, true, (83611/500000)⟩⟩, ⟨.polynomial 43, [64, 15, 61, 47, 62, 46, 7], ⟨169, true, (11911/100000)⟩⟩, ⟨.polynomial 44, [74, 72, 5], ⟨45, true, (94749/250000)⟩⟩, ⟨.polynomial 45, [75, 69, 2], ⟨49, true, (176611/500000)⟩⟩, ⟨.polynomial 46, [44, 19, 20], ⟨57, false, (151229/250000)⟩⟩]
def state5 : List Endpoint := [⟨57, false, (151229/250000)⟩, ⟨49, true, (176611/500000)⟩, ⟨45, true, (94749/250000)⟩, ⟨169, true, (11911/100000)⟩, ⟨469, true, (83611/500000)⟩, ⟨457, true, (14289/125000)⟩, ⟨47, true, (31251/250000)⟩, ⟨457, true, (3501/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [27, 72, 9], ⟨17, true, (407147/1000000)⟩⟩, ⟨.polynomial 48, [45, 21, 52], ⟨17, false, (3181/6250)⟩⟩, ⟨.polynomial 49, [33, 71, 65], ⟨234, true, (58617/200000)⟩⟩, ⟨.polynomial 50, [17, 71, 27], ⟨125, true, (71211/200000)⟩⟩, ⟨.polynomial 51, [72, 69, 7], ⟨129, true, (30511/100000)⟩⟩, ⟨.polynomial 52, [68, 66, 10], ⟨345, true, (37539/125000)⟩⟩, ⟨.polynomial 53, [36, 65, 57], ⟨138, true, (79369/200000)⟩⟩, ⟨.polynomial 54, [66, 22, 26], ⟨389, true, (164291/500000)⟩⟩]
def state6 : List Endpoint := [⟨389, true, (164291/500000)⟩, ⟨138, true, (79369/200000)⟩, ⟨345, true, (37539/125000)⟩, ⟨129, true, (30511/100000)⟩, ⟨125, true, (71211/200000)⟩, ⟨234, true, (58617/200000)⟩, ⟨17, false, (3181/6250)⟩, ⟨17, true, (407147/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [17, 59, 58], ⟨168, true, (2433/6250)⟩⟩, ⟨.polynomial 56, [76, 53], ⟨28, true, (59231/500000)⟩⟩, ⟨.polynomial 57, [9, 10], ⟨15, true, (83197/500000)⟩⟩, ⟨.polynomial 58, [8], ⟨123, true, (58617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [61, 72, 39, 44, 14, 6, 70], ⟨456, true, (39207/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [62, 73, 40, 45, 29, 41, 65], ⟨569, true, (6671/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [62, 1, 89, 91, 59, 71], ⟨568, false, (24641/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 1,8, false⟩, [63, 2, 90, 92, 59, 33, 68], ⟨168, false, (461583/1000000)⟩⟩]
def state7 : List Endpoint := [⟨168, false, (461583/1000000)⟩, ⟨568, false, (24641/40000)⟩, ⟨569, true, (6671/62500)⟩, ⟨456, true, (39207/200000)⟩, ⟨123, true, (58617/200000)⟩, ⟨15, true, (83197/500000)⟩, ⟨28, true, (59231/500000)⟩, ⟨168, true, (2433/6250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [64, 3, 91, 93, 59, 38, 45], ⟨689, false, (119629/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 42, 44, 94, 98, 14, 5], ⟨236, true, (73917/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [64, 72, 38, 24, 99, 15, 88], ⟨237, true, (65587/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [17, 28, 91, 46, 92, 39], ⟨68, true, (157727/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [18, 29, 92, 47, 10, 87, 37], ⟨268, true, (45993/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,5, false⟩, [65, 12, 1, 48, 10, 66], ⟨56, false, (39313/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,1, false⟩, [66, 13, 2, 49, 66], ⟨16, false, (2461/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [67, 14, 3, 50, 25, 81, 80], ⟨456, true, (50191/200000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (50191/200000)⟩, ⟨16, false, (2461/12500)⟩, ⟨56, false, (39313/200000)⟩, ⟨268, true, (45993/200000)⟩, ⟨68, true, (157727/1000000)⟩, ⟨237, true, (65587/500000)⟩, ⟨236, true, (73917/500000)⟩, ⟨689, false, (119629/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (50191/200000)⟩, ⟨16, false, (2461/12500)⟩, ⟨56, false, (39313/200000)⟩, ⟨268, true, (45993/200000)⟩, ⟨68, true, (157727/1000000)⟩, ⟨237, true, (65587/500000)⟩, ⟨236, true, (73917/500000)⟩, ⟨689, false, (119629/200000)⟩, ⟨168, false, (461583/1000000)⟩, ⟨568, false, (24641/40000)⟩, ⟨569, true, (6671/62500)⟩, ⟨15, true, (83197/500000)⟩, ⟨168, true, (2433/6250)⟩, ⟨389, true, (164291/500000)⟩, ⟨138, true, (79369/200000)⟩, ⟨129, true, (30511/100000)⟩, ⟨125, true, (71211/200000)⟩, ⟨17, true, (407147/1000000)⟩, ⟨49, true, (176611/500000)⟩, ⟨45, true, (94749/250000)⟩, ⟨47, true, (31251/250000)⟩, ⟨167, true, (2541/12500)⟩, ⟨147, true, (199101/1000000)⟩, ⟨256, true, (10943/100000)⟩, ⟨379, true, (112619/1000000)⟩, ⟨59, true, (21697/200000)⟩, ⟨278, true, (147559/1000000)⟩, ⟨148, true, (188847/1000000)⟩, ⟨78, true, (141927/1000000)⟩, ⟨489, true, (108997/1000000)⟩, ⟨189, true, (23717/125000)⟩, ⟨149, true, (21011/200000)⟩, ⟨16, true, (110867/1000000)⟩, ⟨359, true, (80329/500000)⟩, ⟨589, true, (110893/1000000)⟩, ⟨137, true, (42169/200000)⟩, ⟨149, false, (29321/62500)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (10102200253/15625000000)⟩, ⟨129, false, (4820624319/8593750000)⟩, ⟨128, false, (25505876159/31250000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨18, false, (743887/1000000)⟩, ⟨58, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81714210851/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 20, 23, 25, 26, 30, 33, 34, 38, 39, 40, 41, 42, 44, 46, 47, 50, 51, 52, 53, 54, 59, 60, 61, 62, 63, 64, 66, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 92, 93, 94, 97, 98, 99, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [43, 12, 4, 32, 64, 49], ⟨568, true, (432477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [44, 48, 29, 18, 20, 55, 54], ⟨457, true, (17027/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [45, 49, 30, 19, 20, 33, 31], ⟨479, true, (69119/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [45, 53, 29, 64, 70, 69, 7], ⟨67, true, (12781/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [46, 54, 30, 65, 27, 4, 3], ⟨567, true, (187671/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [46, 17, 8, 65, 73, 68], ⟨16, true, (123433/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [47, 18, 9, 66, 47], ⟨268, false, (333909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [48, 19, 10, 67, 23, 56], ⟨156, true, (207063/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (207063/1000000)⟩, ⟨268, false, (333909/1000000)⟩, ⟨16, true, (123433/1000000)⟩, ⟨567, true, (187671/1000000)⟩, ⟨67, true, (12781/125000)⟩, ⟨479, true, (69119/500000)⟩, ⟨457, true, (17027/125000)⟩, ⟨568, true, (432477/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [49, 20, 11, 68, 23, 38], ⟨169, true, (167141/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [49, 0, 68, 69, 14, 44, 33], ⟨367, true, (4201/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [50, 1, 69, 70, 72, 24, 23], ⟨368, true, (5701/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [51, 2, 70, 71, 72, 33, 8], ⟨467, true, (11809/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [51, 59, 67, 47, 45, 60, 46], ⟨579, true, (108567/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,5, false⟩, [21, 59, 60, 34, 24, 15, 57], ⟨57, false, (132271/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,1, false⟩, [22, 60, 61, 35, 15, 57], ⟨17, false, (483797/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [23, 61, 62, 36, 78, 19], ⟨78, true, (85803/500000)⟩⟩]
def state10 : List Endpoint := [⟨78, true, (85803/500000)⟩, ⟨17, false, (483797/1000000)⟩, ⟨57, false, (132271/250000)⟩, ⟨579, true, (108567/1000000)⟩, ⟨467, true, (11809/100000)⟩, ⟨368, true, (5701/31250)⟩, ⟨367, true, (4201/31250)⟩, ⟨169, true, (167141/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨78, true, (85803/500000)⟩, ⟨17, false, (483797/1000000)⟩, ⟨57, false, (132271/250000)⟩, ⟨579, true, (108567/1000000)⟩, ⟨467, true, (11809/100000)⟩, ⟨368, true, (5701/31250)⟩, ⟨367, true, (4201/31250)⟩, ⟨156, true, (207063/1000000)⟩, ⟨268, false, (333909/1000000)⟩, ⟨16, true, (123433/1000000)⟩, ⟨567, true, (187671/1000000)⟩, ⟨67, true, (12781/125000)⟩, ⟨457, true, (17027/125000)⟩, ⟨568, true, (432477/1000000)⟩, ⟨236, true, (73917/500000)⟩, ⟨689, false, (119629/200000)⟩, ⟨168, false, (461583/1000000)⟩, ⟨568, false, (24641/40000)⟩, ⟨569, true, (6671/62500)⟩, ⟨15, true, (83197/500000)⟩, ⟨168, true, (2433/6250)⟩, ⟨138, true, (79369/200000)⟩, ⟨47, true, (31251/250000)⟩, ⟨167, true, (2541/12500)⟩, ⟨256, true, (10943/100000)⟩, ⟨59, true, (21697/200000)⟩, ⟨148, true, (188847/1000000)⟩, ⟨137, true, (42169/200000)⟩, ⟨149, false, (29321/62500)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨128, false, (25505876159/31250000000)⟩, ⟨18, false, (743887/1000000)⟩, ⟨58, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81714210851/250000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 22, 23, 24, 25, 26, 27, 28, 30, 36, 37, 39, 41, 43, 51, 52, 53, 54, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 72, 73, 74, 75, 76, 78, 81, 82, 83] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [16, 35, 36, 23, 46, 8], ⟨267, false, (180619/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,8, false⟩, [17, 36, 37, 24, 22, 6], ⟨378, true, (116713/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,8, true⟩, [18, 37, 38, 25, 28, 41], ⟨478, true, (47131/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [19, 38, 39, 26, 41, 16], ⟨578, true, (152991/1000000)⟩⟩, ⟨.polynomial 59, [15, 39], ⟨18, true, (351049/500000)⟩⟩, ⟨.polynomial 60, [16, 40], ⟨89, true, (351049/500000)⟩⟩, ⟨.polynomial 61, [28, 6, 3], ⟨48, true, (48859/125000)⟩⟩, ⟨.polynomial 62, [55, 18, 17], ⟨57, true, (382919/1000000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (382919/1000000)⟩, ⟨48, true, (48859/125000)⟩, ⟨89, true, (351049/500000)⟩, ⟨18, true, (351049/500000)⟩, ⟨578, true, (152991/1000000)⟩, ⟨478, true, (47131/500000)⟩, ⟨378, true, (116713/1000000)⟩, ⟨267, false, (180619/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [0, 8, 4], ⟨58, true, (176879/250000)⟩⟩, ⟨.polynomial 64, [18, 20, 32], ⟨17, true, (428961/1000000)⟩⟩, ⟨.polynomial 64, [11, 21, 33], ⟨16, false, (178269/1000000)⟩⟩, ⟨.polynomial 65, [43, 20, 31], ⟨68, false, (115587/500000)⟩⟩, ⟨.polynomial 1, [44, 12, 48], ⟨17, false, (479281/1000000)⟩⟩, ⟨.polynomial 1, [45, 3, 49], ⟨78, false, (110963/500000)⟩⟩, ⟨.polynomial 66, [38, 60, 21], ⟨125, true, (409493/1000000)⟩⟩, ⟨.polynomial 67, [59, 57, 27], ⟨345, true, (40277/125000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (40277/125000)⟩, ⟨125, true, (409493/1000000)⟩, ⟨78, false, (110963/500000)⟩, ⟨17, false, (479281/1000000)⟩, ⟨68, false, (115587/500000)⟩, ⟨16, false, (178269/1000000)⟩, ⟨17, true, (428961/1000000)⟩, ⟨58, true, (176879/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [58, 14, 12], ⟨358, true, (22669/62500)⟩⟩, ⟨.polynomial 69, [44, 15, 53], ⟨138, true, (210279/500000)⟩⟩, ⟨.polynomial 70, [22, 15, 53], ⟨468, true, (38169/125000)⟩⟩, ⟨.polynomial 71, [29, 15, 54], ⟨568, true, (216831/500000)⟩⟩, ⟨.polynomial 6, [69, 11, 13, 68, 8], ⟨45, true, (707/1600)⟩⟩, ⟨.polynomial 72, [69, 21, 12, 32, 23], ⟨68, true, (83447/500000)⟩⟩, ⟨.polynomial 73, [70, 16, 47, 0, 55], ⟨69, true, (47603/500000)⟩⟩, ⟨.polynomial 74, [32, 23, 18, 34, 10], ⟨68, true, (193977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨68, true, (193977/1000000)⟩, ⟨69, true, (47603/500000)⟩, ⟨68, true, (83447/500000)⟩, ⟨45, true, (707/1600)⟩, ⟨568, true, (216831/500000)⟩, ⟨468, true, (38169/125000)⟩, ⟨138, true, (210279/500000)⟩, ⟨358, true, (22669/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [3, 61, 43, 64, 53], ⟨59, true, (120581/1000000)⟩⟩, ⟨.polynomial 11, [16, 65, 0, 66, 59], ⟨589, true, (29171/250000)⟩⟩, ⟨.polynomial 12, [10, 63, 69, 66, 55], ⟨359, true, (6769/40000)⟩⟩, ⟨.polynomial 17, [12, 47, 73, 65, 58], ⟨156, true, (4651/20000)⟩⟩, ⟨.polynomial 76, [78, 34, 39, 42, 27], ⟨36, true, (76453/500000)⟩⟩, ⟨.polynomial 77, [18, 28, 40, 75, 79], ⟨167, false, (30497/125000)⟩⟩, ⟨.polynomial 78, [80, 50, 6, 76, 38], ⟨16, true, (10153/62500)⟩⟩, ⟨.polynomial 78, [81, 51, 7, 77, 20], ⟨268, true, (12171/40000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (12171/40000)⟩, ⟨16, true, (10153/62500)⟩, ⟨167, false, (30497/125000)⟩, ⟨36, true, (76453/500000)⟩, ⟨156, true, (4651/20000)⟩, ⟨359, true, (6769/40000)⟩, ⟨589, true, (29171/250000)⟩, ⟨59, true, (120581/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨268, true, (12171/40000)⟩, ⟨16, true, (10153/62500)⟩, ⟨167, false, (30497/125000)⟩, ⟨36, true, (76453/500000)⟩, ⟨156, true, (4651/20000)⟩, ⟨359, true, (6769/40000)⟩, ⟨589, true, (29171/250000)⟩, ⟨68, true, (193977/1000000)⟩, ⟨69, true, (47603/500000)⟩, ⟨568, true, (216831/500000)⟩, ⟨468, true, (38169/125000)⟩, ⟨138, true, (210279/500000)⟩, ⟨358, true, (22669/62500)⟩, ⟨78, false, (110963/500000)⟩, ⟨68, false, (115587/500000)⟩, ⟨16, false, (178269/1000000)⟩, ⟨57, true, (382919/1000000)⟩, ⟨267, false, (180619/1000000)⟩, ⟨579, true, (108567/1000000)⟩, ⟨467, true, (11809/100000)⟩, ⟨368, true, (5701/31250)⟩, ⟨268, false, (333909/1000000)⟩, ⟨67, true, (12781/125000)⟩, ⟨236, true, (73917/500000)⟩, ⟨689, false, (119629/200000)⟩, ⟨568, false, (24641/40000)⟩, ⟨569, true, (6671/62500)⟩, ⟨168, true, (2433/6250)⟩, ⟨149, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨128, false, (25505876159/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 18, 20, 21, 24, 31, 35, 36, 37, 40, 43, 46, 47, 49, 50, 52, 60, 62, 63, 67, 68, 69, 72, 73, 77, 78, 79, 80, 81, 82] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [15, 21, 7, 37, 27], ⟨26, false, (106571/1000000)⟩⟩, ⟨.polynomial 79, [2, 37, 9, 38, 0], ⟨169, true, (224843/1000000)⟩⟩, ⟨.polynomial 80, [43, 33, 24, 2, 19], ⟨68, true, (110067/500000)⟩⟩, ⟨.polynomial 80, [17, 20, 44, 34, 25], ⟨268, false, (5059/15625)⟩⟩, ⟨.polynomial 81, [7, 35, 26, 24, 18], ⟨367, true, (71101/500000)⟩⟩, ⟨.polynomial 82, [45, 14, 44, 15, 19], ⟨456, true, (297301/1000000)⟩⟩, ⟨.polynomial 83, [46, 33, 7, 16, 20], ⟨146, true, (185589/500000)⟩⟩, ⟨.polynomial 84, [46, 34, 4, 11, 22], ⟨568, true, (490243/1000000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (490243/1000000)⟩, ⟨146, true, (185589/500000)⟩, ⟨456, true, (297301/1000000)⟩, ⟨367, true, (71101/500000)⟩, ⟨268, false, (5059/15625)⟩, ⟨68, true, (110067/500000)⟩, ⟨169, true, (224843/1000000)⟩, ⟨26, false, (106571/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [23, 33, 47, 35, 5], ⟨156, false, (334411/1000000)⟩⟩, ⟨.polynomial 85, [48, 7, 10, 35, 0], ⟨69, true, (57189/500000)⟩⟩, ⟨.polynomial 86, [49, 41, 32, 2, 24], ⟨567, true, (254247/1000000)⟩⟩, ⟨.polynomial 87, [12, 42, 33, 38, 13], ⟨68, true, (112533/500000)⟩⟩, ⟨.polynomial 87, [13, 43, 34, 39, 26], ⟨167, true, (23753/100000)⟩⟩, ⟨.polynomial 87, [27, 15, 14, 44, 35], ⟨168, false, (201927/500000)⟩⟩, ⟨.polynomial 88, [2, 12, 4, 41, 29], ⟨689, true, (533629/1000000)⟩⟩, ⟨.polynomial 88, [30, 39, 5, 42, 3], ⟨169, false, (55189/200000)⟩⟩]
def state16 : List Endpoint := [⟨169, false, (55189/200000)⟩, ⟨689, true, (533629/1000000)⟩, ⟨168, false, (201927/500000)⟩, ⟨167, true, (23753/100000)⟩, ⟨68, true, (112533/500000)⟩, ⟨567, true, (254247/1000000)⟩, ⟨69, true, (57189/500000)⟩, ⟨156, false, (334411/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [38, 1, 6, 47, 30], ⟨679, true, (282037/1000000)⟩⟩, ⟨.polynomial 90, [40, 0, 53, 12, 34], ⟨369, true, (152031/500000)⟩⟩, ⟨.polynomial 91, [55, 1, 54, 5, 35], ⟨169, true, (133761/500000)⟩⟩, ⟨.polynomial 91, [36, 3, 55, 6, 56], ⟨679, false, (149197/500000)⟩⟩, ⟨.polynomial 92, [57, 5, 56, 47, 4], ⟨268, true, (155521/500000)⟩⟩, ⟨.polynomial 92, [17, 5, 57, 48, 58], ⟨689, false, (571413/1000000)⟩⟩, ⟨.polynomial 93, [16, 3, 15, 48, 13], ⟨469, true, (71261/200000)⟩⟩, ⟨.polynomial 94, [16, 54, 42, 50, 25], ⟨468, true, (329907/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (329907/1000000)⟩, ⟨469, true, (71261/200000)⟩, ⟨689, false, (571413/1000000)⟩, ⟨268, true, (155521/500000)⟩, ⟨679, false, (149197/500000)⟩, ⟨169, true, (133761/500000)⟩, ⟨369, true, (152031/500000)⟩, ⟨679, true, (282037/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨468, true, (329907/1000000)⟩, ⟨469, true, (71261/200000)⟩, ⟨689, false, (571413/1000000)⟩, ⟨268, true, (155521/500000)⟩, ⟨679, false, (149197/500000)⟩, ⟨169, true, (133761/500000)⟩, ⟨369, true, (152031/500000)⟩, ⟨679, true, (282037/1000000)⟩, ⟨168, false, (201927/500000)⟩, ⟨167, true, (23753/100000)⟩, ⟨567, true, (254247/1000000)⟩, ⟨156, false, (334411/1000000)⟩, ⟨167, false, (30497/125000)⟩, ⟨359, true, (6769/40000)⟩, ⟨589, true, (29171/250000)⟩, ⟨138, true, (210279/500000)⟩, ⟨358, true, (22669/62500)⟩, ⟨78, false, (110963/500000)⟩, ⟨57, true, (382919/1000000)⟩, ⟨579, true, (108567/1000000)⟩, ⟨67, true, (12781/125000)⟩, ⟨569, true, (6671/62500)⟩, ⟨168, true, (2433/6250)⟩, ⟨149, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨128, false, (25505876159/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 26, 29, 30, 35, 36, 37, 40, 42, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [11, 4, 21, 9, 5], ⟨567, false, (278233/1000000)⟩⟩, ⟨.polynomial 95, [12, 5, 11, 6, 10], ⟨569, false, (107/800)⟩⟩, ⟨.polynomial 96, [13, 4, 23, 24, 7], ⟨568, false, (55897/100000)⟩⟩, ⟨.polynomial 97, [25, 10, 8, 29, 15], ⟨689, true, (34499/62500)⟩⟩, ⟨.polynomial 97, [16, 6, 9, 30, 26], ⟨679, false, (147107/500000)⟩⟩, ⟨.polynomial 98, [23, 12, 25, 24, 4], ⟨79, true, (428051/1000000)⟩⟩, ⟨.polynomial 99, [23, 1, 0, 32, 26], ⟨789, false, (249247/1000000)⟩⟩, ⟨.polynomial 100, [38, 29, 10, 22, 32], ⟨368, true, (204627/1000000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (204627/1000000)⟩, ⟨789, false, (249247/1000000)⟩, ⟨79, true, (428051/1000000)⟩, ⟨679, false, (147107/500000)⟩, ⟨689, true, (34499/62500)⟩, ⟨568, false, (55897/100000)⟩, ⟨569, false, (107/800)⟩, ⟨567, false, (278233/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [24, 4, 0, 22, 5], ⟨389, true, (200443/500000)⟩⟩, ⟨.polynomial 102, [39, 5, 9, 23, 6], ⟨489, true, (32141/200000)⟩⟩, ⟨.polynomial 103, [18, 3, 37, 6, 36], ⟨189, false, (66297/125000)⟩⟩, ⟨.polynomial 104, [24, 16, 17, 39, 9], ⟨139, true, (5499/10000)⟩⟩, ⟨.polynomial 104, [36, 10, 18, 40, 17], ⟨359, false, (23927/100000)⟩⟩, ⟨.polynomial 105, [0, 2, 4, 41, 1], ⟨589, false, (162977/1000000)⟩⟩, ⟨.polynomial 106, [43, 19, 15, 42, 37], ⟨569, true, (24733/200000)⟩⟩, ⟨.polynomial 106, [38, 13, 44, 20, 43], ⟨469, false, (407177/1000000)⟩⟩]
def state19 : List Endpoint := [⟨469, false, (407177/1000000)⟩, ⟨569, true, (24733/200000)⟩, ⟨589, false, (162977/1000000)⟩, ⟨359, false, (23927/100000)⟩, ⟨139, true, (5499/10000)⟩, ⟨189, false, (66297/125000)⟩, ⟨489, true, (32141/200000)⟩, ⟨389, true, (200443/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨469, false, (407177/1000000)⟩, ⟨569, true, (24733/200000)⟩, ⟨589, false, (162977/1000000)⟩, ⟨489, true, (32141/200000)⟩, ⟨689, true, (34499/62500)⟩, ⟨459, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 6, 12, 45] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 107, [5, 4, 3, 1, 2], ⟨469, true, (436921/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (436921/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  exact false_of_endpoints (index := areaIndex (4,6,9))
    (l := 0) (u := 1) (low := (436921/1000000)) (high := (407177/1000000))
    hstate20 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpmpmmmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmpp
