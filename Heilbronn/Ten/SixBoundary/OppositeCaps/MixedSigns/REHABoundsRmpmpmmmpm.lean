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

/-! The scalar contradiction of the HA/RE route BoundsRmpmpmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmmmpm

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  exact ht19

def seeds : List Endpoint := [⟨158, false, (206283623167/250000000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨129, false, (4820624319/8593750000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨125, false, (20519925161/25000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨123, false, (8136208383/12500000000)⟩, ⟨234, false, (8136208383/12500000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨58, false, (875997/1000000)⟩, ⟨48, false, (743887/1000000)⟩, ⟨14, false, (743887/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨34, false, (41121813093/50000000000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (50005034359/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (5122382001/50000000000)⟩, ⟨145, true, (13211/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (13325433563/25000000000)⟩, ⟨34, true, (42719782761/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43716376833/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (206283623167/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((206283623167/250000000000))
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
    cap_seed hs (4,1,8) true (743887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((743887/1000000))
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
    cap_seed hs (2,4,5) true (10305246623/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((10305246623/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (8136208383/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((8136208383/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (8136208383/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((8136208383/12500000000))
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
    cap_seed hs (0,3,5) true (218747/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218747/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41121813093/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41121813093/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (813535549/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((813535549/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (33582589591/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((33582589591/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (50005034359/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-50005034359/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (6642973573/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-6642973573/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (33179/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-33179/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5319753377/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5319753377/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.2
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 59, 34], ⟨45, true, (288447/1000000)⟩⟩, ⟨.polynomial 1, [16, 60, 56], ⟨568, false, (689997/1000000)⟩⟩, ⟨.polynomial 2, [30, 28, 27], ⟨158, true, (19301/50000)⟩⟩, ⟨.polynomial 3, [71, 61, 69, 65, 23], ⟨28, true, (103417/1000000)⟩⟩, ⟨.polynomial 4, [68, 63, 67, 65, 22], ⟨36, true, (61631/500000)⟩⟩, ⟨.polynomial 5, [66, 63, 65, 64, 23], ⟨68, true, (68551/500000)⟩⟩, ⟨.polynomial 6, [70, 46, 69, 48, 12], ⟨37, true, (1389/8000)⟩⟩, ⟨.polynomial 7, [60, 48, 59, 51, 12], ⟨235, true, (26053/100000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (26053/100000)⟩, ⟨37, true, (1389/8000)⟩, ⟨68, true, (68551/500000)⟩, ⟨36, true, (61631/500000)⟩, ⟨28, true, (103417/1000000)⟩, ⟨158, true, (19301/50000)⟩, ⟨568, false, (689997/1000000)⟩, ⟨45, true, (288447/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 48, 0, 50, 14], ⟨237, true, (21417/200000)⟩⟩, ⟨.polynomial 9, [52, 49, 51, 50, 15], ⟨137, true, (42169/200000)⟩⟩, ⟨.polynomial 10, [63, 45, 60, 54, 15], ⟨245, true, (341/1600)⟩⟩, ⟨.polynomial 11, [61, 53, 60, 54, 24], ⟨147, true, (151699/1000000)⟩⟩, ⟨.polynomial 12, [1, 39, 60, 43, 15], ⟨259, true, (109741/1000000)⟩⟩, ⟨.polynomial 13, [57, 40, 54, 44, 16], ⟨359, true, (80329/500000)⟩⟩, ⟨.polynomial 14, [64, 52, 61, 57, 26], ⟨146, true, (151699/1000000)⟩⟩, ⟨.polynomial 15, [63, 53, 62, 56, 27], ⟨156, true, (124577/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (124577/1000000)⟩, ⟨146, true, (151699/1000000)⟩, ⟨359, true, (80329/500000)⟩, ⟨259, true, (109741/1000000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨245, true, (341/1600)⟩, ⟨137, true, (42169/200000)⟩, ⟨237, true, (21417/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 55, 74, 67, 24], ⟨38, true, (28313/250000)⟩⟩, ⟨.polynomial 17, [75, 41, 11, 43, 15], ⟨78, true, (56009/500000)⟩⟩, ⟨.polynomial 18, [70, 79, 56, 85, 65, 82, 35], ⟨236, true, (24867/250000)⟩⟩, ⟨.polynomial 19, [60, 64, 46, 0, 5, 66, 23], ⟨256, true, (106689/1000000)⟩⟩, ⟨.polynomial 20, [19, 58, 79, 63, 81, 61, 39], ⟨456, true, (48249/250000)⟩⟩, ⟨.polynomial 21, [87, 51, 79, 70, 17, 54, 29], ⟨47, true, (121391/1000000)⟩⟩, ⟨.polynomial 22, [75, 47, 72, 59, 74, 52, 27], ⟨278, true, (58339/500000)⟩⟩, ⟨.polynomial 23, [88, 82, 3], ⟨25, true, (292689/1000000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (292689/1000000)⟩, ⟨278, true, (58339/500000)⟩, ⟨47, true, (121391/1000000)⟩, ⟨456, true, (48249/250000)⟩, ⟨256, true, (106689/1000000)⟩, ⟨236, true, (24867/250000)⟩, ⟨78, true, (56009/500000)⟩, ⟨38, true, (28313/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 2, 66], ⟨34, true, (24251/62500)⟩⟩, ⟨.polynomial 25, [86, 84, 4], ⟨45, true, (94749/250000)⟩⟩, ⟨.polynomial 26, [87, 83, 11], ⟨14, true, (337699/1000000)⟩⟩, ⟨.polynomial 27, [5, 9, 57], ⟨48, true, (326409/1000000)⟩⟩, ⟨.polynomial 28, [19, 77, 70], ⟨234, true, (58617/200000)⟩⟩, ⟨.polynomial 29, [2, 47], ⟨15, true, (4793/40000)⟩⟩, ⟨.polynomial 30, [1], ⟨123, true, (58617/200000)⟩⟩, ⟨.polynomial 31, [75], ⟨135, false, (721/1000)⟩⟩]
def state3 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨123, true, (58617/200000)⟩, ⟨15, true, (4793/40000)⟩, ⟨234, true, (58617/200000)⟩, ⟨48, true, (326409/1000000)⟩, ⟨14, true, (337699/1000000)⟩, ⟨45, true, (94749/250000)⟩, ⟨34, true, (24251/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 12, 91, 97, 88, 78, 59], ⟨169, true, (59377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 71, 90, 28, 91, 72, 30], ⟨568, true, (179281/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [52, 13, 93, 95, 6, 92], ⟨68, true, (71891/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 14, 94, 96, 103, 6, 27], ⟨236, true, (144799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [54, 15, 95, 97, 57, 42], ⟨346, false, (328343/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [55, 16, 96, 98, 52, 69], ⟨568, false, (24641/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [54, 68, 20, 16, 106, 9, 89], ⟨237, true, (123129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [52, 81, 88, 0, 87, 80, 74], ⟨157, true, (43787/200000)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (43787/200000)⟩, ⟨237, true, (123129/1000000)⟩, ⟨568, false, (24641/40000)⟩, ⟨346, false, (328343/500000)⟩, ⟨236, true, (144799/1000000)⟩, ⟨68, true, (71891/500000)⟩, ⟨568, true, (179281/500000)⟩, ⟨169, true, (59377/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 78, 87, 4, 27, 26, 67], ⟨569, true, (52529/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [53, 79, 88, 5, 18, 78, 66], ⟨678, true, (96383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [52, 72, 19, 91, 18, 16, 100], ⟨57, true, (365499/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [53, 73, 20, 92, 108, 104, 8], ⟨67, true, (20051/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [54, 74, 21, 93, 24, 23, 10], ⟨567, true, (39537/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [52, 12, 90, 92, 6, 35, 81], ⟨367, true, (29729/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [53, 13, 91, 93, 95, 34, 75], ⟨467, true, (102731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [53, 80, 87, 89, 22, 110], ⟨37, true, (91403/500000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (91403/500000)⟩, ⟨467, true, (102731/1000000)⟩, ⟨367, true, (29729/250000)⟩, ⟨567, true, (39537/250000)⟩, ⟨67, true, (20051/200000)⟩, ⟨57, true, (365499/1000000)⟩, ⟨678, true, (96383/1000000)⟩, ⟨569, true, (52529/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨37, true, (91403/500000)⟩, ⟨467, true, (102731/1000000)⟩, ⟨367, true, (29729/250000)⟩, ⟨567, true, (39537/250000)⟩, ⟨67, true, (20051/200000)⟩, ⟨57, true, (365499/1000000)⟩, ⟨678, true, (96383/1000000)⟩, ⟨569, true, (52529/500000)⟩, ⟨157, true, (43787/200000)⟩, ⟨568, false, (24641/40000)⟩, ⟨346, false, (328343/500000)⟩, ⟨236, true, (144799/1000000)⟩, ⟨68, true, (71891/500000)⟩, ⟨169, true, (59377/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (58617/200000)⟩, ⟨15, true, (4793/40000)⟩, ⟨234, true, (58617/200000)⟩, ⟨45, true, (94749/250000)⟩, ⟨25, true, (292689/1000000)⟩, ⟨47, true, (121391/1000000)⟩, ⟨38, true, (28313/250000)⟩, ⟨156, true, (124577/1000000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨158, false, (206283623167/250000000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨125, false, (20519925161/25000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨234, false, (8136208383/12500000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13325433563/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 24, 26, 31, 32, 34, 36, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 66, 67, 68, 70, 71, 73, 74, 75, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 102, 104, 105, 106, 107, 109, 111, 113, 116] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [31, 49, 54, 56, 15, 63, 61], ⟨127, true, (349683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [11, 2, 3, 57, 24, 48, 8], ⟨579, true, (105291/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [29, 45, 48, 26, 19, 17, 66], ⟨237, true, (35757/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [12, 9, 47, 6, 71, 15], ⟨78, true, (130289/1000000)⟩⟩, ⟨.polynomial 32, [8, 10], ⟨58, true, (10992/15625)⟩⟩, ⟨.polynomial 33, [5, 25, 61], ⟨34, true, (397197/1000000)⟩⟩, ⟨.polynomial 34, [26, 2, 52], ⟨48, true, (8617/25000)⟩⟩, ⟨.polynomial 35, [4, 69, 63], ⟨234, true, (82257/250000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (82257/250000)⟩, ⟨48, true, (8617/25000)⟩, ⟨34, true, (397197/1000000)⟩, ⟨58, true, (10992/15625)⟩, ⟨78, true, (130289/1000000)⟩, ⟨237, true, (35757/250000)⟩, ⟨579, true, (105291/1000000)⟩, ⟨127, true, (349683/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [19, 68, 60], ⟨123, true, (330799/1000000)⟩⟩, ⟨.polynomial 37, [69, 68, 22], ⟨129, true, (152377/500000)⟩⟩, ⟨.polynomial 3, [83, 5, 29, 31, 50], ⟨28, true, (22531/200000)⟩⟩, ⟨.polynomial 4, [5, 80, 82, 81, 49], ⟨36, true, (131073/1000000)⟩⟩, ⟨.polynomial 5, [82, 7, 5, 81, 50], ⟨68, true, (73847/500000)⟩⟩, ⟨.polynomial 7, [5, 68, 4, 71, 43], ⟨235, true, (38477/125000)⟩⟩, ⟨.polynomial 38, [0, 59, 75, 37, 28], ⟨259, true, (7223/62500)⟩⟩, ⟨.polynomial 39, [6, 60, 5, 70, 48], ⟨139, true, (117399/500000)⟩⟩]
def state7 : List Endpoint := [⟨139, true, (117399/500000)⟩, ⟨259, true, (7223/62500)⟩, ⟨235, true, (38477/125000)⟩, ⟨68, true, (73847/500000)⟩, ⟨36, true, (131073/1000000)⟩, ⟨28, true, (22531/200000)⟩, ⟨129, true, (152377/500000)⟩, ⟨123, true, (330799/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [73, 61, 0, 66, 30], ⟨149, true, (111497/1000000)⟩⟩, ⟨.polynomial 16, [6, 70, 12, 81, 49], ⟨38, true, (14681/125000)⟩⟩, ⟨.polynomial 17, [13, 24, 5, 62, 27], ⟨78, true, (33091/250000)⟩⟩, ⟨.polynomial 19, [74, 78, 64, 30, 42, 79, 48], ⟨256, true, (56399/500000)⟩⟩, ⟨.polynomial 41, [78, 19, 70, 17, 75, 82, 50], ⟨257, true, (191131/1000000)⟩⟩, ⟨.polynomial 42, [84, 44, 4, 7, 11, 79, 35], ⟨249, true, (14191/50000)⟩⟩, ⟨.polynomial 20, [40, 74, 91, 79, 92, 77, 61], ⟨456, true, (205933/1000000)⟩⟩, ⟨.polynomial 21, [42, 69, 18, 85, 12, 72, 55], ⟨47, true, (62523/500000)⟩⟩]
def state8 : List Endpoint := [⟨47, true, (62523/500000)⟩, ⟨456, true, (205933/1000000)⟩, ⟨249, true, (14191/50000)⟩, ⟨257, true, (191131/1000000)⟩, ⟨256, true, (56399/500000)⟩, ⟨78, true, (33091/250000)⟩, ⟨38, true, (14681/125000)⟩, ⟨149, true, (111497/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [16, 67, 87, 75, 15, 70, 54], ⟨278, true, (12759/100000)⟩⟩, ⟨.polynomial 23, [97, 94, 5], ⟨25, true, (149399/500000)⟩⟩, ⟨.polynomial 43, [14, 93, 78], ⟨13, true, (317073/1000000)⟩⟩, ⟨.polynomial 25, [97, 96, 4], ⟨45, true, (391933/1000000)⟩⟩, ⟨.polynomial 27, [4, 9, 74], ⟨48, true, (35041/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [71, 9, 98, 101, 95, 19, 74], ⟨169, true, (1529/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [71, 89, 95, 102, 35, 9, 28], ⟨567, true, (167101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 83, 98, 19, 12, 82, 74], ⟨678, true, (1541/15625)⟩⟩]
def state9 : List Endpoint := [⟨678, true, (1541/15625)⟩, ⟨567, true, (167101/1000000)⟩, ⟨169, true, (1529/12500)⟩, ⟨48, true, (35041/100000)⟩, ⟨45, true, (391933/1000000)⟩, ⟨13, true, (317073/1000000)⟩, ⟨25, true, (149399/500000)⟩, ⟨278, true, (12759/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨678, true, (1541/15625)⟩, ⟨567, true, (167101/1000000)⟩, ⟨169, true, (1529/12500)⟩, ⟨48, true, (35041/100000)⟩, ⟨45, true, (391933/1000000)⟩, ⟨13, true, (317073/1000000)⟩, ⟨25, true, (149399/500000)⟩, ⟨278, true, (12759/100000)⟩, ⟨47, true, (62523/500000)⟩, ⟨456, true, (205933/1000000)⟩, ⟨249, true, (14191/50000)⟩, ⟨38, true, (14681/125000)⟩, ⟨259, true, (7223/62500)⟩, ⟨235, true, (38477/125000)⟩, ⟨123, true, (330799/1000000)⟩, ⟨234, true, (82257/250000)⟩, ⟨58, true, (10992/15625)⟩, ⟨237, true, (35757/250000)⟩, ⟨157, true, (43787/200000)⟩, ⟨568, false, (24641/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨15, true, (4793/40000)⟩, ⟨156, true, (124577/1000000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨158, false, (206283623167/250000000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨125, false, (20519925161/25000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨234, false, (8136208383/12500000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13325433563/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 18, 23, 24, 27, 29, 40, 41, 46, 48, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [38, 9, 68, 69, 3, 16], ⟨68, true, (148501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [39, 10, 69, 70, 73, 16, 14], ⟨236, true, (156527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [38, 58, 64, 19, 14, 25, 49], ⟨579, true, (105891/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [37, 49, 10, 65, 9, 7, 19], ⟨57, true, (374877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [38, 50, 11, 66, 75, 73, 3], ⟨67, true, (10093/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [36, 54, 59, 61, 19, 68, 66], ⟨127, true, (186213/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 49, 52, 30, 21, 20, 70], ⟨237, true, (152237/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 50, 51, 25, 77, 12, 18], ⟨37, true, (37357/200000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (37357/200000)⟩, ⟨237, true, (152237/1000000)⟩, ⟨127, true, (186213/500000)⟩, ⟨67, true, (10093/100000)⟩, ⟨57, true, (374877/1000000)⟩, ⟨579, true, (105891/1000000)⟩, ⟨236, true, (156527/1000000)⟩, ⟨68, true, (148501/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [27, 8, 52, 9, 24, 7], ⟨78, true, (27009/200000)⟩⟩, ⟨.polynomial 32, [4, 9], ⟨58, true, (176601/250000)⟩⟩, ⟨.polynomial 33, [2, 18, 66], ⟨34, true, (404831/1000000)⟩⟩, ⟨.polynomial 34, [19, 2, 57], ⟨48, true, (353091/1000000)⟩⟩, ⟨.polynomial 35, [5, 74, 68], ⟨234, true, (338237/1000000)⟩⟩, ⟨.polynomial 36, [11, 73, 65], ⟨123, true, (342527/1000000)⟩⟩, ⟨.polynomial 37, [74, 73, 16], ⟨129, true, (1927/6250)⟩⟩, ⟨.polynomial 3, [87, 5, 21, 26, 55], ⟨28, true, (28797/250000)⟩⟩]
def state11 : List Endpoint := [⟨28, true, (28797/250000)⟩, ⟨129, true, (1927/6250)⟩, ⟨123, true, (342527/1000000)⟩, ⟨234, true, (338237/1000000)⟩, ⟨48, true, (353091/1000000)⟩, ⟨34, true, (404831/1000000)⟩, ⟨58, true, (176601/250000)⟩, ⟨78, true, (27009/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [5, 84, 86, 85, 54], ⟨36, true, (132149/1000000)⟩⟩, ⟨.polynomial 5, [86, 7, 5, 85, 55], ⟨68, true, (14929/100000)⟩⟩, ⟨.polynomial 7, [5, 73, 4, 76, 48], ⟨235, true, (12689/40000)⟩⟩, ⟨.polynomial 44, [23, 64, 40, 66, 47], ⟨59, true, (101449/1000000)⟩⟩, ⟨.polynomial 45, [10, 67, 0, 68, 58], ⟨589, true, (14229/125000)⟩⟩, ⟨.polynomial 39, [7, 66, 6, 76, 54], ⟨139, true, (59609/250000)⟩⟩, ⟨.polynomial 40, [79, 67, 0, 72, 42], ⟨149, true, (112163/1000000)⟩⟩, ⟨.polynomial 16, [7, 76, 13, 87, 55], ⟨38, true, (59317/500000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (59317/500000)⟩, ⟨149, true, (112163/1000000)⟩, ⟨139, true, (59609/250000)⟩, ⟨589, true, (14229/125000)⟩, ⟨59, true, (101449/1000000)⟩, ⟨235, true, (12689/40000)⟩, ⟨68, true, (14929/100000)⟩, ⟨36, true, (132149/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [14, 24, 6, 68, 43], ⟨78, true, (135631/1000000)⟩⟩, ⟨.polynomial 46, [35, 70, 10, 72, 51], ⟨259, true, (117383/1000000)⟩⟩, ⟨.polynomial 19, [81, 85, 71, 24, 49, 86, 55], ⟨256, true, (114379/1000000)⟩⟩, ⟨.polynomial 41, [85, 21, 77, 20, 82, 89, 57], ⟨257, true, (199843/1000000)⟩⟩, ⟨.polynomial 42, [91, 51, 5, 9, 13, 86, 48], ⟨249, true, (71737/250000)⟩⟩, ⟨.polynomial 20, [33, 81, 97, 86, 98, 84, 68], ⟨456, true, (103891/500000)⟩⟩, ⟨.polynomial 21, [36, 76, 20, 92, 14, 79, 62], ⟨47, true, (2527/20000)⟩⟩, ⟨.polynomial 47, [84, 98, 21, 83, 7, 53, 71], ⟨168, true, (60813/500000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (60813/500000)⟩, ⟨47, true, (2527/20000)⟩, ⟨456, true, (103891/500000)⟩, ⟨249, true, (71737/250000)⟩, ⟨257, true, (199843/1000000)⟩, ⟨256, true, (114379/1000000)⟩, ⟨259, true, (117383/1000000)⟩, ⟨78, true, (135631/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨168, true, (60813/500000)⟩, ⟨47, true, (2527/20000)⟩, ⟨456, true, (103891/500000)⟩, ⟨249, true, (71737/250000)⟩, ⟨257, true, (199843/1000000)⟩, ⟨256, true, (114379/1000000)⟩, ⟨259, true, (117383/1000000)⟩, ⟨78, true, (135631/1000000)⟩, ⟨38, true, (59317/500000)⟩, ⟨589, true, (14229/125000)⟩, ⟨59, true, (101449/1000000)⟩, ⟨235, true, (12689/40000)⟩, ⟨36, true, (132149/1000000)⟩, ⟨129, true, (1927/6250)⟩, ⟨123, true, (342527/1000000)⟩, ⟨234, true, (338237/1000000)⟩, ⟨58, true, (176601/250000)⟩, ⟨237, true, (152237/1000000)⟩, ⟨57, true, (374877/1000000)⟩, ⟨579, true, (105891/1000000)⟩, ⟨169, true, (1529/12500)⟩, ⟨568, false, (24641/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨15, true, (4793/40000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨125, false, (20519925161/25000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨234, false, (8136208383/12500000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 17, 18, 19, 22, 25, 28, 29, 34, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 48, [16, 20, 9, 67, 10, 0, 37], ⟨156, true, (124809/1000000)⟩⟩, ⟨.polynomial 22, [16, 44, 64, 52, 15, 47, 31], ⟨278, true, (129833/1000000)⟩⟩, ⟨.polynomial 23, [72, 70, 7], ⟨25, true, (300379/1000000)⟩⟩, ⟨.polynomial 25, [72, 71, 5], ⟨45, true, (196891/500000)⟩⟩, ⟨.polynomial 27, [5, 11, 50], ⟨48, true, (354981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [47, 10, 73, 75, 71, 18, 50], ⟨169, true, (61407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [47, 65, 71, 76, 24, 10, 25], ⟨567, true, (85359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [46, 59, 74, 19, 14, 58, 50], ⟨678, true, (99091/1000000)⟩⟩]
def state14 : List Endpoint := [⟨678, true, (99091/1000000)⟩, ⟨567, true, (85359/500000)⟩, ⟨169, true, (61407/500000)⟩, ⟨48, true, (354981/1000000)⟩, ⟨45, true, (196891/500000)⟩, ⟨25, true, (300379/1000000)⟩, ⟨278, true, (129833/1000000)⟩, ⟨156, true, (124809/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [46, 10, 76, 77, 3, 24], ⟨68, true, (37389/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [47, 11, 77, 78, 80, 24, 20], ⟨236, true, (3183/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [46, 66, 72, 27, 16, 34, 57], ⟨579, true, (2123/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [45, 57, 9, 73, 8, 7, 27], ⟨57, true, (377023/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [46, 58, 10, 74, 82, 81, 3], ⟨67, true, (2527/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [44, 62, 67, 69, 27, 76, 74], ⟨127, true, (47333/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [41, 57, 60, 39, 29, 28, 78], ⟨237, true, (77427/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [36, 7, 59, 8, 31, 6], ⟨78, true, (136207/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (136207/1000000)⟩, ⟨237, true, (77427/500000)⟩, ⟨127, true, (47333/125000)⟩, ⟨67, true, (2527/25000)⟩, ⟨57, true, (377023/1000000)⟩, ⟨579, true, (2123/20000)⟩, ⟨236, true, (3183/20000)⟩, ⟨68, true, (37389/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 32, [3, 8], ⟨58, true, (707021/1000000)⟩⟩, ⟨.polynomial 34, [18, 1, 63], ⟨48, true, (355557/1000000)⟩⟩, ⟨.polynomial 35, [3, 80, 74], ⟨234, true, (170427/500000)⟩⟩, ⟨.polynomial 36, [9, 79, 71], ⟨123, true, (6903/20000)⟩⟩, ⟨.polynomial 37, [80, 79, 14], ⟨129, true, (154407/500000)⟩⟩, ⟨.polynomial 3, [92, 4, 18, 29, 61], ⟨28, true, (115873/1000000)⟩⟩, ⟨.polynomial 5, [91, 5, 4, 90, 60], ⟨68, true, (37431/250000)⟩⟩, ⟨.polynomial 7, [4, 78, 3, 81, 53], ⟨235, true, (319671/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (319671/1000000)⟩, ⟨68, true, (37431/250000)⟩, ⟨28, true, (115873/1000000)⟩, ⟨129, true, (154407/500000)⟩, ⟨123, true, (6903/20000)⟩, ⟨234, true, (170427/500000)⟩, ⟨48, true, (355557/1000000)⟩, ⟨58, true, (707021/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [20, 69, 47, 71, 52], ⟨59, true, (20363/200000)⟩⟩, ⟨.polynomial 45, [8, 72, 0, 73, 63], ⟨589, true, (11397/100000)⟩⟩, ⟨.polynomial 39, [6, 71, 5, 81, 59], ⟨139, true, (239053/1000000)⟩⟩, ⟨.polynomial 40, [84, 72, 0, 77, 49], ⟨149, true, (28069/250000)⟩⟩, ⟨.polynomial 16, [6, 81, 11, 92, 60], ⟨38, true, (23787/200000)⟩⟩, ⟨.polynomial 17, [12, 21, 6, 73, 50], ⟨78, true, (136331/1000000)⟩⟩, ⟨.polynomial 46, [33, 75, 9, 77, 56], ⟨259, true, (118101/1000000)⟩⟩, ⟨.polynomial 49, [12, 99, 89, 101, 7, 100, 66], ⟨36, true, (414/3125)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (414/3125)⟩, ⟨259, true, (118101/1000000)⟩, ⟨78, true, (136331/1000000)⟩, ⟨38, true, (23787/200000)⟩, ⟨149, true, (28069/250000)⟩, ⟨139, true, (239053/1000000)⟩, ⟨589, true, (11397/100000)⟩, ⟨59, true, (20363/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, true, (414/3125)⟩, ⟨259, true, (118101/1000000)⟩, ⟨78, true, (136331/1000000)⟩, ⟨38, true, (23787/200000)⟩, ⟨149, true, (28069/250000)⟩, ⟨589, true, (11397/100000)⟩, ⟨59, true, (20363/200000)⟩, ⟨235, true, (319671/1000000)⟩, ⟨28, true, (115873/1000000)⟩, ⟨129, true, (154407/500000)⟩, ⟨123, true, (6903/20000)⟩, ⟨234, true, (170427/500000)⟩, ⟨58, true, (707021/1000000)⟩, ⟨237, true, (77427/500000)⟩, ⟨127, true, (47333/125000)⟩, ⟨57, true, (377023/1000000)⟩, ⟨579, true, (2123/20000)⟩, ⟨236, true, (3183/20000)⟩, ⟨169, true, (61407/500000)⟩, ⟨45, true, (196891/500000)⟩, ⟨25, true, (300379/1000000)⟩, ⟨156, true, (124809/1000000)⟩, ⟨568, false, (24641/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨15, true, (4793/40000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨234, false, (8136208383/12500000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 26, 28, 29, 31, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [55, 59, 45, 17, 25, 60, 30], ⟨256, true, (114733/1000000)⟩⟩, ⟨.polynomial 41, [59, 15, 51, 14, 56, 63, 32], ⟨257, true, (202247/1000000)⟩⟩, ⟨.polynomial 42, [65, 27, 6, 9, 11, 60, 25], ⟨249, true, (28757/100000)⟩⟩, ⟨.polynomial 20, [22, 55, 71, 60, 72, 58, 42], ⟨456, true, (104023/500000)⟩⟩, ⟨.polynomial 21, [24, 50, 16, 66, 12, 53, 37], ⟨47, true, (5067/40000)⟩⟩, ⟨.polynomial 47, [58, 72, 17, 57, 8, 26, 45], ⟨168, true, (60883/500000)⟩⟩, ⟨.polynomial 48, [18, 24, 11, 73, 12, 0, 43], ⟨156, true, (1003/8000)⟩⟩, ⟨.polynomial 22, [18, 50, 70, 58, 17, 53, 38], ⟨278, true, (26079/200000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (26079/200000)⟩, ⟨156, true, (1003/8000)⟩, ⟨168, true, (60883/500000)⟩, ⟨47, true, (5067/40000)⟩, ⟨456, true, (104023/500000)⟩, ⟨249, true, (28757/100000)⟩, ⟨257, true, (202247/1000000)⟩, ⟨256, true, (114733/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [78, 76, 7], ⟨25, true, (300733/1000000)⟩⟩, ⟨.polynomial 25, [78, 77, 5], ⟨45, true, (197023/500000)⟩⟩, ⟨.polynomial 27, [5, 12, 56], ⟨48, true, (178003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [53, 10, 79, 81, 77, 20, 56], ⟨169, true, (61441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [53, 71, 77, 82, 27, 10, 28], ⟨567, true, (171697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [52, 65, 80, 13, 15, 64, 56], ⟨678, true, (99191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [52, 10, 82, 83, 3, 26], ⟨68, true, (37447/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 11, 83, 84, 86, 26, 22], ⟨236, true, (159863/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (159863/1000000)⟩, ⟨68, true, (37447/250000)⟩, ⟨678, true, (99191/1000000)⟩, ⟨567, true, (171697/1000000)⟩, ⟨169, true, (61441/500000)⟩, ⟨48, true, (178003/500000)⟩, ⟨45, true, (197023/500000)⟩, ⟨25, true, (300733/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [52, 72, 78, 29, 17, 41, 63], ⟨579, true, (106253/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [51, 63, 9, 79, 8, 7, 29], ⟨57, true, (377477/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [52, 64, 10, 80, 88, 87, 3], ⟨67, true, (101113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 68, 73, 75, 29, 82, 80], ⟨127, true, (23699/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [48, 63, 66, 46, 31, 30, 84], ⟨237, true, (155509/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [43, 7, 65, 8, 33, 6], ⟨78, true, (17057/125000)⟩⟩, ⟨.polynomial 32, [3, 8], ⟨58, true, (353577/500000)⟩⟩, ⟨.polynomial 34, [18, 1, 69], ⟨48, true, (356131/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (356131/1000000)⟩, ⟨58, true, (353577/500000)⟩, ⟨78, true, (17057/125000)⟩, ⟨237, true, (155509/1000000)⟩, ⟨127, true, (23699/62500)⟩, ⟨67, true, (101113/1000000)⟩, ⟨57, true, (377477/1000000)⟩, ⟨579, true, (106253/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨48, true, (356131/1000000)⟩, ⟨58, true, (353577/500000)⟩, ⟨237, true, (155509/1000000)⟩, ⟨127, true, (23699/62500)⟩, ⟨57, true, (377477/1000000)⟩, ⟨579, true, (106253/1000000)⟩, ⟨236, true, (159863/1000000)⟩, ⟨678, true, (99191/1000000)⟩, ⟨169, true, (61441/500000)⟩, ⟨45, true, (197023/500000)⟩, ⟨25, true, (300733/1000000)⟩, ⟨156, true, (1003/8000)⟩, ⟨249, true, (28757/100000)⟩, ⟨38, true, (23787/200000)⟩, ⟨568, false, (24641/40000)⟩, ⟨15, true, (4793/40000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨149, false, (29321/62500)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨345, false, (5857026427/12500000000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨234, false, (8136208383/12500000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (5319753377/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 4, 6, 7, 8, 10, 12, 14, 15, 17, 21, 27, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 35, [2, 53, 47], ⟨234, true, (341509/1000000)⟩⟩, ⟨.polynomial 36, [7, 52, 44], ⟨123, true, (345863/1000000)⟩⟩, ⟨.polynomial 37, [53, 52, 10], ⟨129, true, (154441/500000)⟩⟩, ⟨.polynomial 3, [65, 4, 13, 16, 34], ⟨28, true, (116039/1000000)⟩⟩, ⟨.polynomial 5, [64, 5, 4, 63, 33], ⟨68, true, (2341/15625)⟩⟩, ⟨.polynomial 7, [4, 51, 3, 54, 27], ⟨235, true, (320301/1000000)⟩⟩, ⟨.polynomial 44, [15, 42, 21, 44, 26], ⟨59, true, (25467/250000)⟩⟩, ⟨.polynomial 45, [8, 45, 0, 46, 36], ⟨589, true, (28499/250000)⟩⟩]
def state21 : List Endpoint := [⟨589, true, (28499/250000)⟩, ⟨59, true, (25467/250000)⟩, ⟨235, true, (320301/1000000)⟩, ⟨68, true, (2341/15625)⟩, ⟨28, true, (116039/1000000)⟩, ⟨129, true, (154441/500000)⟩, ⟨123, true, (345863/1000000)⟩, ⟨234, true, (341509/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [4, 52, 9, 63, 32], ⟨38, true, (59503/500000)⟩⟩, ⟨.polynomial 17, [10, 16, 4, 44, 23], ⟨78, true, (136483/1000000)⟩⟩, ⟨.polynomial 46, [22, 46, 7, 48, 28], ⟨259, true, (59119/500000)⟩⟩, ⟨.polynomial 49, [10, 70, 60, 72, 5, 71, 37], ⟨36, true, (132661/1000000)⟩⟩, ⟨.polynomial 19, [58, 62, 48, 18, 28, 63, 33], ⟨256, true, (114829/1000000)⟩⟩, ⟨.polynomial 41, [62, 16, 54, 15, 59, 66, 35], ⟨257, true, (101257/500000)⟩⟩, ⟨.polynomial 20, [23, 57, 73, 62, 74, 60, 44], ⟨456, true, (52021/250000)⟩⟩, ⟨.polynomial 21, [25, 52, 16, 68, 11, 55, 39], ⟨47, true, (126749/1000000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (126749/1000000)⟩, ⟨456, true, (52021/250000)⟩, ⟨257, true, (101257/500000)⟩, ⟨256, true, (114829/1000000)⟩, ⟨36, true, (132661/1000000)⟩, ⟨259, true, (59119/500000)⟩, ⟨78, true, (136483/1000000)⟩, ⟨38, true, (59503/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 47, [60, 74, 17, 59, 7, 27, 47], ⟨168, true, (121867/1000000)⟩⟩, ⟨.polynomial 48, [18, 25, 9, 75, 10, 0, 45], ⟨156, true, (125471/1000000)⟩⟩, ⟨.polynomial 22, [17, 52, 72, 60, 16, 55, 40], ⟨278, true, (130541/1000000)⟩⟩, ⟨.polynomial 23, [80, 78, 6], ⟨25, true, (300829/1000000)⟩⟩, ⟨.polynomial 25, [80, 79, 5], ⟨45, true, (98521/250000)⟩⟩, ⟨.polynomial 27, [5, 11, 58], ⟨48, true, (44529/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 9, 81, 83, 79, 19, 58], ⟨169, true, (30723/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 73, 79, 84, 27, 9, 28], ⟨567, true, (42973/250000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (42973/250000)⟩, ⟨169, true, (30723/250000)⟩, ⟨48, true, (44529/125000)⟩, ⟨45, true, (98521/250000)⟩, ⟨25, true, (300829/1000000)⟩, ⟨278, true, (130541/1000000)⟩, ⟨156, true, (125471/1000000)⟩, ⟨168, true, (121867/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 67, 82, 12, 14, 66, 58], ⟨678, true, (24803/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [54, 10, 84, 85, 3, 26], ⟨68, true, (74919/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 11, 85, 86, 88, 25, 20], ⟨236, true, (32009/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [54, 74, 80, 29, 16, 43, 65], ⟨579, true, (3321/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [53, 65, 9, 81, 8, 7, 29], ⟨57, true, (377587/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [54, 66, 10, 82, 90, 89, 3], ⟨67, true, (101121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [53, 70, 75, 77, 28, 84, 82], ⟨127, true, (189663/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 65, 68, 48, 30, 29, 86], ⟨237, true, (155681/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (155681/1000000)⟩, ⟨127, true, (189663/500000)⟩, ⟨67, true, (101121/1000000)⟩, ⟨57, true, (377587/1000000)⟩, ⟨579, true, (3321/31250)⟩, ⟨236, true, (32009/200000)⟩, ⟨68, true, (74919/500000)⟩, ⟨678, true, (24803/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨237, true, (155681/1000000)⟩, ⟨127, true, (189663/500000)⟩, ⟨67, true, (101121/1000000)⟩, ⟨57, true, (377587/1000000)⟩, ⟨579, true, (3321/31250)⟩, ⟨236, true, (32009/200000)⟩, ⟨68, true, (74919/500000)⟩, ⟨678, true, (24803/250000)⟩, ⟨567, true, (42973/250000)⟩, ⟨169, true, (30723/250000)⟩, ⟨45, true, (98521/250000)⟩, ⟨25, true, (300829/1000000)⟩, ⟨156, true, (125471/1000000)⟩, ⟨47, true, (126749/1000000)⟩, ⟨38, true, (59503/500000)⟩, ⟨58, true, (353577/500000)⟩, ⟨568, false, (24641/40000)⟩, ⟨15, true, (4793/40000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨29, false, (813535549/1562500000)⟩, ⟨25, false, (33582589591/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13211/100000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 23, 33, 46, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [16, 7, 34, 8, 15, 6], ⟨78, true, (136509/1000000)⟩⟩, ⟨.polynomial 32, [3, 8], ⟨58, true, (707183/1000000)⟩⟩, ⟨.polynomial 34, [15, 1, 38], ⟨48, true, (178129/500000)⟩⟩, ⟨.polynomial 35, [3, 54, 49], ⟨234, true, (341681/1000000)⟩⟩, ⟨.polynomial 36, [9, 54, 46], ⟨123, true, (69209/200000)⟩⟩, ⟨.polynomial 37, [55, 54, 14], ⟨129, true, (77223/250000)⟩⟩, ⟨.polynomial 3, [66, 4, 17, 20, 36], ⟨28, true, (116079/1000000)⟩⟩, ⟨.polynomial 5, [65, 5, 4, 64, 35], ⟨68, true, (74923/500000)⟩⟩]
def state25 : List Endpoint := [⟨68, true, (74923/500000)⟩, ⟨28, true, (116079/1000000)⟩, ⟨129, true, (77223/250000)⟩, ⟨123, true, (69209/200000)⟩, ⟨234, true, (341681/1000000)⟩, ⟨48, true, (178129/500000)⟩, ⟨58, true, (707183/1000000)⟩, ⟨78, true, (136509/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 7, [4, 53, 3, 56, 31], ⟨235, true, (64093/200000)⟩⟩, ⟨.polynomial 44, [19, 44, 26, 46, 30], ⟨59, true, (163/1600)⟩⟩, ⟨.polynomial 45, [8, 47, 0, 48, 38], ⟨589, true, (57001/500000)⟩⟩, ⟨.polynomial 16, [4, 54, 9, 64, 35], ⟨38, true, (119023/1000000)⟩⟩, ⟨.polynomial 17, [10, 19, 4, 46, 28], ⟨78, true, (27303/200000)⟩⟩, ⟨.polynomial 49, [9, 70, 61, 72, 4, 71, 39], ⟨36, true, (132709/1000000)⟩⟩, ⟨.polynomial 19, [59, 63, 49, 19, 32, 64, 36], ⟨256, true, (114853/1000000)⟩⟩, ⟨.polynomial 41, [63, 16, 55, 15, 60, 66, 38], ⟨257, true, (101293/500000)⟩⟩]
def state26 : List Endpoint := [⟨257, true, (101293/500000)⟩, ⟨256, true, (114853/1000000)⟩, ⟨36, true, (132709/1000000)⟩, ⟨78, true, (27303/200000)⟩, ⟨38, true, (119023/1000000)⟩, ⟨589, true, (57001/500000)⟩, ⟨59, true, (163/1600)⟩, ⟨235, true, (64093/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [26, 58, 73, 63, 74, 61, 45], ⟨456, true, (208089/1000000)⟩⟩, ⟨.polynomial 21, [28, 53, 15, 68, 10, 56, 41], ⟨47, true, (126767/1000000)⟩⟩, ⟨.polynomial 47, [61, 74, 16, 60, 6, 30, 48], ⟨168, true, (60943/500000)⟩⟩, ⟨.polynomial 48, [17, 28, 8, 75, 9, 0, 46], ⟨156, true, (125487/1000000)⟩⟩, ⟨.polynomial 22, [16, 53, 72, 61, 15, 56, 43], ⟨278, true, (130579/1000000)⟩⟩, ⟨.polynomial 23, [80, 78, 6], ⟨25, true, (300853/1000000)⟩⟩, ⟨.polynomial 25, [80, 79, 5], ⟨45, true, (394089/1000000)⟩⟩, ⟨.polynomial 27, [5, 10, 59], ⟨48, true, (178141/500000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (178141/500000)⟩, ⟨45, true, (394089/1000000)⟩, ⟨25, true, (300853/1000000)⟩, ⟨278, true, (130579/1000000)⟩, ⟨156, true, (125487/1000000)⟩, ⟨168, true, (60943/500000)⟩, ⟨47, true, (126767/1000000)⟩, ⟨456, true, (208089/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 9, 81, 83, 79, 18, 59], ⟨169, true, (122893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 74, 79, 84, 28, 9, 29], ⟨567, true, (171937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [55, 68, 82, 12, 13, 67, 59], ⟨678, true, (99217/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [55, 10, 84, 85, 3, 25], ⟨68, true, (149849/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 11, 85, 86, 88, 24, 19], ⟨236, true, (40023/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [54, 65, 8, 80, 88, 87, 1], ⟨67, true, (50561/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 63, 66, 49, 26, 25, 83], ⟨237, true, (6229/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [47, 4, 65, 5, 29, 3], ⟨78, true, (136521/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (136521/1000000)⟩, ⟨237, true, (6229/40000)⟩, ⟨67, true, (50561/500000)⟩, ⟨236, true, (40023/250000)⟩, ⟨68, true, (149849/1000000)⟩, ⟨678, true, (99217/1000000)⟩, ⟨567, true, (171937/1000000)⟩, ⟨169, true, (122893/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨78, true, (136521/1000000)⟩, ⟨237, true, (6229/40000)⟩, ⟨67, true, (50561/500000)⟩, ⟨236, true, (40023/250000)⟩, ⟨678, true, (99217/1000000)⟩, ⟨169, true, (122893/1000000)⟩, ⟨45, true, (394089/1000000)⟩, ⟨25, true, (300853/1000000)⟩, ⟨156, true, (125487/1000000)⟩, ⟨47, true, (126767/1000000)⟩, ⟨38, true, (119023/1000000)⟩, ⟨568, false, (24641/40000)⟩, ⟨15, true, (4793/40000)⟩, ⟨359, true, (80329/500000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨148, false, (743887/1000000)⟩, ⟨145, false, (29321/62500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86789/100000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨89, false, (875997/1000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨13, false, (162723049589/250000000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33179/62500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (33179/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 7, 9, 10, 12, 14, 20, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [2, 4], ⟨58, true, (707189/1000000)⟩⟩, ⟨.polynomial 34, [10, 1, 30], ⟨48, true, (5567/15625)⟩⟩, ⟨.polynomial 35, [3, 45, 40], ⟨234, true, (13669/40000)⟩⟩, ⟨.polynomial 36, [6, 45, 37], ⟨123, true, (86523/250000)⟩⟩, ⟨.polynomial 37, [46, 45, 9], ⟨129, true, (308893/1000000)⟩⟩, ⟨.polynomial 3, [55, 4, 12, 15, 30], ⟨28, true, (116089/1000000)⟩⟩, ⟨.polynomial 5, [54, 5, 4, 53, 29], ⟨68, true, (149851/1000000)⟩⟩, ⟨.polynomial 7, [4, 44, 3, 47, 25], ⟨235, true, (320507/1000000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (320507/1000000)⟩, ⟨68, true, (149851/1000000)⟩, ⟨28, true, (116089/1000000)⟩, ⟨129, true, (308893/1000000)⟩, ⟨123, true, (86523/250000)⟩, ⟨234, true, (13669/40000)⟩, ⟨48, true, (5567/15625)⟩, ⟨58, true, (707189/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [14, 36, 20, 38, 24], ⟨59, true, (25469/250000)⟩⟩, ⟨.polynomial 45, [8, 39, 0, 40, 32], ⟨589, true, (114003/1000000)⟩⟩, ⟨.polynomial 16, [4, 45, 9, 55, 29], ⟨38, true, (119027/1000000)⟩⟩, ⟨.polynomial 17, [10, 15, 4, 38, 22], ⟨78, true, (68261/500000)⟩⟩, ⟨.polynomial 49, [9, 59, 52, 61, 4, 60, 33], ⟨36, true, (132721/1000000)⟩⟩, ⟨.polynomial 19, [50, 54, 41, 16, 26, 55, 30], ⟨256, true, (5743/50000)⟩⟩, ⟨.polynomial 20, [20, 48, 61, 53, 62, 51, 38], ⟨456, true, (20809/100000)⟩⟩, ⟨.polynomial 21, [22, 44, 14, 58, 9, 47, 34], ⟨47, true, (31693/250000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (31693/250000)⟩, ⟨456, true, (20809/100000)⟩, ⟨256, true, (5743/50000)⟩, ⟨36, true, (132721/1000000)⟩, ⟨78, true, (68261/500000)⟩, ⟨38, true, (119027/1000000)⟩, ⟨589, true, (114003/1000000)⟩, ⟨59, true, (25469/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [51, 62, 15, 50, 5, 24, 41], ⟨168, true, (121889/1000000)⟩⟩, ⟨.polynomial 48, [16, 22, 7, 63, 8, 0, 39], ⟨156, true, (125489/1000000)⟩⟩, ⟨.polynomial 22, [15, 44, 62, 51, 14, 47, 36], ⟨278, true, (130589/1000000)⟩⟩, ⟨.polynomial 23, [68, 66, 5], ⟨25, true, (15043/50000)⟩⟩, ⟨.polynomial 27, [4, 8, 49], ⟨48, true, (178147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [45, 55, 67, 8, 9, 54, 47], ⟨678, true, (49609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [45, 7, 69, 70, 1, 21], ⟨68, true, (37463/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [46, 8, 70, 71, 73, 20, 15], ⟨236, true, (20013/125000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (20013/125000)⟩, ⟨68, true, (37463/250000)⟩, ⟨678, true, (49609/500000)⟩, ⟨48, true, (178147/500000)⟩, ⟨25, true, (15043/50000)⟩, ⟨278, true, (130589/1000000)⟩, ⟨156, true, (125489/1000000)⟩, ⟨168, true, (121889/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨236, true, (20013/125000)⟩, ⟨68, true, (37463/250000)⟩, ⟨678, true, (49609/500000)⟩, ⟨25, true, (15043/50000)⟩, ⟨278, true, (130589/1000000)⟩, ⟨156, true, (125489/1000000)⟩, ⟨456, true, (20809/100000)⟩, ⟨38, true, (119027/1000000)⟩, ⟨129, true, (308893/1000000)⟩, ⟨123, true, (86523/250000)⟩, ⟨234, true, (13669/40000)⟩, ⟨568, false, (24641/40000)⟩, ⟨147, true, (151699/1000000)⟩, ⟨148, false, (743887/1000000)⟩, ⟨134, false, (86789/100000)⟩, ⟨258, false, (206165283611/250000000000)⟩, ⟨248, false, (162723049589/250000000000)⟩, ⟨245, false, (10305246623/15625000000)⟩, ⟨45, false, (41250571381/62500000000)⟩, ⟨35, false, (218747/250000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (6642973573/12500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 9, 13, 19, 20, 21, 35, 38, 39, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [16, 23, 4, 33, 38, 37, 1], ⟨67, true, (101123/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [14, 21, 24, 13, 11, 10, 35], ⟨237, true, (19467/125000)⟩⟩, ⟨.polynomial 32, [1, 4], ⟨58, true, (707191/1000000)⟩⟩, ⟨.polynomial 35, [1, 36, 32], ⟨234, true, (42717/125000)⟩⟩, ⟨.polynomial 36, [4, 36, 29], ⟨123, true, (43263/125000)⟩⟩, ⟨.polynomial 3, [44, 2, 8, 12, 24], ⟨28, true, (29023/250000)⟩⟩, ⟨.polynomial 7, [2, 34, 1, 36, 20], ⟨235, true, (160259/500000)⟩⟩, ⟨.polynomial 16, [1, 33, 4, 41, 22], ⟨38, true, (29757/250000)⟩⟩]
def state32 : List Endpoint := [⟨38, true, (29757/250000)⟩, ⟨235, true, (160259/500000)⟩, ⟨28, true, (29023/250000)⟩, ⟨123, true, (43263/125000)⟩, ⟨234, true, (42717/125000)⟩, ⟨58, true, (707191/1000000)⟩, ⟨237, true, (19467/125000)⟩, ⟨67, true, (101123/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 17, [5, 10, 9, 29, 19], ⟨78, true, (34131/250000)⟩⟩, ⟨.polynomial 21, [12, 32, 6, 42, 3, 33, 24], ⟨47, true, (126773/1000000)⟩⟩, ⟨.polynomial 47, [36, 45, 7, 35, 2, 15, 29], ⟨168, true, (12189/100000)⟩⟩, ⟨.polynomial 27, [1, 2, 34], ⟨48, true, (356297/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [30, 18, 48, 49, 0, 9], ⟨68, true, (149853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [31, 19, 49, 50, 52, 9, 6], ⟨236, true, (160107/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [27, 34, 37, 26, 10, 9, 48], ⟨237, true, (155739/1000000)⟩⟩, ⟨.polynomial 50, [50, 2, 4], ⟨18, true, (364743/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (364743/1000000)⟩, ⟨237, true, (155739/1000000)⟩, ⟨236, true, (160107/1000000)⟩, ⟨68, true, (149853/1000000)⟩, ⟨48, true, (356297/1000000)⟩, ⟨168, true, (12189/100000)⟩, ⟨47, true, (126773/1000000)⟩, ⟨78, true, (34131/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [1, 49, 45], ⟨234, true, (341739/1000000)⟩⟩, ⟨.polynomial 36, [3, 49, 42], ⟨123, true, (346107/1000000)⟩⟩, ⟨.polynomial 7, [1, 46, 0, 48, 32], ⟨235, true, (8013/25000)⟩⟩, ⟨.polynomial 49, [2, 55, 49, 57, 0, 56, 36], ⟨36, true, (5309/40000)⟩⟩, ⟨.polynomial 43, [0, 55, 45], ⟨13, true, (12749/40000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (12749/40000)⟩, ⟨36, true, (5309/40000)⟩, ⟨235, true, (8013/25000)⟩, ⟨123, true, (346107/1000000)⟩, ⟨234, true, (341739/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-12749/40000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-707191/1000000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-364743/1000000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-308893/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-149853/1000000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-34131/250000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (12749/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((12749/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (707191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((707191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (364743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((364743/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (308893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((308893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (149853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((149853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (34131/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((34131/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((12481/100000),(125243/250000)), ((125381/1000000),(46319/100000)), ((536209/1000000),(174089/200000)), ((265927/500000),(54159/62500)), ((66459/125000),(174089/200000)), ((266903/500000),(54159/62500)), ((125331/1000000),(220837/500000)), ((274523/1000000),(63507/100000)), ((626183/1000000),(874683/1000000)), ((130597/500000),(25451/40000)), ((12704/15625),1), ((12481/100000),(88197/200000)), ((43397/250000),(31657/55000)), ((732991/1000000),1)]

def box0 : Box := [((124003/1000000),(503147/1000000)), ((31253/250000),(58099/125000)), ((66901/125000),(435801/500000)), ((33179/62500),(86789/100000)), ((33179/62500),(218747/250000)), ((33179/62500),(867873/1000000)), ((31253/250000),(11061/25000)), ((271597/1000000),(127521/200000)), ((312719/500000),(437493/500000)), ((252053/1000000),(637603/1000000)), ((12692/15625),1), ((124003/1000000),(441987/1000000)), ((171121/1000000),(31657/55000)), ((728899/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(125907/250000)⟩, ⟨1,11,false,(441987/1000000)⟩, ⟨2,0,false,(503147/1000000)⟩, ⟨3,12,true,(171121/1000000)⟩, ⟨4,2,false,(435801/500000)⟩, ⟨4,10,true,(12692/15625)⟩, ⟨5,5,false,(867873/1000000)⟩, ⟨5,13,true,(728899/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62283/500000),(503147/1000000)), ((31253/250000),(58099/125000)), ((66901/125000),(435801/500000)), ((33179/62500),(867873/1000000)), ((33179/62500),(435801/500000)), ((33179/62500),(867873/1000000)), ((31253/250000),(110583/250000)), ((4279/15625),(79587/125000)), ((312719/500000),(437493/500000)), ((260527/1000000),(637603/1000000)), ((12692/15625),1), ((62283/500000),(441987/1000000)), ((171121/1000000),(31657/55000)), ((728899/1000000),1)]
def cutGroup1 : List Cut := [⟨6,7,false,(79587/125000)⟩, ⟨7,7,true,(4279/15625)⟩, ⟨8,9,true,(260527/1000000)⟩, ⟨9,6,false,(110583/250000)⟩, ⟨10,3,false,(867873/1000000)⟩, ⟨11,4,false,(435801/500000)⟩, ⟨12,0,true,(62283/500000)⟩, ⟨13,11,true,(62283/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124601/1000000),(503147/1000000)), ((15653/125000),(463821/1000000)), ((133931/250000),(435801/500000)), ((531557/1000000),(173447/200000)), ((33179/62500),(435801/500000)), ((533039/1000000),(173447/200000)), ((31253/250000),(110583/250000)), ((4279/15625),(79587/125000)), ((312719/500000),(437493/500000)), ((260527/1000000),(637603/1000000)), ((12692/15625),1), ((62283/500000),(441987/1000000)), ((171121/1000000),(31657/55000)), ((728899/1000000),1)]
def cutGroup2 : List Cut := [⟨14,3,false,(173447/200000)⟩, ⟨15,5,false,(173447/200000)⟩, ⟨16,1,true,(15653/125000)⟩, ⟨17,2,true,(133931/250000)⟩, ⟨17,5,true,(533039/1000000)⟩, ⟨18,1,false,(463821/1000000)⟩, ⟨18,3,true,(531557/1000000)⟩, ⟨19,0,true,(124601/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124601/1000000),(250779/500000)), ((15653/125000),(463821/1000000)), ((133931/250000),(10891/12500)), ((531557/1000000),(173447/200000)), ((33179/62500),(435801/500000)), ((533039/1000000),(173369/200000)), ((31253/250000),(110583/250000)), ((4279/15625),(79587/125000)), ((312719/500000),(437493/500000)), ((260527/1000000),(637603/1000000)), ((406289/500000),1), ((124601/1000000),(441459/1000000)), ((17317/100000),(31657/55000)), ((366257/500000),1)]
def cutGroup3 : List Cut := [⟨0,0,false,(250779/500000)⟩, ⟨1,11,false,(441459/1000000)⟩, ⟨20,11,true,(124601/1000000)⟩, ⟨3,12,true,(17317/100000)⟩, ⟨4,2,false,(10891/12500)⟩, ⟨4,10,true,(406289/500000)⟩, ⟨5,5,false,(173369/200000)⟩, ⟨5,13,true,(366257/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124601/1000000),(250779/500000)), ((15653/125000),(463821/1000000)), ((133931/250000),(10891/12500)), ((531557/1000000),(173447/200000)), ((33179/62500),(435801/500000)), ((533039/1000000),(173369/200000)), ((25059/200000),(5523/12500)), ((137227/500000),(635449/1000000)), ((625629/1000000),(874771/1000000)), ((2089/8000),(636773/1000000)), ((406289/500000),1), ((124601/1000000),(441459/1000000)), ((17317/100000),(31657/55000)), ((366257/500000),1)]
def cutGroup4 : List Cut := [⟨21,6,true,(25059/200000)⟩, ⟨6,7,false,(635449/1000000)⟩, ⟨7,7,true,(137227/500000)⟩, ⟨22,8,false,(874771/1000000)⟩, ⟨8,9,true,(2089/8000)⟩, ⟨23,9,false,(636773/1000000)⟩, ⟨9,6,false,(5523/12500)⟩, ⟨24,8,true,(625629/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24931/200000),(250779/500000)), ((25063/200000),(463821/1000000)), ((133931/250000),(10891/12500)), ((531557/1000000),(27087/31250)), ((531557/1000000),(10891/12500)), ((533039/1000000),(27087/31250)), ((25059/200000),(5523/12500)), ((137227/500000),(635449/1000000)), ((625629/1000000),(874771/1000000)), ((2089/8000),(636773/1000000)), ((406289/500000),1), ((24931/200000),(441459/1000000)), ((17317/100000),(31657/55000)), ((366257/500000),1)]
def cutGroup5 : List Cut := [⟨10,3,false,(173369/200000)⟩, ⟨11,4,false,(10891/12500)⟩, ⟨12,0,true,(24931/200000)⟩, ⟨13,11,true,(24931/200000)⟩, ⟨14,3,false,(27087/31250)⟩, ⟨15,5,false,(27087/31250)⟩, ⟨16,1,true,(25063/200000)⟩, ⟨25,4,true,(531557/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12467/100000),(125243/250000)), ((25063/200000),(231741/500000)), ((134007/250000),(10891/12500)), ((66459/125000),(27087/31250)), ((531557/1000000),(10891/12500)), ((266631/500000),(27087/31250)), ((25059/200000),(5523/12500)), ((137227/500000),(635449/1000000)), ((625629/1000000),(874771/1000000)), ((2089/8000),(636773/1000000)), ((406289/500000),1), ((12467/100000),(88197/200000)), ((17317/100000),(31657/55000)), ((366257/500000),1)]
def cutGroup6 : List Cut := [⟨17,2,true,(134007/250000)⟩, ⟨17,5,true,(266631/500000)⟩, ⟨18,1,false,(231741/500000)⟩, ⟨18,3,true,(66459/125000)⟩, ⟨19,0,true,(12467/100000)⟩, ⟨0,0,false,(125243/250000)⟩, ⟨1,11,false,(88197/200000)⟩, ⟨20,11,true,(12467/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12467/100000),(125243/250000)), ((25063/200000),(231741/500000)), ((134007/250000),(174089/200000)), ((66459/125000),(27087/31250)), ((531557/1000000),(10891/12500)), ((266631/500000),(54169/62500)), ((125331/1000000),(5523/12500)), ((274523/1000000),(63507/100000)), ((625629/1000000),(874771/1000000)), ((2089/8000),(636773/1000000)), ((12704/15625),1), ((12467/100000),(88197/200000)), ((43397/250000),(31657/55000)), ((732991/1000000),1)]
def cutGroup7 : List Cut := [⟨3,12,true,(43397/250000)⟩, ⟨4,2,false,(174089/200000)⟩, ⟨4,10,true,(12704/15625)⟩, ⟨5,5,false,(54169/62500)⟩, ⟨5,13,true,(732991/1000000)⟩, ⟨21,6,true,(125331/1000000)⟩, ⟨6,7,false,(63507/100000)⟩, ⟨7,7,true,(274523/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12481/100000),(125243/250000)), ((25063/200000),(231741/500000)), ((134007/250000),(174089/200000)), ((66459/125000),(54169/62500)), ((531557/1000000),(174089/200000)), ((266631/500000),(54169/62500)), ((125331/1000000),(220837/500000)), ((274523/1000000),(63507/100000)), ((626183/1000000),(874683/1000000)), ((130597/500000),(25451/40000)), ((12704/15625),1), ((12467/100000),(88197/200000)), ((43397/250000),(31657/55000)), ((732991/1000000),1)]
def cutGroup8 : List Cut := [⟨22,8,false,(874683/1000000)⟩, ⟨8,9,true,(130597/500000)⟩, ⟨23,9,false,(25451/40000)⟩, ⟨9,6,false,(220837/500000)⟩, ⟨24,8,true,(626183/1000000)⟩, ⟨10,3,false,(54169/62500)⟩, ⟨11,4,false,(174089/200000)⟩, ⟨12,0,true,(12481/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((12481/100000),(125243/250000)), ((125381/1000000),(46319/100000)), ((536209/1000000),(174089/200000)), ((66459/125000),(54159/62500)), ((66459/125000),(174089/200000)), ((266903/500000),(54159/62500)), ((125331/1000000),(220837/500000)), ((274523/1000000),(63507/100000)), ((626183/1000000),(874683/1000000)), ((130597/500000),(25451/40000)), ((12704/15625),1), ((12481/100000),(88197/200000)), ((43397/250000),(31657/55000)), ((732991/1000000),1)]
def cutGroup9 : List Cut := [⟨13,11,true,(12481/100000)⟩, ⟨14,3,false,(54159/62500)⟩, ⟨15,5,false,(54159/62500)⟩, ⟨16,1,true,(125381/1000000)⟩, ⟨25,4,true,(66459/125000)⟩, ⟨17,2,true,(536209/1000000)⟩, ⟨17,5,true,(266903/500000)⟩, ⟨18,1,false,(46319/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,3,true,(265927/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact coordinate_bounds p hbox hs hstate34


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-52493294333/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-20565389569/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-741492474047/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((6795753931/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-103994545109/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2465106771/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-527563277443/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-9165368741/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((204301842127/11000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((61088882023/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-15299569509/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (41110126161/50000000000)⟩, ⟨149, false, (1606404029/3437500000)⟩, ⟨148, false, (370867/500000)⟩, ⟨145, false, (2924331929/6250000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨345, false, (29232656883/62500000000)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨125, false, (10201179709/12500000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨123, false, (5043990147/7812500000)⟩, ⟨234, false, (5043990147/7812500000)⟩, ⟨58, false, (87519/100000)⟩, ⟨48, false, (370867/500000)⟩, ⟨14, false, (370867/500000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨25, false, (33360667593/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (202729128797/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (52250284363/500000000000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3325668071/6250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (171130786773/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133484022509/250000000000)⟩, ⟨34, true, (85767664049/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43961395941/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (41110126161/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((41110126161/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (1606404029/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1606404029/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (370867/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((370867/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (2924331929/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2924331929/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (54159/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((54159/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (29232656883/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((29232656883/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (82390982029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((82390982029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10201179709/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10201179709/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (324367324673/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((324367324673/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (329265753243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((329265753243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (5043990147/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((5043990147/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (5043990147/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((5043990147/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87519/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87519/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (370867/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((370867/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (370867/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((370867/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (20586753201/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((20586753201/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (64563865163/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((64563865163/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174089/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174089/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (142861167333/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((142861167333/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (33360667593/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((33360667593/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (202729128797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-202729128797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (52250284363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-52250284363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (8341/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8341/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33267343117/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33267343117/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (3325668071/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3325668071/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (171130786773/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-171130786773/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1665318291/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1665318291/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (133484022509/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-133484022509/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (85767664049/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-85767664049/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (43961395941/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-43961395941/250000000000))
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
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.2
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 4 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 54, 30], ⟨45, true, (581/2000)⟩⟩, ⟨.polynomial 1, [14, 55, 51], ⟨568, false, (68919/100000)⟩⟩, ⟨.polynomial 2, [27, 25, 24], ⟨158, true, (388729/1000000)⟩⟩, ⟨.polynomial 3, [66, 56, 64, 60, 21], ⟨28, true, (103957/1000000)⟩⟩, ⟨.polynomial 4, [63, 58, 62, 60, 20], ⟨36, true, (123807/1000000)⟩⟩, ⟨.polynomial 5, [61, 58, 60, 59, 21], ⟨68, true, (137359/1000000)⟩⟩, ⟨.polynomial 6, [65, 41, 64, 43, 12], ⟨37, true, (8719/50000)⟩⟩, ⟨.polynomial 7, [55, 43, 54, 46, 12], ⟨235, true, (52241/200000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (52241/200000)⟩, ⟨37, true, (8719/50000)⟩, ⟨68, true, (137359/1000000)⟩, ⟨36, true, (123807/1000000)⟩, ⟨28, true, (103957/1000000)⟩, ⟨158, true, (388729/1000000)⟩, ⟨568, false, (68919/100000)⟩, ⟨45, true, (581/2000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 43, 0, 45, 14], ⟨237, true, (26853/250000)⟩⟩, ⟨.polynomial 9, [54, 46, 53, 47, 21], ⟨147, true, (153409/1000000)⟩⟩, ⟨.polynomial 10, [49, 34, 46, 37, 13], ⟨359, true, (40313/250000)⟩⟩, ⟨.polynomial 11, [7, 45, 64, 57, 18], ⟨38, true, (113539/1000000)⟩⟩, ⟨.polynomial 12, [65, 33, 6, 35, 10], ⟨78, true, (14023/125000)⟩⟩, ⟨.polynomial 13, [60, 69, 46, 75, 55, 72, 28], ⟨236, true, (25011/250000)⟩⟩, ⟨.polynomial 14, [50, 54, 38, 0, 3, 56, 18], ⟨256, true, (106959/1000000)⟩⟩, ⟨.polynomial 15, [14, 48, 69, 53, 71, 51, 32], ⟨456, true, (97581/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (97581/500000)⟩, ⟨256, true, (106959/1000000)⟩, ⟨236, true, (25011/250000)⟩, ⟨78, true, (14023/125000)⟩, ⟨38, true, (113539/1000000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨237, true, (26853/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 42, 69, 60, 12, 45, 23], ⟨47, true, (121563/1000000)⟩⟩, ⟨.polynomial 17, [65, 39, 62, 49, 64, 43, 22], ⟨278, true, (58539/500000)⟩⟩, ⟨.polynomial 18, [78, 72, 3], ⟨25, true, (292959/1000000)⟩⟩, ⟨.polynomial 19, [12, 2, 56], ⟨34, true, (388943/1000000)⟩⟩, ⟨.polynomial 20, [76, 74, 4], ⟨45, true, (190581/500000)⟩⟩, ⟨.polynomial 21, [4, 8, 47], ⟨48, true, (326747/1000000)⟩⟩, ⟨.polynomial 22, [13, 66, 59], ⟨234, true, (73353/250000)⟩⟩, ⟨.polynomial 23, [0], ⟨123, true, (73353/250000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (73353/250000)⟩, ⟨234, true, (73353/250000)⟩, ⟨48, true, (326747/1000000)⟩, ⟨45, true, (190581/500000)⟩, ⟨34, true, (388943/1000000)⟩, ⟨25, true, (292959/1000000)⟩, ⟨278, true, (58539/500000)⟩, ⟨47, true, (121563/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [63], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [45, 10, 79, 85, 76, 66, 49], ⟨169, true, (4757/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [43, 59, 78, 21, 79, 60, 23], ⟨568, true, (359819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [43, 11, 81, 83, 5, 80], ⟨68, true, (144099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 12, 82, 84, 91, 5, 20], ⟨236, true, (145037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [45, 13, 83, 85, 42, 57], ⟨568, false, (614959/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [44, 56, 17, 13, 93, 7, 76], ⟨237, true, (123311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [43, 68, 75, 0, 74, 67, 62], ⟨157, true, (220981/1000000)⟩⟩]
def state3 : List Endpoint := [⟨157, true, (220981/1000000)⟩, ⟨237, true, (123311/1000000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨236, true, (145037/1000000)⟩, ⟨68, true, (144099/1000000)⟩, ⟨568, true, (359819/1000000)⟩, ⟨169, true, (4757/40000)⟩, ⟨135, false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [43, 65, 74, 3, 14, 64, 54], ⟨678, true, (24117/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [42, 59, 15, 77, 93, 89, 5], ⟨67, true, (4013/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [43, 60, 16, 78, 19, 18, 7], ⟨567, true, (79563/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [41, 64, 70, 72, 15, 93], ⟨37, true, (183501/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 58, 62, 26, 13, 12, 82], ⟨237, true, (17907/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [7, 4, 60, 2, 90, 9], ⟨78, true, (130659/1000000)⟩⟩, ⟨.polynomial 25, [17, 58], ⟨245, true, (243663/1000000)⟩⟩, ⟨.polynomial 26, [5, 6], ⟨58, true, (703643/1000000)⟩⟩]
def state4 : List Endpoint := [⟨58, true, (703643/1000000)⟩, ⟨245, true, (243663/1000000)⟩, ⟨78, true, (130659/1000000)⟩, ⟨237, true, (17907/125000)⟩, ⟨37, true, (183501/1000000)⟩, ⟨567, true, (79563/500000)⟩, ⟨67, true, (4013/40000)⟩, ⟨678, true, (24117/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨58, true, (703643/1000000)⟩, ⟨245, true, (243663/1000000)⟩, ⟨78, true, (130659/1000000)⟩, ⟨237, true, (17907/125000)⟩, ⟨37, true, (183501/1000000)⟩, ⟨678, true, (24117/250000)⟩, ⟨157, true, (220981/1000000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨236, true, (145037/1000000)⟩, ⟨169, true, (4757/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨45, true, (190581/500000)⟩, ⟨25, true, (292959/1000000)⟩, ⟨47, true, (121563/1000000)⟩, ⟨38, true, (113539/1000000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨158, false, (41110126161/50000000000)⟩, ⟨149, false, (1606404029/3437500000)⟩, ⟨148, false, (370867/500000)⟩, ⟨145, false, (2924331929/6250000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨345, false, (29232656883/62500000000)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨125, false, (10201179709/12500000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨234, false, (5043990147/7812500000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨25, false, (33360667593/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3325668071/6250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (171130786773/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133484022509/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 7, 8, 10, 11, 14, 15, 19, 21, 23, 28, 29, 30, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 89, 91, 92, 94, 96, 98, 100, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [4, 13, 46], ⟨34, true, (24879/62500)⟩⟩, ⟨.polynomial 28, [14, 3, 38], ⟨48, true, (172611/500000)⟩⟩, ⟨.polynomial 29, [5, 54, 48], ⟨234, true, (41157/125000)⟩⟩, ⟨.polynomial 30, [11, 53, 45], ⟨123, true, (331037/1000000)⟩⟩, ⟨.polynomial 31, [54, 53, 13], ⟨129, true, (12197/40000)⟩⟩, ⟨.polynomial 2, [11, 40, 39], ⟨158, true, (406981/1000000)⟩⟩, ⟨.polynomial 3, [68, 6, 18, 20, 37], ⟨28, true, (113391/1000000)⟩⟩, ⟨.polynomial 4, [6, 65, 67, 66, 36], ⟨36, true, (131571/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (131571/1000000)⟩, ⟨28, true, (113391/1000000)⟩, ⟨158, true, (406981/1000000)⟩, ⟨129, true, (12197/40000)⟩, ⟨123, true, (331037/1000000)⟩, ⟨234, true, (41157/125000)⟩, ⟨48, true, (172611/500000)⟩, ⟨34, true, (24879/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [67, 8, 6, 66, 37], ⟨68, true, (148069/1000000)⟩⟩, ⟨.polynomial 7, [6, 54, 5, 57, 31], ⟨235, true, (30883/100000)⟩⟩, ⟨.polynomial 32, [11, 46, 61, 48, 30], ⟨259, true, (5823/50000)⟩⟩, ⟨.polynomial 33, [7, 47, 6, 56, 36], ⟨139, true, (236603/1000000)⟩⟩, ⟨.polynomial 34, [59, 48, 0, 52, 22], ⟨149, true, (11243/100000)⟩⟩, ⟨.polynomial 11, [6, 56, 13, 67, 37], ⟨38, true, (58911/500000)⟩⟩, ⟨.polynomial 12, [14, 19, 5, 49, 21], ⟨78, true, (33193/250000)⟩⟩, ⟨.polynomial 14, [60, 64, 51, 23, 30, 65, 36], ⟨256, true, (1766/15625)⟩⟩]
def state6 : List Endpoint := [⟨256, true, (1766/15625)⟩, ⟨78, true, (33193/250000)⟩, ⟨38, true, (58911/500000)⟩, ⟨149, true, (11243/100000)⟩, ⟨139, true, (236603/1000000)⟩, ⟨259, true, (5823/50000)⟩, ⟨235, true, (30883/100000)⟩, ⟨68, true, (148069/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [69, 31, 3, 6, 11, 64, 26], ⟨249, true, (35667/125000)⟩⟩, ⟨.polynomial 15, [28, 59, 75, 64, 76, 62, 47], ⟨456, true, (208221/1000000)⟩⟩, ⟨.polynomial 16, [30, 55, 18, 70, 11, 57, 42], ⟨47, true, (31323/250000)⟩⟩, ⟨.polynomial 17, [16, 53, 72, 60, 15, 56, 41], ⟨278, true, (128057/1000000)⟩⟩, ⟨.polynomial 18, [81, 78, 4], ⟨25, true, (18689/62500)⟩⟩, ⟨.polynomial 36, [13, 78, 63], ⟨13, true, (317571/1000000)⟩⟩, ⟨.polynomial 20, [81, 80, 4], ⟨45, true, (394221/1000000)⟩⟩, ⟨.polynomial 21, [4, 8, 60], ⟨48, true, (43883/125000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (43883/125000)⟩, ⟨45, true, (394221/1000000)⟩, ⟨13, true, (317571/1000000)⟩, ⟨25, true, (18689/62500)⟩, ⟨278, true, (128057/1000000)⟩, ⟨47, true, (31323/250000)⟩, ⟨456, true, (208221/1000000)⟩, ⟨249, true, (35667/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 8, 82, 85, 80, 19, 60], ⟨169, true, (122539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [55, 67, 82, 17, 25, 68, 19], ⟨568, true, (366247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [56, 68, 83, 18, 11, 67, 60], ⟨678, true, (12341/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [56, 9, 85, 86, 3, 27], ⟨68, true, (148893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [57, 10, 86, 87, 90, 25, 18], ⟨236, true, (156821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [57, 75, 81, 32, 18, 44, 67], ⟨579, true, (10621/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [56, 67, 10, 82, 9, 7, 30], ⟨57, true, (375819/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [57, 68, 11, 83, 92, 90, 3], ⟨67, true, (25253/250000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (25253/250000)⟩, ⟨57, true, (375819/1000000)⟩, ⟨579, true, (10621/100000)⟩, ⟨236, true, (156821/1000000)⟩, ⟨68, true, (148893/1000000)⟩, ⟨678, true, (12341/125000)⟩, ⟨568, true, (366247/1000000)⟩, ⟨169, true, (122539/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [58, 69, 12, 84, 16, 14, 6], ⟨567, true, (42029/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [56, 72, 77, 79, 29, 86, 84], ⟨127, true, (186703/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 68, 71, 50, 31, 30, 88], ⟨237, true, (152467/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 69, 70, 41, 95, 13, 21], ⟨37, true, (93741/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [43, 9, 71, 3, 36, 8], ⟨78, true, (67741/500000)⟩⟩, ⟨.polynomial 26, [5, 10], ⟨58, true, (70659/100000)⟩⟩, ⟨.polynomial 27, [2, 19, 84], ⟨34, true, (202887/500000)⟩⟩, ⟨.polynomial 28, [20, 2, 76], ⟨48, true, (176887/500000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (176887/500000)⟩, ⟨34, true, (202887/500000)⟩, ⟨58, true, (70659/100000)⟩, ⟨78, true, (67741/500000)⟩, ⟨37, true, (93741/500000)⟩, ⟨237, true, (152467/1000000)⟩, ⟨127, true, (186703/500000)⟩, ⟨567, true, (42029/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨48, true, (176887/500000)⟩, ⟨34, true, (202887/500000)⟩, ⟨58, true, (70659/100000)⟩, ⟨237, true, (152467/1000000)⟩, ⟨127, true, (186703/500000)⟩, ⟨57, true, (375819/1000000)⟩, ⟨579, true, (10621/100000)⟩, ⟨236, true, (156821/1000000)⟩, ⟨678, true, (12341/125000)⟩, ⟨169, true, (122539/1000000)⟩, ⟨45, true, (394221/1000000)⟩, ⟨25, true, (18689/62500)⟩, ⟨249, true, (35667/125000)⟩, ⟨38, true, (58911/500000)⟩, ⟨157, true, (220981/1000000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨158, false, (41110126161/50000000000)⟩, ⟨149, false, (1606404029/3437500000)⟩, ⟨148, false, (370867/500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨345, false, (29232656883/62500000000)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨125, false, (10201179709/12500000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨234, false, (5043990147/7812500000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨25, false, (33360667593/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3325668071/6250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (171130786773/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133484022509/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 5, 6, 9, 10, 11, 13, 15, 17, 19, 23, 26, 46, 47, 50, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [3, 53, 47], ⟨234, true, (338467/1000000)⟩⟩, ⟨.polynomial 30, [8, 52, 44], ⟨123, true, (342821/1000000)⟩⟩, ⟨.polynomial 31, [53, 52, 11], ⟨129, true, (308539/1000000)⟩⟩, ⟨.polynomial 3, [66, 5, 14, 16, 35], ⟨28, true, (1812/15625)⟩⟩, ⟨.polynomial 4, [5, 63, 65, 64, 34], ⟨36, true, (132659/1000000)⟩⟩, ⟨.polynomial 5, [65, 7, 5, 64, 35], ⟨68, true, (37423/250000)⟩⟩, ⟨.polynomial 7, [5, 52, 4, 55, 29], ⟨235, true, (159141/500000)⟩⟩, ⟨.polynomial 33, [5, 44, 4, 53, 33], ⟨139, true, (240303/1000000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (240303/1000000)⟩, ⟨235, true, (159141/500000)⟩, ⟨68, true, (37423/250000)⟩, ⟨36, true, (132659/1000000)⟩, ⟨28, true, (1812/15625)⟩, ⟨129, true, (308539/1000000)⟩, ⟨123, true, (342821/1000000)⟩, ⟨234, true, (338467/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [56, 45, 0, 49, 24], ⟨149, true, (56557/500000)⟩⟩, ⟨.polynomial 11, [5, 53, 11, 64, 34], ⟨38, true, (119027/1000000)⟩⟩, ⟨.polynomial 12, [12, 18, 4, 46, 25], ⟨78, true, (34019/250000)⟩⟩, ⟨.polynomial 37, [23, 48, 8, 50, 31], ⟨259, true, (23637/200000)⟩⟩, ⟨.polynomial 14, [58, 62, 49, 19, 29, 63, 34], ⟨256, true, (28653/250000)⟩⟩, ⟨.polynomial 38, [62, 17, 54, 16, 59, 66, 36], ⟨257, true, (200831/1000000)⟩⟩, ⟨.polynomial 35, [68, 31, 5, 7, 11, 63, 30], ⟨249, true, (28851/100000)⟩⟩, ⟨.polynomial 15, [25, 58, 74, 63, 75, 61, 46], ⟨456, true, (105051/500000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (105051/500000)⟩, ⟨249, true, (28851/100000)⟩, ⟨257, true, (200831/1000000)⟩, ⟨256, true, (28653/250000)⟩, ⟨259, true, (23637/200000)⟩, ⟨78, true, (34019/250000)⟩, ⟨38, true, (119027/1000000)⟩, ⟨149, true, (56557/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [27, 54, 18, 69, 12, 56, 41], ⟨47, true, (633/5000)⟩⟩, ⟨.polynomial 17, [16, 52, 71, 59, 15, 55, 40], ⟨278, true, (13031/100000)⟩⟩, ⟨.polynomial 18, [80, 77, 5], ⟨25, true, (75153/250000)⟩⟩, ⟨.polynomial 36, [14, 77, 62], ⟨13, true, (318659/1000000)⟩⟩, ⟨.polynomial 20, [80, 79, 4], ⟨45, true, (198051/500000)⟩⟩, ⟨.polynomial 21, [4, 10, 59], ⟨48, true, (88919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 9, 81, 84, 79, 19, 59], ⟨169, true, (123043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 73, 79, 85, 28, 9, 29], ⟨567, true, (85707/500000)⟩⟩]
def state12 : List Endpoint := [⟨567, true, (85707/500000)⟩, ⟨169, true, (123043/1000000)⟩, ⟨48, true, (88919/250000)⟩, ⟨45, true, (198051/500000)⟩, ⟨13, true, (318659/1000000)⟩, ⟨25, true, (75153/250000)⟩, ⟨278, true, (13031/100000)⟩, ⟨47, true, (633/5000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [55, 67, 82, 19, 13, 66, 59], ⟨678, true, (24801/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [55, 9, 84, 85, 3, 27], ⟨68, true, (149961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 10, 85, 86, 89, 25, 19], ⟨236, true, (4983/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [56, 74, 80, 30, 15, 44, 66], ⟨579, true, (106459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [55, 66, 10, 81, 9, 7, 30], ⟨57, true, (47249/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 67, 11, 82, 91, 89, 3], ⟨67, true, (20233/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 70, 75, 77, 28, 84, 82], ⟨127, true, (190139/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [52, 66, 69, 49, 30, 29, 86], ⟨237, true, (1551/10000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (1551/10000)⟩, ⟨127, true, (190139/500000)⟩, ⟨67, true, (20233/200000)⟩, ⟨57, true, (47249/125000)⟩, ⟨579, true, (106459/1000000)⟩, ⟨236, true, (4983/31250)⟩, ⟨68, true, (149961/1000000)⟩, ⟨678, true, (24801/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 67, 68, 46, 93, 12, 22], ⟨37, true, (94269/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [48, 8, 69, 9, 35, 7], ⟨78, true, (17083/125000)⟩⟩, ⟨.polynomial 26, [4, 9], ⟨58, true, (707219/1000000)⟩⟩, ⟨.polynomial 27, [2, 18, 82], ⟨34, true, (204069/500000)⟩⟩, ⟨.polynomial 28, [19, 2, 74], ⟨48, true, (44533/125000)⟩⟩, ⟨.polynomial 29, [5, 90, 84], ⟨234, true, (3411/10000)⟩⟩, ⟨.polynomial 30, [11, 89, 81], ⟨123, true, (21591/62500)⟩⟩, ⟨.polynomial 31, [90, 89, 16], ⟨129, true, (309043/1000000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (309043/1000000)⟩, ⟨123, true, (21591/62500)⟩, ⟨234, true, (3411/10000)⟩, ⟨48, true, (44533/125000)⟩, ⟨34, true, (204069/500000)⟩, ⟨58, true, (707219/1000000)⟩, ⟨78, true, (17083/125000)⟩, ⟨37, true, (94269/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨129, true, (309043/1000000)⟩, ⟨123, true, (21591/62500)⟩, ⟨234, true, (3411/10000)⟩, ⟨48, true, (44533/125000)⟩, ⟨34, true, (204069/500000)⟩, ⟨58, true, (707219/1000000)⟩, ⟨237, true, (1551/10000)⟩, ⟨127, true, (190139/500000)⟩, ⟨57, true, (47249/125000)⟩, ⟨579, true, (106459/1000000)⟩, ⟨236, true, (4983/31250)⟩, ⟨678, true, (24801/250000)⟩, ⟨45, true, (198051/500000)⟩, ⟨25, true, (75153/250000)⟩, ⟨249, true, (28851/100000)⟩, ⟨38, true, (119027/1000000)⟩, ⟨157, true, (220981/1000000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨158, false, (41110126161/50000000000)⟩, ⟨149, false, (1606404029/3437500000)⟩, ⟨148, false, (370867/500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨345, false, (29232656883/62500000000)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨125, false, (10201179709/12500000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨234, false, (5043990147/7812500000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨25, false, (33360667593/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3325668071/6250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (171130786773/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133484022509/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 15, 19, 21, 25, 30, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [65, 5, 13, 15, 34], ⟨28, true, (116667/1000000)⟩⟩, ⟨.polynomial 4, [5, 62, 64, 63, 33], ⟨36, true, (132993/1000000)⟩⟩, ⟨.polynomial 5, [64, 7, 5, 63, 34], ⟨68, true, (37533/250000)⟩⟩, ⟨.polynomial 7, [5, 51, 4, 54, 28], ⟨235, true, (320747/1000000)⟩⟩, ⟨.polynomial 33, [5, 43, 4, 52, 32], ⟨139, true, (60233/250000)⟩⟩, ⟨.polynomial 34, [55, 44, 0, 48, 23], ⟨149, true, (113231/1000000)⟩⟩, ⟨.polynomial 11, [5, 52, 11, 63, 33], ⟨38, true, (23867/200000)⟩⟩, ⟨.polynomial 12, [12, 18, 4, 45, 24], ⟨78, true, (136791/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (136791/1000000)⟩, ⟨38, true, (23867/200000)⟩, ⟨149, true, (113231/1000000)⟩, ⟨139, true, (60233/250000)⟩, ⟨235, true, (320747/1000000)⟩, ⟨68, true, (37533/250000)⟩, ⟨36, true, (132993/1000000)⟩, ⟨28, true, (116667/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [22, 47, 8, 49, 30], ⟨259, true, (118917/1000000)⟩⟩, ⟨.polynomial 14, [57, 61, 48, 19, 28, 62, 33], ⟨256, true, (114967/1000000)⟩⟩, ⟨.polynomial 38, [61, 17, 53, 16, 58, 65, 35], ⟨257, true, (4069/20000)⟩⟩, ⟨.polynomial 35, [67, 30, 5, 7, 11, 62, 29], ⟨249, true, (36143/125000)⟩⟩, ⟨.polynomial 15, [24, 57, 73, 62, 74, 60, 45], ⟨456, true, (210373/1000000)⟩⟩, ⟨.polynomial 16, [26, 53, 18, 68, 12, 55, 40], ⟨47, true, (126929/1000000)⟩⟩, ⟨.polynomial 17, [16, 51, 70, 58, 15, 54, 39], ⟨278, true, (1047/8000)⟩⟩, ⟨.polynomial 18, [79, 76, 5], ⟨25, true, (300967/1000000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (300967/1000000)⟩, ⟨278, true, (1047/8000)⟩, ⟨47, true, (126929/1000000)⟩, ⟨456, true, (210373/1000000)⟩, ⟨249, true, (36143/125000)⟩, ⟨257, true, (4069/20000)⟩, ⟨256, true, (114967/1000000)⟩, ⟨259, true, (118917/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [14, 76, 61], ⟨13, true, (318993/1000000)⟩⟩, ⟨.polynomial 20, [79, 78, 4], ⟨45, true, (396373/1000000)⟩⟩, ⟨.polynomial 21, [4, 10, 58], ⟨48, true, (4459/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 9, 80, 83, 78, 19, 58], ⟨169, true, (123113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 72, 78, 84, 28, 9, 29], ⟨567, true, (10777/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 66, 81, 19, 13, 65, 58], ⟨678, true, (99307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [54, 9, 83, 84, 3, 27], ⟨68, true, (150197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 10, 84, 85, 88, 25, 19], ⟨236, true, (6407/40000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (6407/40000)⟩, ⟨68, true, (150197/1000000)⟩, ⟨678, true, (99307/1000000)⟩, ⟨567, true, (10777/62500)⟩, ⟨169, true, (123113/1000000)⟩, ⟨48, true, (4459/12500)⟩, ⟨45, true, (396373/1000000)⟩, ⟨13, true, (318993/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [55, 73, 79, 30, 15, 43, 65], ⟨579, true, (26641/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [54, 65, 10, 80, 9, 7, 30], ⟨57, true, (94613/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [55, 66, 11, 81, 90, 88, 3], ⟨67, true, (101199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [53, 69, 74, 76, 28, 83, 81], ⟨127, true, (190401/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [51, 65, 68, 48, 30, 29, 85], ⟨237, true, (1947/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 66, 67, 45, 92, 12, 22], ⟨37, true, (94407/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [47, 8, 68, 9, 35, 7], ⟨78, true, (136919/1000000)⟩⟩, ⟨.polynomial 26, [4, 9], ⟨58, true, (176839/250000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (176839/250000)⟩, ⟨78, true, (136919/1000000)⟩, ⟨37, true, (94407/500000)⟩, ⟨237, true, (1947/12500)⟩, ⟨127, true, (190401/500000)⟩, ⟨67, true, (101199/1000000)⟩, ⟨57, true, (94613/250000)⟩, ⟨579, true, (26641/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨58, true, (176839/250000)⟩, ⟨78, true, (136919/1000000)⟩, ⟨37, true, (94407/500000)⟩, ⟨237, true, (1947/12500)⟩, ⟨127, true, (190401/500000)⟩, ⟨57, true, (94613/250000)⟩, ⟨579, true, (26641/250000)⟩, ⟨236, true, (6407/40000)⟩, ⟨678, true, (99307/1000000)⟩, ⟨169, true, (123113/1000000)⟩, ⟨45, true, (396373/1000000)⟩, ⟨25, true, (300967/1000000)⟩, ⟨47, true, (126929/1000000)⟩, ⟨249, true, (36143/125000)⟩, ⟨38, true, (23867/200000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨149, false, (1606404029/3437500000)⟩, ⟨148, false, (370867/500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨345, false, (29232656883/62500000000)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨125, false, (10201179709/12500000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨234, false, (5043990147/7812500000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨25, false, (33360667593/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3325668071/6250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (171130786773/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133484022509/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 14, 16, 18, 20, 25, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [2, 12, 46], ⟨34, true, (408743/1000000)⟩⟩, ⟨.polynomial 28, [13, 2, 38], ⟨48, true, (22303/62500)⟩⟩, ⟨.polynomial 29, [5, 54, 48], ⟨234, true, (1068/3125)⟩⟩, ⟨.polynomial 30, [10, 53, 45], ⟨123, true, (13847/40000)⟩⟩, ⟨.polynomial 31, [54, 53, 13], ⟨129, true, (309113/1000000)⟩⟩, ⟨.polynomial 3, [67, 5, 16, 19, 36], ⟨28, true, (29209/250000)⟩⟩, ⟨.polynomial 4, [5, 64, 66, 65, 35], ⟨36, true, (66539/500000)⟩⟩, ⟨.polynomial 5, [66, 7, 5, 65, 36], ⟨68, true, (75117/500000)⟩⟩]
def state19 : List Endpoint := [⟨68, true, (75117/500000)⟩, ⟨36, true, (66539/500000)⟩, ⟨28, true, (29209/250000)⟩, ⟨129, true, (309113/1000000)⟩, ⟨123, true, (13847/40000)⟩, ⟨234, true, (1068/3125)⟩, ⟨48, true, (22303/62500)⟩, ⟨34, true, (408743/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [5, 53, 4, 56, 30], ⟨235, true, (40173/125000)⟩⟩, ⟨.polynomial 33, [5, 45, 4, 54, 34], ⟨139, true, (12053/50000)⟩⟩, ⟨.polynomial 34, [57, 46, 0, 50, 26], ⟨149, true, (56627/500000)⟩⟩, ⟨.polynomial 11, [5, 54, 11, 65, 35], ⟨38, true, (119407/1000000)⟩⟩, ⟨.polynomial 12, [12, 20, 4, 47, 27], ⟨78, true, (136947/1000000)⟩⟩, ⟨.polynomial 37, [26, 49, 8, 51, 32], ⟨259, true, (59529/500000)⟩⟩, ⟨.polynomial 14, [59, 63, 50, 21, 31, 64, 35], ⟨256, true, (14383/125000)⟩⟩, ⟨.polynomial 38, [63, 19, 55, 18, 60, 67, 37], ⟨257, true, (5093/25000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (5093/25000)⟩, ⟨256, true, (14383/125000)⟩, ⟨259, true, (59529/500000)⟩, ⟨78, true, (136947/1000000)⟩, ⟨38, true, (119407/1000000)⟩, ⟨149, true, (56627/500000)⟩, ⟨139, true, (12053/50000)⟩, ⟨235, true, (40173/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 35, [69, 33, 5, 7, 11, 64, 32], ⟨249, true, (289281/1000000)⟩⟩, ⟨.polynomial 15, [27, 59, 75, 64, 76, 62, 47], ⟨456, true, (52603/250000)⟩⟩, ⟨.polynomial 16, [29, 55, 18, 70, 12, 57, 42], ⟨47, true, (127003/1000000)⟩⟩, ⟨.polynomial 17, [16, 53, 72, 60, 15, 56, 41], ⟨278, true, (131023/1000000)⟩⟩, ⟨.polynomial 18, [81, 78, 5], ⟨25, true, (37633/125000)⟩⟩, ⟨.polynomial 20, [80, 79, 3], ⟨45, true, (99103/250000)⟩⟩, ⟨.polynomial 21, [3, 9, 59], ⟨48, true, (7139/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 8, 81, 84, 79, 18, 59], ⟨169, true, (123123/1000000)⟩⟩]
def state21 : List Endpoint := [⟨169, true, (123123/1000000)⟩, ⟨48, true, (7139/20000)⟩, ⟨45, true, (99103/250000)⟩, ⟨25, true, (37633/125000)⟩, ⟨278, true, (131023/1000000)⟩, ⟨47, true, (127003/1000000)⟩, ⟨456, true, (52603/250000)⟩, ⟨249, true, (289281/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 73, 79, 85, 29, 8, 30], ⟨567, true, (17263/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [55, 67, 82, 18, 12, 66, 59], ⟨678, true, (9933/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [55, 8, 84, 85, 3, 26], ⟨68, true, (150249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 9, 85, 86, 89, 24, 18], ⟨236, true, (80179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [56, 74, 80, 31, 14, 45, 66], ⟨579, true, (13323/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [55, 66, 9, 81, 8, 7, 29], ⟨57, true, (75713/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 67, 10, 82, 91, 89, 3], ⟨67, true, (50603/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 70, 75, 77, 27, 84, 82], ⟨127, true, (76189/200000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (76189/200000)⟩, ⟨67, true, (50603/500000)⟩, ⟨57, true, (75713/200000)⟩, ⟨579, true, (13323/125000)⟩, ⟨236, true, (80179/500000)⟩, ⟨68, true, (150249/1000000)⟩, ⟨678, true, (9933/100000)⟩, ⟨567, true, (17263/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, true, (76189/200000)⟩, ⟨67, true, (50603/500000)⟩, ⟨57, true, (75713/200000)⟩, ⟨579, true, (13323/125000)⟩, ⟨236, true, (80179/500000)⟩, ⟨68, true, (150249/1000000)⟩, ⟨678, true, (9933/100000)⟩, ⟨567, true, (17263/100000)⟩, ⟨169, true, (123123/1000000)⟩, ⟨45, true, (99103/250000)⟩, ⟨25, true, (37633/125000)⟩, ⟨47, true, (127003/1000000)⟩, ⟨249, true, (289281/1000000)⟩, ⟨38, true, (119407/1000000)⟩, ⟨123, true, (13847/40000)⟩, ⟨234, true, (1068/3125)⟩, ⟨58, true, (176839/250000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨149, false, (1606404029/3437500000)⟩, ⟨148, false, (370867/500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨345, false, (29232656883/62500000000)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨234, false, (5043990147/7812500000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨25, false, (33360667593/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3325668071/6250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (171130786773/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 20, 28, 29, 32, 47, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [21, 34, 37, 19, 15, 14, 54], ⟨237, true, (155933/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [18, 7, 36, 8, 17, 6], ⟨78, true, (8561/62500)⟩⟩, ⟨.polynomial 26, [3, 8], ⟨58, true, (353693/500000)⟩⟩, ⟨.polynomial 28, [14, 1, 40], ⟨48, true, (356979/1000000)⟩⟩, ⟨.polynomial 29, [3, 56, 50], ⟨234, true, (341933/1000000)⟩⟩, ⟨.polynomial 30, [9, 55, 47], ⟨123, true, (173179/500000)⟩⟩, ⟨.polynomial 31, [56, 55, 14], ⟨129, true, (309123/1000000)⟩⟩, ⟨.polynomial 3, [68, 4, 17, 20, 38], ⟨28, true, (58439/500000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (58439/500000)⟩, ⟨129, true, (309123/1000000)⟩, ⟨123, true, (173179/500000)⟩, ⟨234, true, (341933/1000000)⟩, ⟨48, true, (356979/1000000)⟩, ⟨58, true, (353693/500000)⟩, ⟨78, true, (8561/62500)⟩, ⟨237, true, (155933/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 5, [67, 5, 4, 66, 37], ⟨68, true, (150257/1000000)⟩⟩, ⟨.polynomial 7, [4, 54, 3, 57, 32], ⟨235, true, (321549/1000000)⟩⟩, ⟨.polynomial 11, [2, 53, 7, 64, 35], ⟨38, true, (4777/40000)⟩⟩, ⟨.polynomial 12, [8, 17, 2, 46, 28], ⟨78, true, (68491/500000)⟩⟩, ⟨.polynomial 37, [24, 48, 5, 50, 32], ⟨259, true, (119087/1000000)⟩⟩, ⟨.polynomial 39, [8, 71, 61, 73, 3, 72, 40], ⟨36, true, (1331/10000)⟩⟩, ⟨.polynomial 14, [59, 63, 50, 18, 32, 64, 36], ⟨256, true, (115089/1000000)⟩⟩, ⟨.polynomial 38, [63, 15, 55, 14, 60, 67, 38], ⟨257, true, (203793/1000000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (203793/1000000)⟩, ⟨256, true, (115089/1000000)⟩, ⟨36, true, (1331/10000)⟩, ⟨259, true, (119087/1000000)⟩, ⟨78, true, (68491/500000)⟩, ⟨38, true, (4777/40000)⟩, ⟨235, true, (321549/1000000)⟩, ⟨68, true, (150257/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [25, 58, 74, 63, 75, 61, 46], ⟨456, true, (105209/500000)⟩⟩, ⟨.polynomial 16, [27, 54, 14, 69, 9, 56, 42], ⟨47, true, (127023/1000000)⟩⟩, ⟨.polynomial 17, [13, 52, 71, 59, 12, 55, 41], ⟨278, true, (131061/1000000)⟩⟩, ⟨.polynomial 18, [79, 77, 4], ⟨25, true, (301089/1000000)⟩⟩, ⟨.polynomial 20, [79, 78, 3], ⟨45, true, (198209/500000)⟩⟩, ⟨.polynomial 21, [3, 9, 58], ⟨48, true, (71401/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 7, 80, 82, 78, 15, 58], ⟨169, true, (30781/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 72, 78, 83, 25, 7, 26], ⟨567, true, (43169/250000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (43169/250000)⟩, ⟨169, true, (30781/250000)⟩, ⟨48, true, (71401/200000)⟩, ⟨45, true, (198209/500000)⟩, ⟨25, true, (301089/1000000)⟩, ⟨278, true, (131061/1000000)⟩, ⟨47, true, (127023/1000000)⟩, ⟨456, true, (105209/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 66, 81, 10, 12, 65, 58], ⟨678, true, (19867/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [54, 8, 83, 84, 3, 22], ⟨68, true, (150261/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 9, 84, 85, 87, 21, 16], ⟨236, true, (80203/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [55, 73, 79, 26, 14, 45, 65], ⟨579, true, (106589/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [54, 65, 9, 80, 8, 7, 25], ⟨57, true, (378593/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [55, 66, 10, 81, 89, 88, 3], ⟨67, true, (12651/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 69, 74, 76, 24, 83, 81], ⟨127, true, (190491/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [52, 65, 68, 50, 26, 25, 85], ⟨237, true, (77989/500000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (77989/500000)⟩, ⟨127, true, (190491/500000)⟩, ⟨67, true, (12651/125000)⟩, ⟨57, true, (378593/1000000)⟩, ⟨579, true, (106589/1000000)⟩, ⟨236, true, (80203/500000)⟩, ⟨68, true, (150261/1000000)⟩, ⟨678, true, (19867/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨237, true, (77989/500000)⟩, ⟨127, true, (190491/500000)⟩, ⟨67, true, (12651/125000)⟩, ⟨57, true, (378593/1000000)⟩, ⟨579, true, (106589/1000000)⟩, ⟨236, true, (80203/500000)⟩, ⟨68, true, (150261/1000000)⟩, ⟨678, true, (19867/200000)⟩, ⟨567, true, (43169/250000)⟩, ⟨169, true, (30781/250000)⟩, ⟨25, true, (301089/1000000)⟩, ⟨47, true, (127023/1000000)⟩, ⟨456, true, (105209/500000)⟩, ⟨38, true, (4777/40000)⟩, ⟨58, true, (353693/500000)⟩, ⟨568, false, (614959/1000000)⟩, ⟨359, true, (40313/250000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨148, false, (370867/500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (54159/62500)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨13, false, (64563865163/100000000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨29, false, (142861167333/275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8341/62500)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 21, 29, 49, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [15, 7, 29, 8, 14, 6], ⟨78, true, (34247/250000)⟩⟩, ⟨.polynomial 26, [3, 8], ⟨58, true, (707393/1000000)⟩⟩, ⟨.polynomial 28, [13, 1, 33], ⟨48, true, (357011/1000000)⟩⟩, ⟨.polynomial 29, [3, 46, 42], ⟨234, true, (170989/500000)⟩⟩, ⟨.polynomial 30, [9, 46, 39], ⟨123, true, (173203/500000)⟩⟩, ⟨.polynomial 31, [47, 46, 14], ⟨129, true, (77281/250000)⟩⟩, ⟨.polynomial 3, [57, 4, 16, 19, 32], ⟨28, true, (14611/125000)⟩⟩, ⟨.polynomial 5, [56, 5, 4, 55, 31], ⟨68, true, (75131/500000)⟩⟩]
def state27 : List Endpoint := [⟨68, true, (75131/500000)⟩, ⟨28, true, (14611/125000)⟩, ⟨129, true, (77281/250000)⟩, ⟨123, true, (173203/500000)⟩, ⟨234, true, (170989/500000)⟩, ⟨48, true, (357011/1000000)⟩, ⟨58, true, (707393/1000000)⟩, ⟨78, true, (34247/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [4, 46, 3, 48, 28], ⟨235, true, (40199/125000)⟩⟩, ⟨.polynomial 11, [2, 45, 7, 54, 30], ⟨38, true, (119429/1000000)⟩⟩, ⟨.polynomial 12, [8, 17, 2, 39, 25], ⟨78, true, (13699/100000)⟩⟩, ⟨.polynomial 39, [7, 59, 51, 61, 2, 60, 34], ⟨36, true, (16639/125000)⟩⟩, ⟨.polynomial 14, [50, 53, 42, 17, 28, 54, 31], ⟨256, true, (23019/200000)⟩⟩, ⟨.polynomial 38, [53, 14, 46, 13, 51, 56, 33], ⟨257, true, (203811/1000000)⟩⟩, ⟨.polynomial 16, [24, 45, 12, 57, 7, 46, 35], ⟨47, true, (127027/1000000)⟩⟩, ⟨.polynomial 18, [65, 63, 2], ⟨25, true, (60219/200000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (60219/200000)⟩, ⟨47, true, (127027/1000000)⟩, ⟨257, true, (203811/1000000)⟩, ⟨256, true, (23019/200000)⟩, ⟨36, true, (16639/125000)⟩, ⟨78, true, (13699/100000)⟩, ⟨38, true, (119429/1000000)⟩, ⟨235, true, (40199/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [1, 5, 47], ⟨48, true, (357017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [44, 58, 63, 67, 20, 3, 21], ⟨567, true, (172687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [43, 53, 65, 6, 7, 52, 46], ⟨678, true, (12417/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [43, 31, 67, 68, 2, 17], ⟨68, true, (150263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 32, 68, 69, 71, 16, 11], ⟨236, true, (80209/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 49, 52, 38, 17, 16, 66], ⟨237, true, (155989/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [37, 3, 51, 4, 20, 2], ⟨78, true, (136991/1000000)⟩⟩, ⟨.polynomial 26, [25, 4], ⟨58, true, (353697/500000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (353697/500000)⟩, ⟨78, true, (136991/1000000)⟩, ⟨237, true, (155989/1000000)⟩, ⟨236, true, (80209/500000)⟩, ⟨68, true, (150263/1000000)⟩, ⟨678, true, (12417/125000)⟩, ⟨567, true, (172687/1000000)⟩, ⟨48, true, (357017/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨58, true, (353697/500000)⟩, ⟨78, true, (136991/1000000)⟩, ⟨237, true, (155989/1000000)⟩, ⟨236, true, (80209/500000)⟩, ⟨678, true, (12417/125000)⟩, ⟨25, true, (60219/200000)⟩, ⟨38, true, (119429/1000000)⟩, ⟨129, true, (77281/250000)⟩, ⟨456, true, (105209/500000)⟩, ⟨147, true, (153409/1000000)⟩, ⟨148, false, (370867/500000)⟩, ⟨134, false, (54159/62500)⟩, ⟨258, false, (82390982029/100000000000)⟩, ⟨248, false, (324367324673/500000000000)⟩, ⟨245, false, (329265753243/500000000000)⟩, ⟨45, false, (20586753201/31250000000)⟩, ⟨35, false, (174089/200000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33267343117/62500000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (1665318291/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 8, 14, 18, 36, 41, 42, 44, 45, 46, 47, 48, 50, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 29, [2, 30, 26], ⟨234, true, (341989/1000000)⟩⟩, ⟨.polynomial 30, [4, 30, 23], ⟨123, true, (173209/500000)⟩⟩, ⟨.polynomial 3, [39, 2, 7, 8, 18], ⟨28, true, (11689/100000)⟩⟩, ⟨.polynomial 7, [2, 28, 1, 30, 14], ⟨235, true, (321603/1000000)⟩⟩, ⟨.polynomial 16, [9, 23, 4, 34, 1, 24, 16], ⟨47, true, (31757/250000)⟩⟩, ⟨.polynomial 17, [4, 22, 36, 26, 3, 24, 16], ⟨278, true, (65537/500000)⟩⟩, ⟨.polynomial 21, [1, 7, 25], ⟨48, true, (357019/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [22, 15, 41, 42, 0, 7], ⟨68, true, (18783/125000)⟩⟩]
def state30 : List Endpoint := [⟨68, true, (18783/125000)⟩, ⟨48, true, (357019/1000000)⟩, ⟨278, true, (65537/500000)⟩, ⟨47, true, (31757/250000)⟩, ⟨235, true, (321603/1000000)⟩, ⟨28, true, (11689/100000)⟩, ⟨123, true, (173209/500000)⟩, ⟨234, true, (341989/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [23, 16, 42, 43, 45, 7, 4], ⟨236, true, (80211/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [22, 28, 3, 39, 45, 44, 1], ⟨67, true, (101209/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [20, 27, 29, 19, 9, 8, 42], ⟨237, true, (19499/125000)⟩⟩, ⟨.polynomial 26, [1, 15], ⟨58, true, (141479/200000)⟩⟩, ⟨.polynomial 29, [1, 42, 38], ⟨234, true, (42749/125000)⟩⟩, ⟨.polynomial 30, [4, 42, 35], ⟨123, true, (173211/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 31, 33, 23, 1, 0, 46], ⟨237, true, (155993/1000000)⟩⟩, ⟨.polynomial 29, [0, 45, 41], ⟨234, true, (341993/1000000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (341993/1000000)⟩, ⟨237, true, (155993/1000000)⟩, ⟨123, true, (173211/500000)⟩, ⟨234, true, (42749/125000)⟩, ⟨58, true, (141479/200000)⟩, ⟨237, true, (19499/125000)⟩, ⟨67, true, (101209/1000000)⟩, ⟨236, true, (80211/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 7, [0, 41, 2, 43, 27], ⟨235, true, (321607/1000000)⟩⟩, ⟨.polynomial 39, [1, 51, 44, 53, 0, 52, 31], ⟨36, true, (133117/1000000)⟩⟩, ⟨.polynomial 36, [0, 51, 40], ⟨13, true, (319117/1000000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (319117/1000000)⟩, ⟨36, true, (133117/1000000)⟩, ⟨235, true, (321607/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-319117/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-141479/200000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-77281/250000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-18783/125000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-136991/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (319117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((319117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (141479/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((141479/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (77281/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((77281/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (18783/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((18783/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (136991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((136991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((124979/1000000),(499241/1000000)), ((7843/62500),(462757/1000000)), ((268267/500000),(173919/200000)), ((106413/200000),(866083/1000000)), ((532029/1000000),(173919/200000)), ((534367/1000000),(866083/1000000)), ((62739/500000),(220667/500000)), ((68803/250000),(634191/1000000)), ((313307/500000),(27329/31250)), ((261939/1000000),(635537/1000000)), ((813497/1000000),1), ((124979/1000000),(440113/1000000)), ((8757/50000),(31657/55000)), ((734979/1000000),1)]

def box0 : Box := [((124821/1000000),(499931/1000000)), ((125381/1000000),(46319/100000)), ((536209/1000000),(87/100)), ((265927/500000),(54159/62500)), ((66459/125000),(174089/200000)), ((266903/500000),(173271/200000)), ((125331/1000000),(220837/500000)), ((274523/1000000),(63507/100000)), ((626183/1000000),(874683/1000000)), ((130597/500000),(25451/40000)), ((81321/100000),1), ((124821/1000000),(1101/2500)), ((43643/250000),(31657/55000)), ((732991/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124821/1000000)⟩, ⟨1,0,false,(499931/1000000)⟩, ⟨2,11,false,(1101/2500)⟩, ⟨3,11,true,(124821/1000000)⟩, ⟨4,12,true,(43643/250000)⟩, ⟨5,2,false,(87/100)⟩, ⟨5,10,true,(81321/100000)⟩, ⟨6,5,false,(173271/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124821/1000000),(499931/1000000)), ((125381/1000000),(46319/100000)), ((536209/1000000),(87/100)), ((265927/500000),(54159/62500)), ((66459/125000),(174089/200000)), ((266903/500000),(173271/200000)), ((25083/200000),(441511/1000000)), ((55017/200000),(634569/1000000)), ((626183/1000000),(874617/1000000)), ((65453/250000),(635987/1000000)), ((81321/100000),1), ((124821/1000000),(1101/2500)), ((43643/250000),(31657/55000)), ((146829/200000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(146829/200000)⟩, ⟨7,6,true,(25083/200000)⟩, ⟨8,7,false,(634569/1000000)⟩, ⟨9,7,true,(55017/200000)⟩, ⟨10,8,false,(874617/1000000)⟩, ⟨11,9,true,(65453/250000)⟩, ⟨12,9,false,(635987/1000000)⟩, ⟨13,6,false,(441511/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((3903/31250),(499931/1000000)), ((62721/500000),(46319/100000)), ((536209/1000000),(87/100)), ((265927/500000),(86627/100000)), ((66459/125000),(87/100)), ((266903/500000),(86627/100000)), ((25083/200000),(441511/1000000)), ((55017/200000),(634569/1000000)), ((626323/1000000),(874617/1000000)), ((65453/250000),(635987/1000000)), ((81321/100000),1), ((3903/31250),(1101/2500)), ((43643/250000),(31657/55000)), ((146829/200000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(626323/1000000)⟩, ⟨15,3,false,(173271/200000)⟩, ⟨16,4,false,(87/100)⟩, ⟨17,0,true,(3903/31250)⟩, ⟨18,11,true,(3903/31250)⟩, ⟨19,3,false,(86627/100000)⟩, ⟨20,5,false,(86627/100000)⟩, ⟨21,1,true,(62721/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62453/500000),(499469/1000000)), ((62721/500000),(462943/1000000)), ((536399/1000000),(87/100)), ((531967/1000000),(86627/100000)), ((265927/500000),(87/100)), ((5341/10000),(86627/100000)), ((25083/200000),(441511/1000000)), ((55017/200000),(634569/1000000)), ((626323/1000000),(874617/1000000)), ((65453/250000),(635987/1000000)), ((81321/100000),1), ((3903/31250),(440217/1000000)), ((43643/250000),(31657/55000)), ((146829/200000),1)]
def cutGroup3 : List Cut := [⟨22,4,true,(265927/500000)⟩, ⟨23,2,true,(536399/1000000)⟩, ⟨23,5,true,(5341/10000)⟩, ⟨24,1,false,(462943/1000000)⟩, ⟨24,3,true,(531967/1000000)⟩, ⟨0,0,true,(62453/500000)⟩, ⟨1,0,false,(499469/1000000)⟩, ⟨2,11,false,(440217/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62453/500000),(499469/1000000)), ((62721/500000),(462943/1000000)), ((536399/1000000),(434873/500000)), ((531967/1000000),(86627/100000)), ((265927/500000),(87/100)), ((5341/10000),(433099/500000)), ((7841/62500),(441511/1000000)), ((55017/200000),(634327/1000000)), ((626323/1000000),(874617/1000000)), ((65453/250000),(635987/1000000)), ((406699/500000),1), ((62453/500000),(440217/1000000)), ((87473/500000),(31657/55000)), ((734683/1000000),1)]
def cutGroup4 : List Cut := [⟨3,11,true,(62453/500000)⟩, ⟨4,12,true,(87473/500000)⟩, ⟨5,2,false,(434873/500000)⟩, ⟨5,10,true,(406699/500000)⟩, ⟨6,5,false,(433099/500000)⟩, ⟨6,13,true,(734683/1000000)⟩, ⟨7,6,true,(7841/62500)⟩, ⟨8,7,false,(634327/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62453/500000),(499469/1000000)), ((62721/500000),(462943/1000000)), ((536399/1000000),(434873/500000)), ((531967/1000000),(433099/500000)), ((265927/500000),(434873/500000)), ((5341/10000),(433099/500000)), ((7841/62500),(441393/1000000)), ((27517/100000),(634327/1000000)), ((626509/1000000),(218639/250000)), ((261897/1000000),(158919/250000)), ((406699/500000),1), ((62453/500000),(440217/1000000)), ((87473/500000),(31657/55000)), ((734683/1000000),1)]
def cutGroup5 : List Cut := [⟨9,7,true,(27517/100000)⟩, ⟨10,8,false,(218639/250000)⟩, ⟨11,9,true,(261897/1000000)⟩, ⟨12,9,false,(158919/250000)⟩, ⟨13,6,false,(441393/1000000)⟩, ⟨14,8,true,(626509/1000000)⟩, ⟨15,3,false,(433099/500000)⟩, ⟨16,4,false,(434873/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31237/250000),(499469/1000000)), ((3921/31250),(462943/1000000)), ((268243/500000),(434873/500000)), ((531967/1000000),(866149/1000000)), ((531967/1000000),(434873/500000)), ((133567/250000),(866149/1000000)), ((7841/62500),(441393/1000000)), ((27517/100000),(634327/1000000)), ((626509/1000000),(218639/250000)), ((261897/1000000),(158919/250000)), ((406699/500000),1), ((31237/250000),(440217/1000000)), ((87473/500000),(31657/55000)), ((734683/1000000),1)]
def cutGroup6 : List Cut := [⟨17,0,true,(31237/250000)⟩, ⟨18,11,true,(31237/250000)⟩, ⟨19,3,false,(866149/1000000)⟩, ⟨20,5,false,(866149/1000000)⟩, ⟨21,1,true,(3921/31250)⟩, ⟨22,4,true,(531967/1000000)⟩, ⟨23,2,true,(268243/500000)⟩, ⟨23,5,true,(133567/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31237/250000),(499241/1000000)), ((3921/31250),(57853/125000)), ((268243/500000),(173919/200000)), ((532029/1000000),(866149/1000000)), ((531967/1000000),(434873/500000)), ((133567/250000),(13533/15625)), ((7841/62500),(441393/1000000)), ((27517/100000),(634327/1000000)), ((626509/1000000),(218639/250000)), ((261897/1000000),(158919/250000)), ((813497/1000000),1), ((31237/250000),(440113/1000000)), ((8757/50000),(31657/55000)), ((734683/1000000),1)]
def cutGroup7 : List Cut := [⟨24,1,false,(57853/125000)⟩, ⟨24,3,true,(532029/1000000)⟩, ⟨1,0,false,(499241/1000000)⟩, ⟨2,11,false,(440113/1000000)⟩, ⟨4,12,true,(8757/50000)⟩, ⟨5,2,false,(173919/200000)⟩, ⟨5,10,true,(813497/1000000)⟩, ⟨6,5,false,(13533/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31237/250000),(499241/1000000)), ((3921/31250),(57853/125000)), ((268243/500000),(173919/200000)), ((532029/1000000),(866149/1000000)), ((531967/1000000),(434873/500000)), ((133567/250000),(13533/15625)), ((62739/500000),(220667/500000)), ((68803/250000),(634191/1000000)), ((626509/1000000),(27329/31250)), ((261939/1000000),(635537/1000000)), ((813497/1000000),1), ((31237/250000),(440113/1000000)), ((8757/50000),(31657/55000)), ((734979/1000000),1)]
def cutGroup8 : List Cut := [⟨6,13,true,(734979/1000000)⟩, ⟨7,6,true,(62739/500000)⟩, ⟨8,7,false,(634191/1000000)⟩, ⟨9,7,true,(68803/250000)⟩, ⟨10,8,false,(27329/31250)⟩, ⟨11,9,true,(261939/1000000)⟩, ⟨12,9,false,(635537/1000000)⟩, ⟨13,6,false,(220667/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124979/1000000),(499241/1000000)), ((7843/62500),(57853/125000)), ((268243/500000),(173919/200000)), ((532029/1000000),(866083/1000000)), ((531967/1000000),(173919/200000)), ((133567/250000),(866083/1000000)), ((62739/500000),(220667/500000)), ((68803/250000),(634191/1000000)), ((313307/500000),(27329/31250)), ((261939/1000000),(635537/1000000)), ((813497/1000000),1), ((124979/1000000),(440113/1000000)), ((8757/50000),(31657/55000)), ((734979/1000000),1)]
def cutGroup9 : List Cut := [⟨14,8,true,(313307/500000)⟩, ⟨15,3,false,(13533/15625)⟩, ⟨16,4,false,(173919/200000)⟩, ⟨17,0,true,(124979/1000000)⟩, ⟨18,11,true,(124979/1000000)⟩, ⟨19,3,false,(866083/1000000)⟩, ⟨20,5,false,(866083/1000000)⟩, ⟨21,1,true,(7843/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨22,4,true,(532029/1000000)⟩, ⟨23,2,true,(268267/500000)⟩, ⟨23,5,true,(534367/1000000)⟩, ⟨24,1,false,(462757/1000000)⟩, ⟨24,3,true,(106413/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  exact coordinate_bounds p hbox hs hstate32


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpmmmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmmmpm
