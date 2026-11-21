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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmmpm

/-! The scalar contradiction of the HA/RE route Rmpppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmpmm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (3,7,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6902805309/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((24085287113/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((380041581/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((59305584961/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-77362358881/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-404152603/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1839220113/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2126929531/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((60042548013/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-20958111877/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨129, false, (49808378193/88000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨259, false, (145511/200000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨48, false, (29937/40000)⟩, ⟨14, false, (29937/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨34, false, (827916023427/1000000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (49068916461/500000000000)⟩, ⟨145, true, (5113/40000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (372673873079/2200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (36399178209/125000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨34, true, (1433056089/5000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (33556144463/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((33556144463/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (411849987551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((411849987551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (26591988999/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((26591988999/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (29937/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((29937/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (34315735997/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((34315735997/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (104268438539/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((104268438539/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (32107825089/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((32107825089/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (34887/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((34887/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (4457831607/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((4457831607/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (49808378193/88000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((49808378193/88000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (207199965867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((207199965867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (145511/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((145511/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (670362473/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((670362473/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2069493441/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2069493441/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (86546152447/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((86546152447/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (34887/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((34887/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (13108546041/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((13108546041/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (701/800) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((701/800))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (29937/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((29937/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (701/800) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((701/800))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (29937/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((29937/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (29937/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((29937/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (26217118191/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((26217118191/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (827916023427/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((827916023427/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (593247808127/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((593247808127/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (49068916461/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-49068916461/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (5113/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-5113/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (3542168393/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-3542168393/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (222086146869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-222086146869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (372673873079/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-372673873079/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (36399178209/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-36399178209/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (47938905927/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-47938905927/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1433056089/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1433056089/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,5,9⟩
def clause : Clause := [[(-1,[38, 589]), (1,[58, 389]), (-1,[89, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 5 1 8 9
def clause : Clause := [[(1,[158, 249]), (-1,[189, 245]), (-1,[589, 124]), (-1,[159, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (7,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (1,[479, 58]), (-1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 8 2 5 1 9
def clause : Clause := [[(-1,[125, 789]), (-1,[159, 278]), (-1,[129, 578]), (1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 2 3 4 9
def clause : Clause := [[(-1,[234, 169]), (-1,[349, 126]), (-1,[249, 136]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨5,0,4,6,8⟩
def clause : Clause := [[(-1,[45, 568]), (-1,[56, 458]), (1,[58, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (-1,[56, 468]), (1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C113

namespace C114
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [[(-1,[24, 127]), (-1,[12, 247]), (1,[27, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C124

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    signed_clause hs C113.terms (by
      have h := p.upper_area.1
      norm_num [C113.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    signed_clause hs C124.terms (by
      have h := p.upper_area.2
      norm_num [C124.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 73], ⟨678, false, (691/2500)⟩⟩, ⟨.polynomial 1, [17, 43], ⟨167, false, (10893/40000)⟩⟩, ⟨.polynomial 2, [32, 85, 67], ⟨27, false, (63/125)⟩⟩, ⟨.polynomial 3, [87, 83, 50], ⟨45, true, (284137/1000000)⟩⟩, ⟨.polynomial 3, [28, 88, 84], ⟨456, false, (63/125)⟩⟩, ⟨.polynomial 4, [99, 83, 97, 91, 31], ⟨28, true, (3229/31250)⟩⟩, ⟨.polynomial 5, [0, 83, 95, 84, 35], ⟨89, true, (18409/62500)⟩⟩, ⟨.polynomial 6, [95, 87, 94, 91, 31], ⟨36, true, (103243/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (103243/1000000)⟩, ⟨89, true, (18409/62500)⟩, ⟨28, true, (3229/31250)⟩, ⟨456, false, (63/125)⟩, ⟨45, true, (284137/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨167, false, (10893/40000)⟩, ⟨678, false, (691/2500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [92, 86, 90, 88, 32], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 8, [87, 83, 86, 84, 28], ⟨15, true, (25817/250000)⟩⟩, ⟨.polynomial 9, [80, 74, 79, 77, 21], ⟨234, true, (5459/50000)⟩⟩, ⟨.polynomial 10, [81, 62, 80, 64, 16], ⟨235, true, (173417/1000000)⟩⟩, ⟨.polynomial 11, [97, 77, 95, 79, 42], ⟨147, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [2, 56, 80, 67, 21], ⟨248, true, (54463/500000)⟩⟩, ⟨.polynomial 13, [4, 49, 92, 52, 16], ⟨59, true, (56667/500000)⟩⟩, ⟨.polynomial 14, [68, 51, 67, 54, 21], ⟨157, true, (128753/1000000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (128753/1000000)⟩, ⟨59, true, (56667/500000)⟩, ⟨248, true, (54463/500000)⟩, ⟨147, true, (131143/1000000)⟩, ⟨235, true, (173417/1000000)⟩, ⟨234, true, (5459/50000)⟩, ⟨15, true, (25817/250000)⟩, ⟨68, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [83, 66, 78, 73, 34], ⟨146, true, (161497/1000000)⟩⟩, ⟨.polynomial 16, [80, 67, 79, 70, 35], ⟨156, true, (104143/1000000)⟩⟩, ⟨.polynomial 17, [85, 56, 79, 66, 32], ⟨149, true, (2421/20000)⟩⟩, ⟨.polynomial 18, [13, 70, 97, 88, 32], ⟨38, true, (55713/500000)⟩⟩, ⟨.polynomial 19, [0, 55, 13, 71, 41], ⟨389, true, (129261/1000000)⟩⟩, ⟨.polynomial 20, [99, 52, 14, 57, 22], ⟨78, true, (68493/500000)⟩⟩, ⟨.polynomial 21, [83, 57, 81, 60, 22], ⟨259, true, (33911/250000)⟩⟩, ⟨.polynomial 21, [84, 58, 82, 61, 35], ⟨189, true, (128643/1000000)⟩⟩]
def state2 : List Endpoint := [⟨189, true, (128643/1000000)⟩, ⟨259, true, (33911/250000)⟩, ⟨78, true, (68493/500000)⟩, ⟨389, true, (129261/1000000)⟩, ⟨38, true, (55713/500000)⟩, ⟨149, true, (2421/20000)⟩, ⟨156, true, (104143/1000000)⟩, ⟨146, true, (161497/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [94, 108, 74, 117, 86, 112, 47], ⟨236, true, (13119/125000)⟩⟩, ⟨.polynomial 23, [61, 106, 56, 21, 60, 108, 47], ⟨579, true, (26161/250000)⟩⟩, ⟨.polynomial 24, [63, 20, 86, 104, 3, 17, 45], ⟨256, true, (26231/250000)⟩⟩, ⟨.polynomial 25, [80, 93, 9, 16, 77, 95, 43], ⟨356, true, (23053/125000)⟩⟩, ⟨.polynomial 26, [81, 93, 12, 17, 80, 95, 45], ⟨137, true, (173589/1000000)⟩⟩, ⟨.polynomial 27, [5, 97, 64, 96, 67, 15, 31], ⟨249, true, (14547/50000)⟩⟩, ⟨.polynomial 28, [61, 97, 6, 95, 63, 16, 45], ⟨178, true, (100103/1000000)⟩⟩, ⟨.polynomial 29, [82, 121, 109, 6, 11, 4, 57], ⟨268, true, (126149/1000000)⟩⟩]
def state3 : List Endpoint := [⟨268, true, (126149/1000000)⟩, ⟨178, true, (100103/1000000)⟩, ⟨249, true, (14547/50000)⟩, ⟨137, true, (173589/1000000)⟩, ⟨356, true, (23053/125000)⟩, ⟨256, true, (26231/250000)⟩, ⟨579, true, (26161/250000)⟩, ⟨236, true, (13119/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [110, 92, 67, 122, 17, 0, 51], ⟨256, true, (3737/31250)⟩⟩, ⟨.polynomial 31, [126, 85, 98, 120, 116, 21, 42], ⟨27, true, (31103/200000)⟩⟩, ⟨.polynomial 32, [100, 86, 76, 22, 99, 6, 43], ⟨267, true, (106287/1000000)⟩⟩, ⟨.polynomial 33, [31, 85, 115, 92, 119, 88, 60], ⟨456, true, (83083/500000)⟩⟩, ⟨.polynomial 34, [116, 7, 109, 89, 115, 86, 61], ⟨567, true, (31761/250000)⟩⟩, ⟨.polynomial 35, [18, 12, 98, 93, 7, 87, 53], ⟨369, true, (67419/500000)⟩⟩, ⟨.polynomial 36, [27, 22, 105, 90, 108, 84, 46], ⟨257, true, (29967/250000)⟩⟩, ⟨.polynomial 37, [90, 115, 117, 89, 19, 21, 65], ⟨168, true, (58289/500000)⟩⟩]
def state4 : List Endpoint := [⟨168, true, (58289/500000)⟩, ⟨257, true, (29967/250000)⟩, ⟨369, true, (67419/500000)⟩, ⟨567, true, (31761/250000)⟩, ⟨456, true, (83083/500000)⟩, ⟨267, true, (106287/1000000)⟩, ⟨27, true, (31103/200000)⟩, ⟨256, true, (3737/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨168, true, (58289/500000)⟩, ⟨257, true, (29967/250000)⟩, ⟨369, true, (67419/500000)⟩, ⟨567, true, (31761/250000)⟩, ⟨456, true, (83083/500000)⟩, ⟨267, true, (106287/1000000)⟩, ⟨27, true, (31103/200000)⟩, ⟨256, true, (3737/31250)⟩, ⟨178, true, (100103/1000000)⟩, ⟨137, true, (173589/1000000)⟩, ⟨579, true, (26161/250000)⟩, ⟨236, true, (13119/125000)⟩, ⟨189, true, (128643/1000000)⟩, ⟨78, true, (68493/500000)⟩, ⟨389, true, (129261/1000000)⟩, ⟨38, true, (55713/500000)⟩, ⟨149, true, (2421/20000)⟩, ⟨146, true, (161497/1000000)⟩, ⟨59, true, (56667/500000)⟩, ⟨147, true, (131143/1000000)⟩, ⟨234, true, (5459/50000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (103243/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨167, false, (10893/40000)⟩, ⟨678, false, (691/2500)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨129, false, (49808378193/88000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨34, false, (827916023427/1000000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 29, 31, 32, 35, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 105, 107, 109, 110, 111, 112, 113, 114, 116, 118, 120, 123, 124, 127, 129, 130, 131, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [89, 56, 57, 88, 18, 0, 43], ⟨156, true, (59173/500000)⟩⟩, ⟨.polynomial 39, [94, 55, 71, 87, 16, 4, 46], ⟨367, true, (48323/500000)⟩⟩, ⟨.polynomial 40, [72, 87, 91, 4, 17, 61, 50], ⟨689, true, (37079/250000)⟩⟩, ⟨.polynomial 41, [23, 11, 84, 71, 86, 65, 36], ⟨278, true, (116281/1000000)⟩⟩, ⟨.polynomial 42, [85, 57, 20, 0, 82, 66, 43], ⟨178, true, (120819/1000000)⟩⟩, ⟨.polynomial 43, [98, 58, 75, 89, 20, 15, 50], ⟨379, true, (7651/50000)⟩⟩, ⟨.polynomial 44, [26, 61, 87, 0, 89, 67, 39], ⟨279, true, (163151/1000000)⟩⟩, ⟨.polynomial 45, [13, 98, 87], ⟨24, true, (68303/200000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (68303/200000)⟩, ⟨279, true, (163151/1000000)⟩, ⟨379, true, (7651/50000)⟩, ⟨178, true, (120819/1000000)⟩, ⟨278, true, (116281/1000000)⟩, ⟨689, true, (37079/250000)⟩, ⟨367, true, (48323/500000)⟩, ⟨156, true, (59173/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [103, 98, 15], ⟨25, true, (19099/62500)⟩⟩, ⟨.polynomial 47, [31, 94, 11], ⟨39, true, (331081/1000000)⟩⟩, ⟨.polynomial 48, [102, 100, 14], ⟨45, true, (176083/500000)⟩⟩, ⟨.polynomial 49, [103, 99, 28], ⟨14, true, (347497/1000000)⟩⟩, ⟨.polynomial 50, [103, 25, 74], ⟨48, true, (161493/500000)⟩⟩, ⟨.polynomial 51, [103, 99, 16], ⟨57, true, (78261/250000)⟩⟩, ⟨.polynomial 52, [35, 99, 11], ⟨89, true, (372459/1000000)⟩⟩, ⟨.polynomial 53, [26, 94, 84], ⟨123, true, (36369/125000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (36369/125000)⟩, ⟨89, true, (372459/1000000)⟩, ⟨57, true, (78261/250000)⟩, ⟨48, true, (161493/500000)⟩, ⟨14, true, (347497/1000000)⟩, ⟨45, true, (176083/500000)⟩, ⟨39, true, (331081/1000000)⟩, ⟨25, true, (19099/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [56, 96, 35], ⟨127, false, (20251/31250)⟩⟩, ⟨.polynomial 55, [97, 22, 80], ⟨246, true, (292287/1000000)⟩⟩, ⟨.polynomial 56, [98, 11, 79], ⟨249, true, (349151/1000000)⟩⟩, ⟨.polynomial 57, [26, 98, 18], ⟨125, true, (33093/100000)⟩⟩, ⟨.polynomial 58, [94, 18, 83], ⟨346, true, (141323/500000)⟩⟩, ⟨.polynomial 59, [95, 15, 82], ⟨349, true, (16951/50000)⟩⟩, ⟨.polynomial 60, [41, 84, 17], ⟨148, true, (172481/500000)⟩⟩, ⟨.polynomial 61, [81, 33, 76], ⟨589, true, (72661/250000)⟩⟩]
def state7 : List Endpoint := [⟨589, true, (72661/250000)⟩, ⟨148, true, (172481/500000)⟩, ⟨349, true, (16951/50000)⟩, ⟨346, true, (141323/500000)⟩, ⟨125, true, (33093/100000)⟩, ⟨249, true, (349151/1000000)⟩, ⟨246, true, (292287/1000000)⟩, ⟨127, false, (20251/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [8, 7], ⟨237, true, (26661/250000)⟩⟩, ⟨.polynomial 63, [51, 50], ⟨178, false, (376671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [78, 106, 117, 32, 77, 72], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [79, 107, 118, 33, 123, 67], ⟨127, false, (624533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [80, 108, 119, 34, 43, 110, 101], ⟨378, true, (95483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [81, 109, 120, 35, 17, 110], ⟨147, true, (1123/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [82, 110, 121, 36, 117, 108, 46], ⟨179, true, (124391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [82, 38, 121, 126, 83, 72], ⟨246, false, (597/1000)⟩⟩]
def state8 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨179, true, (124391/1000000)⟩, ⟨147, true, (1123/8000)⟩, ⟨378, true, (95483/1000000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨178, false, (376671/1000000)⟩, ⟨237, true, (26661/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [83, 39, 122, 127, 119, 110, 92], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 110, 118, 128, 19, 34, 43], ⟨567, true, (28641/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 103, 122, 56, 23, 110, 101], ⟨456, true, (181107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 104, 123, 57, 48, 6, 30], ⟨678, true, (52681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [83, 105, 124, 58, 120, 30, 5], ⟨679, true, (150391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [84, 106, 125, 59, 22, 51, 49], ⟨689, true, (81663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [84, 3, 128, 130, 25, 127], ⟨68, true, (8567/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [85, 4, 129, 131, 88, 73], ⟨346, false, (169961/250000)⟩⟩]
def state9 : List Endpoint := [⟨346, false, (169961/250000)⟩, ⟨68, true, (8567/62500)⟩, ⟨689, true, (81663/500000)⟩, ⟨679, true, (150391/1000000)⟩, ⟨678, true, (52681/500000)⟩, ⟨456, true, (181107/1000000)⟩, ⟨567, true, (28641/200000)⟩, ⟨169, true, (118069/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨346, false, (169961/250000)⟩, ⟨68, true, (8567/62500)⟩, ⟨689, true, (81663/500000)⟩, ⟨679, true, (150391/1000000)⟩, ⟨678, true, (52681/500000)⟩, ⟨456, true, (181107/1000000)⟩, ⟨567, true, (28641/200000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (1123/8000)⟩, ⟨378, true, (95483/1000000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨178, false, (376671/1000000)⟩, ⟨237, true, (26661/250000)⟩, ⟨589, true, (72661/250000)⟩, ⟨148, true, (172481/500000)⟩, ⟨349, true, (16951/50000)⟩, ⟨346, true, (141323/500000)⟩, ⟨125, true, (33093/100000)⟩, ⟨249, true, (349151/1000000)⟩, ⟨246, true, (292287/1000000)⟩, ⟨123, true, (36369/125000)⟩, ⟨39, true, (331081/1000000)⟩, ⟨25, true, (19099/62500)⟩, ⟨24, true, (68303/200000)⟩, ⟨379, true, (7651/50000)⟩, ⟨178, true, (120819/1000000)⟩, ⟨156, true, (59173/500000)⟩, ⟨168, true, (58289/500000)⟩, ⟨257, true, (29967/250000)⟩, ⟨369, true, (67419/500000)⟩, ⟨267, true, (106287/1000000)⟩, ⟨256, true, (3737/31250)⟩, ⟨137, true, (173589/1000000)⟩, ⟨38, true, (55713/500000)⟩, ⟨149, true, (2421/20000)⟩, ⟨146, true, (161497/1000000)⟩, ⟨59, true, (56667/500000)⟩, ⟨234, true, (5459/50000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨129, false, (49808378193/88000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 30, 31, 32, 34, 35, 39, 40, 41, 42, 45, 47, 49, 55, 56, 57, 58, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [61, 5, 95, 97, 60, 74], ⟨568, false, (627509/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [13, 7, 93, 96, 36, 79, 11], ⟨368, true, (25579/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 31, 3, 96, 104, 24, 92], ⟨236, true, (64627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 80, 90, 0, 23, 20, 39], ⟨469, true, (184343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [60, 79, 34, 92, 94, 85, 82], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [13, 77, 37, 93, 91, 41, 12], ⟨179, true, (143669/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [56, 13, 91, 93, 20, 40, 32], ⟨367, true, (125263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [56, 82, 86, 89, 109, 32, 31], ⟨27, true, (42489/250000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (42489/250000)⟩, ⟨367, true, (125263/1000000)⟩, ⟨179, true, (143669/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨469, true, (184343/1000000)⟩, ⟨236, true, (64627/500000)⟩, ⟨368, true, (25579/200000)⟩, ⟨568, false, (627509/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 83, 87, 90, 5, 29, 41], ⟨267, true, (150021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [9, 81, 2, 91, 89, 85, 37], ⟨157, true, (20559/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [55, 37, 81, 19, 83, 79, 25], ⟨579, true, (13007/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [55, 78, 81, 82, 29, 9, 42], ⟨367, true, (75257/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 79, 82, 83, 49, 41, 19], ⟨167, true, (12307/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 80, 2, 81, 111, 48, 36], ⟨37, true, (96427/500000)⟩⟩, ⟨.polynomial 64, [30, 69], ⟨248, true, (111821/1000000)⟩⟩, ⟨.polynomial 65, [104, 65], ⟨249, true, (77923/200000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (77923/200000)⟩, ⟨248, true, (111821/1000000)⟩, ⟨37, true, (96427/500000)⟩, ⟨167, true, (12307/100000)⟩, ⟨367, true, (75257/500000)⟩, ⟨579, true, (13007/100000)⟩, ⟨157, true, (20559/125000)⟩, ⟨267, true, (150021/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [108, 20], ⟨58, true, (176303/250000)⟩⟩, ⟨.polynomial 1, [89, 4], ⟨124, true, (18073/25000)⟩⟩, ⟨.polynomial 2, [10, 114, 106], ⟨24, true, (88989/250000)⟩⟩, ⟨.polynomial 66, [5, 115, 101], ⟨34, true, (189427/500000)⟩⟩, ⟨.polynomial 3, [117, 115, 25], ⟨45, true, (367107/1000000)⟩⟩, ⟨.polynomial 67, [118, 112, 17], ⟨49, true, (370343/1000000)⟩⟩, ⟨.polynomial 68, [117, 114, 28], ⟨57, true, (65841/200000)⟩⟩, ⟨.polynomial 69, [83, 0, 91], ⟨78, false, (90809/200000)⟩⟩]
def state12 : List Endpoint := [⟨78, false, (90809/200000)⟩, ⟨57, true, (65841/200000)⟩, ⟨49, true, (370343/1000000)⟩, ⟨45, true, (367107/1000000)⟩, ⟨34, true, (189427/500000)⟩, ⟨24, true, (88989/250000)⟩, ⟨124, true, (18073/25000)⟩, ⟨58, true, (176303/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨78, false, (90809/200000)⟩, ⟨57, true, (65841/200000)⟩, ⟨49, true, (370343/1000000)⟩, ⟨45, true, (367107/1000000)⟩, ⟨34, true, (189427/500000)⟩, ⟨24, true, (88989/250000)⟩, ⟨124, true, (18073/25000)⟩, ⟨58, true, (176303/250000)⟩, ⟨249, true, (77923/200000)⟩, ⟨248, true, (111821/1000000)⟩, ⟨167, true, (12307/100000)⟩, ⟨367, true, (75257/500000)⟩, ⟨579, true, (13007/100000)⟩, ⟨157, true, (20559/125000)⟩, ⟨267, true, (150021/1000000)⟩, ⟨179, true, (143669/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨236, true, (64627/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨68, true, (8567/62500)⟩, ⟨689, true, (81663/500000)⟩, ⟨679, true, (150391/1000000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (1123/8000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨178, false, (376671/1000000)⟩, ⟨125, true, (33093/100000)⟩, ⟨25, true, (19099/62500)⟩, ⟨178, true, (120819/1000000)⟩, ⟨156, true, (59173/500000)⟩, ⟨168, true, (58289/500000)⟩, ⟨256, true, (3737/31250)⟩, ⟨38, true, (55713/500000)⟩, ⟨59, true, (56667/500000)⟩, ⟨234, true, (5459/50000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 21, 23, 25, 26, 27, 31, 32, 33, 35, 36, 37, 43, 48, 51, 52, 53, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [86, 84, 10], ⟨17, true, (30907/100000)⟩⟩, ⟨.polynomial 71, [87, 20, 33], ⟨18, true, (6933/20000)⟩⟩, ⟨.polynomial 72, [86, 85, 23], ⟨79, true, (336391/1000000)⟩⟩, ⟨.polynomial 73, [22, 86, 23], ⟨89, true, (196699/500000)⟩⟩, ⟨.polynomial 74, [21, 84, 76], ⟨123, true, (157627/500000)⟩⟩, ⟨.polynomial 75, [86, 19, 72], ⟨246, true, (336021/1000000)⟩⟩, ⟨.polynomial 76, [86, 85, 28], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 77, [83, 18, 74], ⟨346, true, (168257/500000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (168257/500000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (336021/1000000)⟩, ⟨123, true, (157627/500000)⟩, ⟨89, true, (196699/500000)⟩, ⟨79, true, (336391/1000000)⟩, ⟨18, true, (6933/20000)⟩, ⟨17, true, (30907/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [81, 24, 72], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 79, [33, 75, 39], ⟨148, true, (177097/500000)⟩⟩, ⟨.polynomial 80, [74, 22, 73], ⟨589, true, (31607/100000)⟩⟩, ⟨.polynomial 4, [105, 18, 40, 45, 70], ⟨28, true, (113771/1000000)⟩⟩, ⟨.polynomial 6, [16, 99, 102, 101, 69], ⟨36, true, (28919/250000)⟩⟩, ⟨.polynomial 8, [20, 98, 48, 11, 67], ⟨15, true, (59841/500000)⟩⟩, ⟨.polynomial 81, [50, 94, 9, 8, 65], ⟨236, true, (133099/1000000)⟩⟩, ⟨.polynomial 9, [10, 24, 97, 21, 62], ⟨234, true, (30913/250000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (30913/250000)⟩, ⟨236, true, (133099/1000000)⟩, ⟨15, true, (59841/500000)⟩, ⟨36, true, (28919/250000)⟩, ⟨28, true, (113771/1000000)⟩, ⟨589, true, (31607/100000)⟩, ⟨148, true, (177097/500000)⟩, ⟨358, true, (304069/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [0, 9, 11, 24, 67], ⟨239, true, (91969/500000)⟩⟩, ⟨.polynomial 10, [12, 8, 99, 91, 60], ⟨235, true, (19967/100000)⟩⟩, ⟨.polynomial 12, [2, 8, 24, 93, 63], ⟨248, true, (1273/10000)⟩⟩, ⟨.polynomial 13, [5, 8, 26, 84, 59], ⟨59, true, (62773/500000)⟩⟩, ⟨.polynomial 15, [26, 92, 100, 97, 73], ⟨146, true, (165601/1000000)⟩⟩, ⟨.polynomial 17, [27, 86, 14, 92, 70], ⟨149, true, (12817/100000)⟩⟩, ⟨.polynomial 83, [23, 85, 19, 86, 22], ⟨579, true, (136331/1000000)⟩⟩, ⟨.polynomial 18, [11, 14, 30, 105, 71], ⟨38, true, (119551/1000000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (119551/1000000)⟩, ⟨579, true, (136331/1000000)⟩, ⟨149, true, (12817/100000)⟩, ⟨146, true, (165601/1000000)⟩, ⟨59, true, (62773/500000)⟩, ⟨248, true, (1273/10000)⟩, ⟨235, true, (19967/100000)⟩, ⟨239, true, (91969/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [31, 87, 20, 88, 63], ⟨78, true, (76119/500000)⟩⟩, ⟨.polynomial 29, [16, 117, 32, 10, 1, 58, 84], ⟨268, true, (38949/250000)⟩⟩, ⟨.polynomial 30, [33, 105, 15, 118, 6, 0, 80], ⟨256, true, (65357/500000)⟩⟩, ⟨.polynomial 31, [32, 100, 108, 117, 115, 9, 73], ⟨27, true, (172741/1000000)⟩⟩, ⟨.polynomial 35, [6, 13, 21, 20, 36, 100, 79], ⟨369, true, (22303/125000)⟩⟩, ⟨.polynomial 36, [13, 42, 35, 102, 24, 99, 74], ⟨257, true, (67009/500000)⟩⟩, ⟨.polynomial 84, [118, 19, 27, 99, 32, 94, 86], ⟨479, true, (54277/500000)⟩⟩, ⟨.polynomial 37, [22, 117, 38, 103, 7, 62, 90], ⟨168, true, (123337/1000000)⟩⟩]
def state16 : List Endpoint := [⟨168, true, (123337/1000000)⟩, ⟨479, true, (54277/500000)⟩, ⟨257, true, (67009/500000)⟩, ⟨369, true, (22303/125000)⟩, ⟨27, true, (172741/1000000)⟩, ⟨256, true, (65357/500000)⟩, ⟨268, true, (38949/250000)⟩, ⟨78, true, (76119/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨168, true, (123337/1000000)⟩, ⟨479, true, (54277/500000)⟩, ⟨257, true, (67009/500000)⟩, ⟨369, true, (22303/125000)⟩, ⟨27, true, (172741/1000000)⟩, ⟨256, true, (65357/500000)⟩, ⟨78, true, (76119/500000)⟩, ⟨38, true, (119551/1000000)⟩, ⟨579, true, (136331/1000000)⟩, ⟨149, true, (12817/100000)⟩, ⟨146, true, (165601/1000000)⟩, ⟨59, true, (62773/500000)⟩, ⟨248, true, (1273/10000)⟩, ⟨239, true, (91969/500000)⟩, ⟨234, true, (30913/250000)⟩, ⟨236, true, (133099/1000000)⟩, ⟨36, true, (28919/250000)⟩, ⟨589, true, (31607/100000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (168257/500000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (336021/1000000)⟩, ⟨123, true, (157627/500000)⟩, ⟨79, true, (336391/1000000)⟩, ⟨17, true, (30907/100000)⟩, ⟨57, true, (65841/200000)⟩, ⟨45, true, (367107/1000000)⟩, ⟨124, true, (18073/25000)⟩, ⟨58, true, (176303/250000)⟩, ⟨267, true, (150021/1000000)⟩, ⟨179, true, (143669/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨178, false, (376671/1000000)⟩, ⟨125, true, (33093/100000)⟩, ⟨178, true, (120819/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 29, 31, 33, 35, 38, 39, 46, 47, 48, 50, 54, 55, 57, 58, 59, 60, 62, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [28, 33, 17, 86, 11, 0, 56], ⟨156, true, (146239/1000000)⟩⟩, ⟨.polynomial 41, [15, 40, 28, 32, 23, 69, 48], ⟨278, true, (2322/15625)⟩⟩, ⟨.polynomial 42, [29, 67, 11, 0, 22, 70, 54], ⟨178, true, (26473/200000)⟩⟩, ⟨.polynomial 85, [41, 68, 70, 1, 23, 69, 40], ⟨259, true, (3023/15625)⟩⟩, ⟨.polynomial 43, [94, 69, 22, 27, 11, 12, 62], ⟨379, true, (186211/1000000)⟩⟩, ⟨.polynomial 44, [19, 35, 32, 0, 27, 6, 52], ⟨279, true, (4279/20000)⟩⟩, ⟨.polynomial 46, [98, 93, 11], ⟨25, true, (158357/500000)⟩⟩, ⟨.polynomial 47, [23, 90, 10], ⟨39, true, (3871/10000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (3871/10000)⟩, ⟨25, true, (158357/500000)⟩, ⟨279, true, (4279/20000)⟩, ⟨379, true, (186211/1000000)⟩, ⟨259, true, (3023/15625)⟩, ⟨178, true, (26473/200000)⟩, ⟨278, true, (2322/15625)⟩, ⟨156, true, (146239/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [97, 94, 18], ⟨14, true, (351601/1000000)⟩⟩, ⟨.polynomial 50, [97, 15, 77], ⟨48, true, (169119/500000)⟩⟩, ⟨.polynomial 53, [25, 90, 84], ⟨123, true, (319099/1000000)⟩⟩, ⟨.polynomial 86, [64, 32, 91], ⟨146, false, (221577/500000)⟩⟩, ⟨.polynomial 56, [93, 6, 13], ⟨249, true, (25969/62500)⟩⟩, ⟨.polynomial 57, [18, 93, 12], ⟨125, true, (369953/1000000)⟩⟩, ⟨.polynomial 59, [91, 9, 15], ⟨349, true, (77553/200000)⟩⟩, ⟨.polynomial 61, [81, 23, 80], ⟨589, true, (322331/1000000)⟩⟩]
def state18 : List Endpoint := [⟨589, true, (322331/1000000)⟩, ⟨349, true, (77553/200000)⟩, ⟨125, true, (369953/1000000)⟩, ⟨249, true, (25969/62500)⟩, ⟨146, false, (221577/500000)⟩, ⟨123, true, (319099/1000000)⟩, ⟨48, true, (169119/500000)⟩, ⟨14, true, (351601/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 87, [40, 52], ⟨15, true, (128703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [81, 98, 105, 21, 8, 44], ⟨147, true, (72413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 23, 105, 110, 103, 38, 85], ⟨169, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 98, 102, 111, 44, 21, 27], ⟨567, true, (6723/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [80, 94, 106, 36, 46, 98, 93], ⟨456, true, (183227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 95, 107, 37, 27, 52, 18], ⟨678, true, (392/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 96, 108, 38, 45, 17, 52], ⟨679, true, (177051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [82, 2, 110, 112, 13, 51], ⟨68, true, (70319/500000)⟩⟩]
def state19 : List Endpoint := [⟨68, true, (70319/500000)⟩, ⟨679, true, (177051/1000000)⟩, ⟨678, true, (392/3125)⟩, ⟨456, true, (183227/1000000)⟩, ⟨567, true, (6723/40000)⟩, ⟨169, true, (15181/125000)⟩, ⟨147, true, (72413/500000)⟩, ⟨15, true, (128703/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [60, 4, 108, 111, 31, 42, 55], ⟨368, true, (147461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [82, 25, 1, 111, 119, 14, 107], ⟨236, true, (67743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 100, 106, 0, 13, 11, 35], ⟨469, true, (102887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [81, 99, 29, 108, 109, 103, 45], ⟨378, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [81, 38, 108, 49, 42, 17], ⟨236, true, (136123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [63, 98, 58, 110, 49, 38, 10], ⟨179, true, (30317/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [78, 102, 105, 107, 1, 51, 35], ⟨267, true, (165881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [79, 103, 106, 108, 44, 18, 27], ⟨279, true, (14011/62500)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (14011/62500)⟩, ⟨267, true, (165881/1000000)⟩, ⟨179, true, (30317/200000)⟩, ⟨236, true, (136123/1000000)⟩, ⟨378, true, (15181/125000)⟩, ⟨469, true, (102887/500000)⟩, ⟨236, true, (67743/500000)⟩, ⟨368, true, (147461/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [78, 33, 27, 109, 21, 59, 52], ⟨127, true, (403267/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [78, 30, 101, 15, 103, 100, 17], ⟨579, true, (137377/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [78, 99, 35, 102, 53, 9, 37], ⟨367, true, (178239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [79, 100, 36, 103, 45, 35, 16], ⟨167, true, (127933/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [68, 14, 102, 16, 64, 12], ⟨78, true, (20227/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [79, 102, 3, 103, 127, 44, 29], ⟨37, true, (20649/100000)⟩⟩, ⟨.polynomial 0, [122, 16], ⟨58, true, (72529/100000)⟩⟩, ⟨.polynomial 1, [108, 3], ⟨124, true, (727783/1000000)⟩⟩]
def state21 : List Endpoint := [⟨124, true, (727783/1000000)⟩, ⟨58, true, (72529/100000)⟩, ⟨37, true, (20649/100000)⟩, ⟨78, true, (20227/125000)⟩, ⟨167, true, (127933/1000000)⟩, ⟨367, true, (178239/1000000)⟩, ⟨579, true, (137377/1000000)⟩, ⟨127, true, (403267/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨124, true, (727783/1000000)⟩, ⟨58, true, (72529/100000)⟩, ⟨37, true, (20649/100000)⟩, ⟨78, true, (20227/125000)⟩, ⟨167, true, (127933/1000000)⟩, ⟨367, true, (178239/1000000)⟩, ⟨579, true, (137377/1000000)⟩, ⟨127, true, (403267/1000000)⟩, ⟨279, true, (14011/62500)⟩, ⟨267, true, (165881/1000000)⟩, ⟨179, true, (30317/200000)⟩, ⟨236, true, (136123/1000000)⟩, ⟨378, true, (15181/125000)⟩, ⟨469, true, (102887/500000)⟩, ⟨679, true, (177051/1000000)⟩, ⟨678, true, (392/3125)⟩, ⟨456, true, (183227/1000000)⟩, ⟨567, true, (6723/40000)⟩, ⟨169, true, (15181/125000)⟩, ⟨147, true, (72413/500000)⟩, ⟨15, true, (128703/1000000)⟩, ⟨349, true, (77553/200000)⟩, ⟨125, true, (369953/1000000)⟩, ⟨146, false, (221577/500000)⟩, ⟨14, true, (351601/1000000)⟩, ⟨25, true, (158357/500000)⟩, ⟨178, true, (26473/200000)⟩, ⟨156, true, (146239/1000000)⟩, ⟨479, true, (54277/500000)⟩, ⟨256, true, (65357/500000)⟩, ⟨38, true, (119551/1000000)⟩, ⟨248, true, (1273/10000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨178, false, (376671/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 31, 33, 37, 39, 41, 45, 47, 52, 72, 74, 75, 76, 77, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [2, 83, 72], ⟨34, true, (39249/100000)⟩⟩, ⟨.polynomial 3, [85, 83, 17], ⟨45, true, (369227/1000000)⟩⟩, ⟨.polynomial 88, [85, 5, 65], ⟨48, true, (43477/125000)⟩⟩, ⟨.polynomial 67, [87, 81, 16], ⟨49, true, (195887/500000)⟩⟩, ⟨.polynomial 68, [86, 83, 21], ⟨57, true, (14163/40000)⟩⟩, ⟨.polynomial 69, [58, 0, 66], ⟨78, false, (17167/40000)⟩⟩, ⟨.polynomial 70, [87, 85, 10], ⟨17, true, (313933/1000000)⟩⟩, ⟨.polynomial 72, [86, 85, 21], ⟨79, true, (363051/1000000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (363051/1000000)⟩, ⟨17, true, (313933/1000000)⟩, ⟨78, false, (17167/40000)⟩, ⟨57, true, (14163/40000)⟩, ⟨49, true, (195887/500000)⟩, ⟨48, true, (43477/125000)⟩, ⟨45, true, (369227/1000000)⟩, ⟨34, true, (39249/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [19, 83, 77], ⟨123, true, (322123/1000000)⟩⟩, ⟨.polynomial 89, [58, 85, 16], ⟨147, false, (93977/250000)⟩⟩, ⟨.polynomial 75, [86, 19, 74], ⟨246, true, (351881/1000000)⟩⟩, ⟨.polynomial 90, [87, 19, 39], ⟨249, true, (42573/100000)⟩⟩, ⟨.polynomial 76, [87, 86, 30], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 77, [85, 18, 77], ⟨346, true, (364239/1000000)⟩⟩, ⟨.polynomial 78, [84, 26, 75], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 79, [34, 78, 41], ⟨148, true, (370191/1000000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (370191/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨346, true, (364239/1000000)⟩, ⟨129, true, (38431/125000)⟩, ⟨249, true, (42573/100000)⟩, ⟨246, true, (351881/1000000)⟩, ⟨147, false, (93977/250000)⟩, ⟨123, true, (322123/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 80, [77, 22, 76], ⟨589, true, (323377/1000000)⟩⟩, ⟨.polynomial 4, [106, 18, 42, 47, 73], ⟨28, true, (60129/500000)⟩⟩, ⟨.polynomial 6, [17, 100, 103, 102, 72], ⟨36, true, (58757/500000)⟩⟩, ⟨.polynomial 7, [103, 20, 16, 101, 73], ⟨68, true, (36159/250000)⟩⟩, ⟨.polynomial 9, [11, 51, 97, 20, 65], ⟨234, true, (131141/1000000)⟩⟩, ⟨.polynomial 11, [45, 97, 104, 21, 80], ⟨147, true, (72741/500000)⟩⟩, ⟨.polynomial 12, [1, 6, 22, 93, 65], ⟨248, true, (26653/200000)⟩⟩, ⟨.polynomial 13, [43, 6, 24, 85, 63], ⟨59, true, (2069/15625)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (2069/15625)⟩, ⟨248, true, (26653/200000)⟩, ⟨147, true, (72741/500000)⟩, ⟨234, true, (131141/1000000)⟩, ⟨68, true, (36159/250000)⟩, ⟨36, true, (58757/500000)⟩, ⟨28, true, (60129/500000)⟩, ⟨589, true, (323377/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [24, 86, 11, 92, 71], ⟨149, true, (64619/500000)⟩⟩, ⟨.polynomial 91, [25, 29, 100, 3, 59], ⟨146, true, (170747/1000000)⟩⟩, ⟨.polynomial 92, [15, 95, 101, 12, 49], ⟨236, true, (37571/250000)⟩⟩, ⟨.polynomial 93, [110, 34, 20, 103, 17], ⟨27, true, (35487/200000)⟩⟩, ⟨.polynomial 94, [23, 54, 21, 89, 22], ⟨157, true, (17723/100000)⟩⟩, ⟨.polynomial 83, [24, 89, 21, 90, 23], ⟨579, true, (155397/1000000)⟩⟩, ⟨.polynomial 18, [12, 15, 31, 107, 76], ⟨38, true, (124619/1000000)⟩⟩, ⟨.polynomial 95, [32, 46, 11, 92, 63], ⟨78, true, (83211/500000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (83211/500000)⟩, ⟨38, true, (124619/1000000)⟩, ⟨579, true, (155397/1000000)⟩, ⟨157, true, (17723/100000)⟩, ⟨27, true, (35487/200000)⟩, ⟨236, true, (37571/250000)⟩, ⟨146, true, (170747/1000000)⟩, ⟨149, true, (64619/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [17, 119, 33, 5, 1, 61, 88], ⟨268, true, (35143/200000)⟩⟩, ⟨.polynomial 30, [34, 107, 16, 120, 9, 0, 85], ⟨256, true, (34463/250000)⟩⟩, ⟨.polynomial 35, [9, 7, 21, 20, 22, 103, 83], ⟨369, true, (196061/1000000)⟩⟩, ⟨.polynomial 36, [14, 6, 35, 105, 26, 102, 78], ⟨257, true, (138599/1000000)⟩⟩, ⟨.polynomial 84, [119, 19, 28, 102, 32, 97, 89], ⟨479, true, (114433/1000000)⟩⟩, ⟨.polynomial 37, [22, 118, 38, 106, 6, 64, 93], ⟨168, true, (65241/500000)⟩⟩, ⟨.polynomial 38, [39, 56, 21, 119, 14, 0, 90], ⟨156, true, (38641/250000)⟩⟩, ⟨.polynomial 96, [18, 57, 60, 114, 27, 108, 62], ⟨239, true, (206659/1000000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (206659/1000000)⟩, ⟨156, true, (38641/250000)⟩, ⟨168, true, (65241/500000)⟩, ⟨479, true, (114433/1000000)⟩, ⟨257, true, (138599/1000000)⟩, ⟨369, true, (196061/1000000)⟩, ⟨256, true, (34463/250000)⟩, ⟨268, true, (35143/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨239, true, (206659/1000000)⟩, ⟨156, true, (38641/250000)⟩, ⟨168, true, (65241/500000)⟩, ⟨479, true, (114433/1000000)⟩, ⟨257, true, (138599/1000000)⟩, ⟨369, true, (196061/1000000)⟩, ⟨256, true, (34463/250000)⟩, ⟨78, true, (83211/500000)⟩, ⟨38, true, (124619/1000000)⟩, ⟨579, true, (155397/1000000)⟩, ⟨27, true, (35487/200000)⟩, ⟨236, true, (37571/250000)⟩, ⟨146, true, (170747/1000000)⟩, ⟨149, true, (64619/500000)⟩, ⟨59, true, (2069/15625)⟩, ⟨248, true, (26653/200000)⟩, ⟨234, true, (131141/1000000)⟩, ⟨68, true, (36159/250000)⟩, ⟨36, true, (58757/500000)⟩, ⟨358, true, (38431/125000)⟩, ⟨346, true, (364239/1000000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (351881/1000000)⟩, ⟨123, true, (322123/1000000)⟩, ⟨79, true, (363051/1000000)⟩, ⟨57, true, (14163/40000)⟩, ⟨45, true, (369227/1000000)⟩, ⟨124, true, (727783/1000000)⟩, ⟨58, true, (72529/100000)⟩, ⟨167, true, (127933/1000000)⟩, ⟨267, true, (165881/1000000)⟩, ⟨179, true, (30317/200000)⟩, ⟨378, true, (15181/125000)⟩, ⟨125, true, (369953/1000000)⟩, ⟨178, true, (26473/200000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨178, false, (376671/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 29, 31, 32, 35, 38, 40, 41, 44, 49, 50, 52, 62, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [16, 34, 27, 32, 23, 66, 46], ⟨278, true, (19449/125000)⟩⟩, ⟨.polynomial 42, [28, 64, 14, 0, 22, 67, 52], ⟨178, true, (134477/1000000)⟩⟩, ⟨.polynomial 85, [35, 65, 67, 1, 23, 66, 41], ⟨259, true, (41133/200000)⟩⟩, ⟨.polynomial 43, [91, 66, 22, 27, 11, 12, 59], ⟨379, true, (100181/500000)⟩⟩, ⟨.polynomial 44, [20, 35, 31, 0, 27, 7, 50], ⟨279, true, (232247/1000000)⟩⟩, ⟨.polynomial 45, [15, 91, 84], ⟨24, true, (72687/200000)⟩⟩, ⟨.polynomial 46, [96, 91, 12], ⟨25, true, (80963/250000)⟩⟩, ⟨.polynomial 47, [25, 88, 12], ⟨39, true, (16263/40000)⟩⟩]
def state27 : List Endpoint := [⟨39, true, (16263/40000)⟩, ⟨25, true, (80963/250000)⟩, ⟨24, true, (72687/200000)⟩, ⟨279, true, (232247/1000000)⟩, ⟨379, true, (100181/500000)⟩, ⟨259, true, (41133/200000)⟩, ⟨178, true, (134477/1000000)⟩, ⟨278, true, (19449/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [95, 92, 20], ⟨14, true, (356747/1000000)⟩⟩, ⟨.polynomial 50, [95, 16, 75], ⟨48, true, (176211/500000)⟩⟩, ⟨.polynomial 97, [94, 27, 12], ⟨18, true, (184059/500000)⟩⟩, ⟨.polynomial 53, [22, 89, 83], ⟨123, true, (84071/250000)⟩⟩, ⟨.polynomial 98, [91, 16, 82], ⟨245, true, (324599/1000000)⟩⟩, ⟨.polynomial 86, [65, 35, 91], ⟨146, false, (213647/500000)⟩⟩, ⟨.polynomial 56, [93, 9, 17], ⟨249, true, (1374/3125)⟩⟩, ⟨.polynomial 57, [21, 93, 16], ⟨125, true, (48177/125000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (48177/125000)⟩, ⟨249, true, (1374/3125)⟩, ⟨146, false, (213647/500000)⟩, ⟨245, true, (324599/1000000)⟩, ⟨123, true, (84071/250000)⟩, ⟨18, true, (184059/500000)⟩, ⟨48, true, (176211/500000)⟩, ⟨14, true, (356747/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 99, [20, 15, 80], ⟨258, true, (387191/1000000)⟩⟩, ⟨.polynomial 59, [92, 13, 20], ⟨349, true, (81559/200000)⟩⟩, ⟨.polynomial 61, [82, 27, 81], ⟨589, true, (341397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [81, 98, 105, 29, 45, 6], ⟨457, true, (18703/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [82, 99, 106, 30, 11, 47], ⟨147, true, (5847/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 27, 106, 111, 104, 42, 86], ⟨169, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 99, 103, 112, 47, 26, 31], ⟨567, true, (44663/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [83, 100, 104, 113, 51, 6, 4], ⟨568, true, (103873/250000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (103873/250000)⟩, ⟨567, true, (44663/250000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨147, true, (5847/40000)⟩, ⟨457, true, (18703/200000)⟩, ⟨589, true, (341397/1000000)⟩, ⟨349, true, (81559/200000)⟩, ⟨258, true, (387191/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [82, 96, 108, 42, 50, 100, 95], ⟨456, true, (22941/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 97, 109, 43, 32, 57, 23], ⟨678, true, (26033/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 98, 110, 44, 50, 22, 57], ⟨679, true, (188511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [84, 2, 112, 114, 17, 55], ⟨68, true, (18157/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [66, 5, 110, 113, 36, 47, 60], ⟨368, true, (151371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [85, 5, 1, 114, 55, 98], ⟨456, true, (184947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [86, 94, 37, 55, 19, 73], ⟨178, false, (364367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 103, 109, 42, 16, 13, 44], ⟨469, true, (53203/250000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (53203/250000)⟩, ⟨178, false, (364367/1000000)⟩, ⟨456, true, (184947/1000000)⟩, ⟨368, true, (151371/1000000)⟩, ⟨68, true, (18157/125000)⟩, ⟨679, true, (188511/1000000)⟩, ⟨678, true, (26033/200000)⟩, ⟨456, true, (22941/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [85, 12, 36, 111, 112, 106, 51], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [69, 100, 63, 112, 54, 46, 11], ⟨179, true, (30569/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [71, 63, 64, 112, 61, 13], ⟨146, true, (3417/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [82, 15, 108, 110, 46, 57, 41], ⟨267, true, (175659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [83, 16, 109, 111, 36, 21, 33], ⟨279, true, (30611/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [82, 40, 33, 112, 129, 31, 126], ⟨27, true, (182053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [83, 41, 34, 113, 26, 65, 59], ⟨127, true, (416479/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [83, 102, 42, 105, 59, 10, 44], ⟨367, true, (187401/1000000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (187401/1000000)⟩, ⟨127, true, (416479/1000000)⟩, ⟨27, true, (182053/1000000)⟩, ⟨279, true, (30611/125000)⟩, ⟨267, true, (175659/1000000)⟩, ⟨146, true, (3417/20000)⟩, ⟨179, true, (30569/200000)⟩, ⟨378, true, (121903/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨367, true, (187401/1000000)⟩, ⟨127, true, (416479/1000000)⟩, ⟨27, true, (182053/1000000)⟩, ⟨279, true, (30611/125000)⟩, ⟨267, true, (175659/1000000)⟩, ⟨146, true, (3417/20000)⟩, ⟨179, true, (30569/200000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨469, true, (53203/250000)⟩, ⟨178, false, (364367/1000000)⟩, ⟨456, true, (184947/1000000)⟩, ⟨68, true, (18157/125000)⟩, ⟨679, true, (188511/1000000)⟩, ⟨678, true, (26033/200000)⟩, ⟨568, true, (103873/250000)⟩, ⟨567, true, (44663/250000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨147, true, (5847/40000)⟩, ⟨457, true, (18703/200000)⟩, ⟨589, true, (341397/1000000)⟩, ⟨349, true, (81559/200000)⟩, ⟨125, true, (48177/125000)⟩, ⟨146, false, (213647/500000)⟩, ⟨123, true, (84071/250000)⟩, ⟨39, true, (16263/40000)⟩, ⟨25, true, (80963/250000)⟩, ⟨178, true, (134477/1000000)⟩, ⟨156, true, (38641/250000)⟩, ⟨168, true, (65241/500000)⟩, ⟨479, true, (114433/1000000)⟩, ⟨257, true, (138599/1000000)⟩, ⟨256, true, (34463/250000)⟩, ⟨38, true, (124619/1000000)⟩, ⟨579, true, (155397/1000000)⟩, ⟨59, true, (2069/15625)⟩, ⟨248, true, (26653/200000)⟩, ⟨58, true, (72529/100000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 32, 33, 38, 41, 42, 43, 44, 46, 48, 49, 54, 55, 68, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 131, 132] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [45, 64, 29, 67, 5, 28, 16], ⟨167, true, (65113/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [38, 14, 66, 16, 37, 12], ⟨78, true, (6879/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 66, 35, 67, 89, 34, 26], ⟨37, true, (53213/250000)⟩⟩, ⟨.polynomial 0, [84, 16], ⟨58, true, (146003/200000)⟩⟩, ⟨.polynomial 1, [72, 3], ⟨124, true, (182519/250000)⟩⟩, ⟨.polynomial 2, [7, 90, 83], ⟨24, true, (368053/1000000)⟩⟩, ⟨.polynomial 66, [3, 91, 81], ⟨34, true, (99713/250000)⟩⟩, ⟨.polynomial 3, [93, 91, 17], ⟨45, true, (370947/1000000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (370947/1000000)⟩, ⟨34, true, (99713/250000)⟩, ⟨24, true, (368053/1000000)⟩, ⟨124, true, (182519/250000)⟩, ⟨58, true, (146003/200000)⟩, ⟨37, true, (53213/250000)⟩, ⟨78, true, (6879/40000)⟩, ⟨167, true, (65113/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 100, [94, 91, 13], ⟨14, true, (7137/20000)⟩⟩, ⟨.polynomial 88, [94, 7, 76], ⟨48, true, (14319/40000)⟩⟩, ⟨.polynomial 67, [96, 90, 18], ⟨49, true, (99703/250000)⟩⟩, ⟨.polynomial 68, [95, 92, 26], ⟨57, true, (91163/250000)⟩⟩, ⟨.polynomial 69, [69, 0, 77], ⟨78, false, (209299/500000)⟩⟩, ⟨.polynomial 70, [96, 94, 12], ⟨17, true, (158113/500000)⟩⟩, ⟨.polynomial 71, [97, 25, 42], ⟨18, true, (184369/500000)⟩⟩, ⟨.polynomial 72, [96, 95, 27], ⟨79, true, (374511/1000000)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (374511/1000000)⟩, ⟨18, true, (184369/500000)⟩, ⟨17, true, (158113/500000)⟩, ⟨78, false, (209299/500000)⟩, ⟨57, true, (91163/250000)⟩, ⟨49, true, (99703/250000)⟩, ⟨48, true, (14319/40000)⟩, ⟨14, true, (7137/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 101, [94, 46, 34], ⟨245, true, (162557/500000)⟩⟩, ⟨.polynomial 89, [70, 95, 18], ⟨147, false, (45337/125000)⟩⟩, ⟨.polynomial 75, [96, 22, 86], ⟨246, true, (361659/1000000)⟩⟩, ⟨.polynomial 90, [97, 22, 48], ⟨249, true, (452321/1000000)⟩⟩, ⟨.polynomial 76, [97, 96, 36], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 77, [96, 21, 89], ⟨346, true, (373401/1000000)⟩⟩, ⟨.polynomial 78, [95, 29, 87], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 79, [40, 90, 49], ⟨148, true, (93413/250000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (93413/250000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (373401/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨249, true, (452321/1000000)⟩, ⟨246, true, (361659/1000000)⟩, ⟨147, false, (45337/125000)⟩, ⟨245, true, (162557/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 4, [113, 20, 49, 56, 84], ⟨28, true, (15451/125000)⟩⟩, ⟨.polynomial 102, [19, 109, 50, 111, 83], ⟨26, true, (11657/125000)⟩⟩, ⟨.polynomial 6, [19, 110, 113, 112, 84], ⟨36, true, (118371/1000000)⟩⟩, ⟨.polynomial 7, [113, 23, 17, 111, 85], ⟨68, true, (73321/500000)⟩⟩, ⟨.polynomial 8, [24, 110, 62, 13, 84], ⟨15, true, (133201/1000000)⟩⟩, ⟨.polynomial 9, [52, 64, 108, 24, 78], ⟨234, true, (67997/500000)⟩⟩, ⟨.polynomial 103, [22, 108, 115, 13, 93], ⟨457, true, (11727/125000)⟩⟩, ⟨.polynomial 11, [22, 109, 116, 26, 94], ⟨147, true, (73249/500000)⟩⟩]
def state35 : List Endpoint := [⟨147, true, (73249/500000)⟩, ⟨457, true, (11727/125000)⟩, ⟨234, true, (67997/500000)⟩, ⟨15, true, (133201/1000000)⟩, ⟨68, true, (73321/500000)⟩, ⟨36, true, (118371/1000000)⟩, ⟨26, true, (11657/125000)⟩, ⟨28, true, (15451/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 12, [2, 8, 27, 106, 79], ⟨248, true, (136109/1000000)⟩⟩, ⟨.polynomial 104, [25, 47, 117, 103, 90], ⟨456, true, (92881/500000)⟩⟩, ⟨.polynomial 13, [5, 53, 30, 100, 78], ⟨59, true, (137629/1000000)⟩⟩, ⟨.polynomial 17, [30, 101, 14, 106, 86], ⟨149, true, (64783/500000)⟩⟩, ⟨.polynomial 91, [31, 35, 113, 4, 75], ⟨146, true, (5439/31250)⟩⟩, ⟨.polynomial 92, [18, 109, 114, 15, 59], ⟨236, true, (9999/62500)⟩⟩, ⟨.polynomial 93, [123, 39, 24, 116, 20], ⟨27, true, (1503/8000)⟩⟩, ⟨.polynomial 94, [27, 65, 25, 104, 26], ⟨157, true, (93701/500000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (93701/500000)⟩, ⟨27, true, (1503/8000)⟩, ⟨236, true, (9999/62500)⟩, ⟨146, true, (5439/31250)⟩, ⟨149, true, (64783/500000)⟩, ⟨59, true, (137629/1000000)⟩, ⟨456, true, (92881/500000)⟩, ⟨248, true, (136109/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨157, true, (93701/500000)⟩, ⟨27, true, (1503/8000)⟩, ⟨236, true, (9999/62500)⟩, ⟨146, true, (5439/31250)⟩, ⟨149, true, (64783/500000)⟩, ⟨59, true, (137629/1000000)⟩, ⟨456, true, (92881/500000)⟩, ⟨248, true, (136109/1000000)⟩, ⟨147, true, (73249/500000)⟩, ⟨457, true, (11727/125000)⟩, ⟨234, true, (67997/500000)⟩, ⟨68, true, (73321/500000)⟩, ⟨36, true, (118371/1000000)⟩, ⟨26, true, (11657/125000)⟩, ⟨28, true, (15451/125000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (373401/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨249, true, (452321/1000000)⟩, ⟨246, true, (361659/1000000)⟩, ⟨79, true, (374511/1000000)⟩, ⟨78, false, (209299/500000)⟩, ⟨57, true, (91163/250000)⟩, ⟨49, true, (99703/250000)⟩, ⟨124, true, (182519/250000)⟩, ⟨58, true, (146003/200000)⟩, ⟨167, true, (65113/500000)⟩, ⟨127, true, (416479/1000000)⟩, ⟨279, true, (30611/125000)⟩, ⟨267, true, (175659/1000000)⟩, ⟨179, true, (30569/200000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨178, false, (364367/1000000)⟩, ⟨678, true, (26033/200000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨589, true, (341397/1000000)⟩, ⟨349, true, (81559/200000)⟩, ⟨125, true, (48177/125000)⟩, ⟨146, false, (213647/500000)⟩, ⟨123, true, (84071/250000)⟩, ⟨178, true, (134477/1000000)⟩, ⟨156, true, (38641/250000)⟩, ⟨256, true, (34463/250000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 27, 28, 29, 35, 36, 39, 41, 43, 44, 46, 47, 49, 53, 56, 59, 60, 61, 62, 63, 66, 67, 71, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 83, [22, 70, 20, 71, 21], ⟨579, true, (164219/1000000)⟩⟩, ⟨.polynomial 18, [15, 16, 26, 85, 57], ⟨38, true, (126439/1000000)⟩⟩, ⟨.polynomial 95, [27, 35, 13, 73, 45], ⟨78, true, (173161/1000000)⟩⟩, ⟨.polynomial 29, [18, 16, 28, 5, 1, 45, 69], ⟨268, true, (46513/250000)⟩⟩, ⟨.polynomial 30, [29, 85, 39, 17, 9, 0, 66], ⟨256, true, (28607/200000)⟩⟩, ⟨.polynomial 35, [9, 7, 22, 21, 23, 82, 64], ⟨369, true, (101909/500000)⟩⟩, ⟨.polynomial 36, [16, 6, 30, 84, 45, 15, 59], ⟨257, true, (143241/1000000)⟩⟩, ⟨.polynomial 84, [97, 42, 27, 83, 30, 78, 70], ⟨479, true, (118309/1000000)⟩⟩]
def state37 : List Endpoint := [⟨479, true, (118309/1000000)⟩, ⟨257, true, (143241/1000000)⟩, ⟨369, true, (101909/500000)⟩, ⟨256, true, (28607/200000)⟩, ⟨268, true, (46513/250000)⟩, ⟨78, true, (173161/1000000)⟩, ⟨38, true, (126439/1000000)⟩, ⟨579, true, (164219/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [23, 96, 33, 85, 6, 49, 74], ⟨168, true, (66269/500000)⟩⟩, ⟨.polynomial 38, [34, 43, 44, 97, 14, 0, 71], ⟨156, true, (158609/1000000)⟩⟩, ⟨.polynomial 96, [20, 44, 46, 92, 28, 87, 48], ⟨239, true, (113/500)⟩⟩, ⟨.polynomial 41, [21, 51, 35, 42, 50, 84, 64], ⟨278, true, (39717/250000)⟩⟩, ⟨.polynomial 42, [36, 82, 16, 0, 29, 85, 70], ⟨178, true, (135321/1000000)⟩⟩, ⟨.polynomial 85, [50, 83, 85, 1, 30, 84, 45], ⟨259, true, (217509/1000000)⟩⟩, ⟨.polynomial 43, [106, 84, 29, 34, 12, 13, 77], ⟨379, true, (206173/1000000)⟩⟩, ⟨.polynomial 45, [16, 105, 98], ⟨24, true, (2991/8000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (2991/8000)⟩, ⟨379, true, (206173/1000000)⟩, ⟨259, true, (217509/1000000)⟩, ⟨178, true, (135321/1000000)⟩, ⟨278, true, (39717/250000)⟩, ⟨239, true, (113/500)⟩, ⟨156, true, (158609/1000000)⟩, ⟨168, true, (66269/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [29, 105, 11], ⟨25, true, (329291/1000000)⟩⟩, ⟨.polynomial 47, [29, 102, 11], ⟨39, true, (415189/1000000)⟩⟩, ⟨.polynomial 48, [109, 107, 24], ⟨45, true, (185881/500000)⟩⟩, ⟨.polynomial 49, [110, 107, 22], ⟨14, true, (22503/62500)⟩⟩, ⟨.polynomial 50, [110, 17, 93], ⟨48, true, (359161/1000000)⟩⟩, ⟨.polynomial 97, [109, 32, 12], ⟨18, true, (18609/50000)⟩⟩, ⟨.polynomial 53, [24, 104, 99], ⟨123, true, (5406/15625)⟩⟩, ⟨.polynomial 98, [106, 16, 32], ⟨245, true, (330057/1000000)⟩⟩]
def state39 : List Endpoint := [⟨245, true, (330057/1000000)⟩, ⟨123, true, (5406/15625)⟩, ⟨18, true, (18609/50000)⟩, ⟨48, true, (359161/1000000)⟩, ⟨14, true, (22503/62500)⟩, ⟨45, true, (185881/500000)⟩, ⟨39, true, (415189/1000000)⟩, ⟨25, true, (329291/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 86, [83, 43, 106], ⟨146, false, (104379/250000)⟩⟩, ⟨.polynomial 56, [108, 53, 17], ⟨249, true, (456197/1000000)⟩⟩, ⟨.polynomial 57, [21, 108, 16], ⟨125, true, (98661/250000)⟩⟩, ⟨.polynomial 99, [20, 15, 98], ⟨258, true, (395109/1000000)⟩⟩, ⟨.polynomial 59, [108, 13, 20], ⟨349, true, (208741/500000)⟩⟩, ⟨.polynomial 60, [37, 102, 16], ⟨148, true, (374819/1000000)⟩⟩, ⟨.polynomial 61, [101, 29, 100], ⟨589, true, (350219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [100, 114, 121, 32, 12, 7], ⟨457, true, (1478/15625)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (1478/15625)⟩, ⟨589, true, (350219/1000000)⟩, ⟨148, true, (374819/1000000)⟩, ⟨349, true, (208741/500000)⟩, ⟨258, true, (395109/1000000)⟩, ⟨125, true, (98661/250000)⟩, ⟨249, true, (456197/1000000)⟩, ⟨146, false, (104379/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [101, 115, 122, 33, 12, 56], ⟨147, true, (146929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [101, 28, 122, 46, 120, 50, 105], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [101, 115, 119, 47, 56, 27, 33], ⟨567, true, (23131/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [102, 116, 120, 48, 60, 7, 4], ⟨568, true, (105863/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 113, 124, 48, 33, 67, 23], ⟨678, true, (131599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [102, 114, 125, 49, 57, 22, 67], ⟨679, true, (23983/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [102, 44, 127, 129, 22, 21], ⟨26, true, (47387/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [103, 45, 128, 130, 18, 64], ⟨68, true, (146801/1000000)⟩⟩]
def state41 : List Endpoint := [⟨68, true, (146801/1000000)⟩, ⟨26, true, (47387/500000)⟩, ⟨679, true, (23983/125000)⟩, ⟨678, true, (131599/1000000)⟩, ⟨568, true, (105863/250000)⟩, ⟨567, true, (23131/125000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (146929/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨68, true, (146801/1000000)⟩, ⟨26, true, (47387/500000)⟩, ⟨679, true, (23983/125000)⟩, ⟨678, true, (131599/1000000)⟩, ⟨568, true, (105863/250000)⟩, ⟨567, true, (23131/125000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (146929/1000000)⟩, ⟨457, true, (1478/15625)⟩, ⟨589, true, (350219/1000000)⟩, ⟨148, true, (374819/1000000)⟩, ⟨349, true, (208741/500000)⟩, ⟨258, true, (395109/1000000)⟩, ⟨125, true, (98661/250000)⟩, ⟨249, true, (456197/1000000)⟩, ⟨146, false, (104379/250000)⟩, ⟨123, true, (5406/15625)⟩, ⟨18, true, (18609/50000)⟩, ⟨45, true, (185881/500000)⟩, ⟨39, true, (415189/1000000)⟩, ⟨24, true, (2991/8000)⟩, ⟨379, true, (206173/1000000)⟩, ⟨259, true, (217509/1000000)⟩, ⟨178, true, (135321/1000000)⟩, ⟨239, true, (113/500)⟩, ⟨156, true, (158609/1000000)⟩, ⟨168, true, (66269/500000)⟩, ⟨479, true, (118309/1000000)⟩, ⟨257, true, (143241/1000000)⟩, ⟨369, true, (101909/500000)⟩, ⟨256, true, (28607/200000)⟩, ⟨78, true, (173161/1000000)⟩, ⟨38, true, (126439/1000000)⟩, ⟨579, true, (164219/1000000)⟩, ⟨236, true, (9999/62500)⟩, ⟨146, true, (5439/31250)⟩, ⟨149, true, (64783/500000)⟩, ⟨59, true, (137629/1000000)⟩, ⟨248, true, (136109/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (373401/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (361659/1000000)⟩, ⟨57, true, (91163/250000)⟩, ⟨124, true, (182519/250000)⟩, ⟨58, true, (146003/200000)⟩, ⟨167, true, (65113/500000)⟩, ⟨127, true, (416479/1000000)⟩, ⟨267, true, (175659/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 42, 43, 44, 45, 47, 55, 56, 57, 59, 62, 64, 65, 66, 67, 69, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [53, 5, 93, 96, 32, 39, 49], ⟨368, true, (152283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [71, 5, 1, 97, 71], ⟨68, false, (179899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [72, 6, 2, 98, 20, 85], ⟨456, true, (94763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [73, 81, 34, 46, 20, 60], ⟨178, false, (176997/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 88, 93, 38, 18, 15, 40], ⟨469, true, (43353/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [72, 13, 33, 95, 96, 91, 44], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [72, 41, 95, 48, 68, 16], ⟨168, false, (178393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [73, 14, 54, 97, 27, 107], ⟨27, true, (5889/31250)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (5889/31250)⟩, ⟨168, false, (178393/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨469, true, (43353/200000)⟩, ⟨178, false, (176997/500000)⟩, ⟨456, true, (94763/500000)⟩, ⟨68, false, (179899/500000)⟩, ⟨368, true, (152283/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [59, 89, 56, 98, 49, 44, 14], ⟨179, true, (76583/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [61, 55, 57, 98, 53, 16], ⟨146, true, (5441/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [71, 18, 95, 97, 44, 52, 40], ⟨267, true, (182399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 19, 96, 98, 35, 25, 33], ⟨279, true, (129393/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [71, 39, 33, 99, 28, 56, 53], ⟨127, true, (421951/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [71, 90, 40, 93, 53, 12, 42], ⟨367, true, (23803/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [72, 91, 41, 94, 4, 40, 20], ⟨167, true, (131141/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [65, 18, 93, 20, 60, 15], ⟨78, true, (43713/250000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (43713/250000)⟩, ⟨167, true, (131141/1000000)⟩, ⟨367, true, (23803/125000)⟩, ⟨127, true, (421951/1000000)⟩, ⟨279, true, (129393/500000)⟩, ⟨267, true, (182399/1000000)⟩, ⟨146, true, (5441/31250)⟩, ⟨179, true, (76583/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [72, 93, 49, 94, 115, 48, 35], ⟨37, true, (215361/1000000)⟩⟩, ⟨.polynomial 0, [110, 20], ⟨58, true, (731449/1000000)⟩⟩, ⟨.polynomial 1, [99, 3], ⟨124, true, (730991/1000000)⟩⟩, ⟨.polynomial 2, [11, 116, 109], ⟨24, true, (23403/62500)⟩⟩, ⟨.polynomial 105, [21, 116, 50], ⟨25, true, (330809/1000000)⟩⟩, ⟨.polynomial 66, [4, 118, 108], ⟨34, true, (401361/1000000)⟩⟩, ⟨.polynomial 3, [120, 118, 19], ⟨45, true, (187763/500000)⟩⟩, ⟨.polynomial 100, [121, 118, 13], ⟨14, true, (22507/62500)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (22507/62500)⟩, ⟨45, true, (187763/500000)⟩, ⟨34, true, (401361/1000000)⟩, ⟨25, true, (330809/1000000)⟩, ⟨24, true, (23403/62500)⟩, ⟨124, true, (730991/1000000)⟩, ⟨58, true, (731449/1000000)⟩, ⟨37, true, (215361/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 88, [121, 8, 104], ⟨48, true, (90213/250000)⟩⟩, ⟨.polynomial 67, [123, 117, 20], ⟨49, true, (80553/200000)⟩⟩, ⟨.polynomial 68, [122, 119, 31], ⟨57, true, (46381/125000)⟩⟩, ⟨.polynomial 69, [97, 0, 105], ⟨78, false, (206101/500000)⟩⟩, ⟨.polynomial 70, [123, 121, 13], ⟨17, true, (317141/1000000)⟩⟩, ⟨.polynomial 71, [124, 29, 55], ⟨18, true, (372339/1000000)⟩⟩, ⟨.polynomial 72, [123, 122, 32], ⟨79, true, (47233/125000)⟩⟩, ⟨.polynomial 101, [121, 59, 39], ⟨245, true, (330833/1000000)⟩⟩]
def state45 : List Endpoint := [⟨245, true, (330833/1000000)⟩, ⟨79, true, (47233/125000)⟩, ⟨18, true, (372339/1000000)⟩, ⟨17, true, (317141/1000000)⟩, ⟨78, false, (206101/500000)⟩, ⟨57, true, (46381/125000)⟩, ⟨49, true, (80553/200000)⟩, ⟨48, true, (90213/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨245, true, (330833/1000000)⟩, ⟨79, true, (47233/125000)⟩, ⟨18, true, (372339/1000000)⟩, ⟨17, true, (317141/1000000)⟩, ⟨78, false, (206101/500000)⟩, ⟨57, true, (46381/125000)⟩, ⟨49, true, (80553/200000)⟩, ⟨48, true, (90213/250000)⟩, ⟨14, true, (22507/62500)⟩, ⟨45, true, (187763/500000)⟩, ⟨34, true, (401361/1000000)⟩, ⟨25, true, (330809/1000000)⟩, ⟨24, true, (23403/62500)⟩, ⟨124, true, (730991/1000000)⟩, ⟨58, true, (731449/1000000)⟩, ⟨167, true, (131141/1000000)⟩, ⟨367, true, (23803/125000)⟩, ⟨127, true, (421951/1000000)⟩, ⟨279, true, (129393/500000)⟩, ⟨267, true, (182399/1000000)⟩, ⟨179, true, (76583/500000)⟩, ⟨168, false, (178393/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨178, false, (176997/500000)⟩, ⟨68, false, (179899/500000)⟩, ⟨678, true, (131599/1000000)⟩, ⟨568, true, (105863/250000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (146929/1000000)⟩, ⟨589, true, (350219/1000000)⟩, ⟨349, true, (208741/500000)⟩, ⟨258, true, (395109/1000000)⟩, ⟨125, true, (98661/250000)⟩, ⟨146, false, (104379/250000)⟩, ⟨123, true, (5406/15625)⟩, ⟨39, true, (415189/1000000)⟩, ⟨178, true, (135321/1000000)⟩, ⟨156, true, (158609/1000000)⟩, ⟨479, true, (118309/1000000)⟩, ⟨256, true, (28607/200000)⟩, ⟨38, true, (126439/1000000)⟩, ⟨149, true, (64783/500000)⟩, ⟨59, true, (137629/1000000)⟩, ⟨248, true, (136109/1000000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 25, 26, 28, 30, 35, 36, 38, 39, 41, 43, 44, 45, 47, 48, 51, 55, 57, 59, 62, 64, 68, 69, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 89, [60, 84, 17], ⟨147, false, (44653/125000)⟩⟩, ⟨.polynomial 75, [85, 20, 76], ⟨246, true, (368399/1000000)⟩⟩, ⟨.polynomial 90, [86, 20, 40], ⟨249, true, (94019/200000)⟩⟩, ⟨.polynomial 76, [86, 85, 30], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 77, [85, 20, 79], ⟨346, true, (47053/125000)⟩⟩, ⟨.polynomial 78, [84, 27, 77], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 79, [34, 80, 42], ⟨148, true, (1501/4000)⟩⟩, ⟨.polynomial 106, [82, 81, 32], ⟨468, true, (317599/1000000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (317599/1000000)⟩, ⟨148, true, (1501/4000)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, true, (47053/125000)⟩, ⟨129, true, (61593/200000)⟩, ⟨249, true, (94019/200000)⟩, ⟨246, true, (368399/1000000)⟩, ⟨147, false, (44653/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 4, [103, 22, 19, 48, 75], ⟨28, true, (62719/500000)⟩⟩, ⟨.polynomial 102, [21, 99, 20, 101, 74], ⟨26, true, (5941/62500)⟩⟩, ⟨.polynomial 7, [102, 24, 17, 100, 75], ⟨68, true, (147223/1000000)⟩⟩, ⟨.polynomial 8, [25, 99, 53, 13, 74], ⟨15, true, (136113/1000000)⟩⟩, ⟨.polynomial 9, [46, 55, 97, 25, 68], ⟨234, true, (138843/1000000)⟩⟩, ⟨.polynomial 103, [22, 97, 104, 13, 83], ⟨457, true, (23801/250000)⟩⟩, ⟨.polynomial 11, [22, 98, 105, 27, 84], ⟨147, true, (147061/1000000)⟩⟩, ⟨.polynomial 12, [2, 8, 28, 95, 69], ⟨248, true, (68841/500000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (68841/500000)⟩, ⟨147, true, (147061/1000000)⟩, ⟨457, true, (23801/250000)⟩, ⟨234, true, (138843/1000000)⟩, ⟨15, true, (136113/1000000)⟩, ⟨68, true, (147223/1000000)⟩, ⟨26, true, (5941/62500)⟩, ⟨28, true, (62719/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 107, [16, 57, 29, 92, 75], ⟨145, true, (64039/500000)⟩⟩, ⟨.polynomial 13, [5, 46, 31, 90, 68], ⟨59, true, (17557/125000)⟩⟩, ⟨.polynomial 17, [31, 91, 14, 1, 76], ⟨149, true, (32443/250000)⟩⟩, ⟨.polynomial 91, [32, 34, 102, 4, 65], ⟨146, true, (87697/500000)⟩⟩, ⟨.polynomial 108, [112, 46, 110, 12, 44], ⟨456, true, (38309/200000)⟩⟩, ⟨.polynomial 92, [19, 99, 104, 16, 54], ⟨236, true, (82953/500000)⟩⟩, ⟨.polynomial 93, [113, 39, 25, 106, 21], ⟨27, true, (38483/200000)⟩⟩, ⟨.polynomial 94, [28, 59, 26, 95, 27], ⟨157, true, (193363/1000000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (193363/1000000)⟩, ⟨27, true, (38483/200000)⟩, ⟨236, true, (82953/500000)⟩, ⟨456, true, (38309/200000)⟩, ⟨146, true, (87697/500000)⟩, ⟨149, true, (32443/250000)⟩, ⟨59, true, (17557/125000)⟩, ⟨145, true, (64039/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 83, [29, 95, 25, 96, 28], ⟨579, true, (168967/1000000)⟩⟩, ⟨.polynomial 18, [16, 19, 39, 110, 82], ⟨38, true, (1591/12500)⟩⟩, ⟨.polynomial 95, [40, 51, 15, 98, 70], ⟨78, true, (10951/62500)⟩⟩, ⟨.polynomial 109, [37, 110, 22, 121, 119, 61, 87], ⟨36, true, (119827/1000000)⟩⟩, ⟨.polynomial 29, [22, 18, 42, 6, 2, 67, 95], ⟨268, true, (96393/500000)⟩⟩, ⟨.polynomial 30, [43, 111, 58, 19, 11, 0, 92], ⟨256, true, (5861/40000)⟩⟩, ⟨.polynomial 35, [11, 8, 26, 25, 27, 108, 90], ⟨369, true, (103863/500000)⟩⟩, ⟨.polynomial 36, [18, 7, 44, 110, 65, 17, 85], ⟨257, true, (146493/1000000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (146493/1000000)⟩, ⟨369, true, (103863/500000)⟩, ⟨256, true, (5861/40000)⟩, ⟨268, true, (96393/500000)⟩, ⟨36, true, (119827/1000000)⟩, ⟨78, true, (10951/62500)⟩, ⟨38, true, (1591/12500)⟩, ⟨579, true, (168967/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 110, [45, 7, 13, 0, 28, 18, 91], ⟨157, true, (198557/1000000)⟩⟩, ⟨.polynomial 84, [124, 62, 34, 110, 39, 105, 97], ⟨479, true, (120021/1000000)⟩⟩, ⟨.polynomial 37, [28, 123, 48, 112, 8, 71, 101], ⟨168, true, (133433/1000000)⟩⟩, ⟨.polynomial 38, [49, 62, 64, 124, 17, 0, 98], ⟨156, true, (10023/62500)⟩⟩, ⟨.polynomial 96, [23, 63, 66, 119, 33, 114, 69], ⟨239, true, (238263/1000000)⟩⟩, ⟨.polynomial 111, [31, 120, 68, 115, 122, 1, 58], ⟨235, true, (45013/200000)⟩⟩, ⟨.polynomial 112, [131, 109, 20, 60, 73, 110, 42], ⟨359, true, (243391/1000000)⟩⟩, ⟨.polynomial 41, [26, 75, 52, 61, 73, 113, 93], ⟨278, true, (10041/62500)⟩⟩]
def state50 : List Endpoint := [⟨278, true, (10041/62500)⟩, ⟨359, true, (243391/1000000)⟩, ⟨235, true, (45013/200000)⟩, ⟨239, true, (238263/1000000)⟩, ⟨156, true, (10023/62500)⟩, ⟨168, true, (133433/1000000)⟩, ⟨479, true, (120021/1000000)⟩, ⟨157, true, (198557/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨278, true, (10041/62500)⟩, ⟨359, true, (243391/1000000)⟩, ⟨235, true, (45013/200000)⟩, ⟨239, true, (238263/1000000)⟩, ⟨156, true, (10023/62500)⟩, ⟨168, true, (133433/1000000)⟩, ⟨479, true, (120021/1000000)⟩, ⟨157, true, (198557/1000000)⟩, ⟨257, true, (146493/1000000)⟩, ⟨369, true, (103863/500000)⟩, ⟨256, true, (5861/40000)⟩, ⟨36, true, (119827/1000000)⟩, ⟨78, true, (10951/62500)⟩, ⟨38, true, (1591/12500)⟩, ⟨579, true, (168967/1000000)⟩, ⟨27, true, (38483/200000)⟩, ⟨236, true, (82953/500000)⟩, ⟨456, true, (38309/200000)⟩, ⟨146, true, (87697/500000)⟩, ⟨149, true, (32443/250000)⟩, ⟨59, true, (17557/125000)⟩, ⟨145, true, (64039/500000)⟩, ⟨248, true, (68841/500000)⟩, ⟨147, true, (147061/1000000)⟩, ⟨457, true, (23801/250000)⟩, ⟨68, true, (147223/1000000)⟩, ⟨26, true, (5941/62500)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, true, (47053/125000)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (368399/1000000)⟩, ⟨79, true, (47233/125000)⟩, ⟨57, true, (46381/125000)⟩, ⟨124, true, (730991/1000000)⟩, ⟨58, true, (731449/1000000)⟩, ⟨167, true, (131141/1000000)⟩, ⟨127, true, (421951/1000000)⟩, ⟨279, true, (129393/500000)⟩, ⟨267, true, (182399/1000000)⟩, ⟨179, true, (76583/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨178, false, (176997/500000)⟩, ⟨125, true, (98661/250000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 34, 35, 36, 38, 41, 45, 53, 54, 55, 57, 58, 59, 60, 62, 63, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 42, [33, 69, 19, 0, 29, 72, 57], ⟨178, true, (33933/250000)⟩⟩, ⟨.polynomial 85, [43, 70, 72, 1, 30, 71, 42], ⟨259, true, (226793/1000000)⟩⟩, ⟨.polynomial 43, [93, 71, 29, 33, 15, 16, 64], ⟨379, true, (104113/500000)⟩⟩, ⟨.polynomial 45, [18, 92, 85], ⟨24, true, (75683/200000)⟩⟩, ⟨.polynomial 46, [30, 92, 14], ⟨25, true, (334581/1000000)⟩⟩, ⟨.polynomial 47, [16, 89, 14], ⟨39, true, (420553/1000000)⟩⟩, ⟨.polynomial 48, [96, 94, 23], ⟨45, true, (75509/200000)⟩⟩, ⟨.polynomial 49, [97, 94, 25], ⟨14, true, (180697/500000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (180697/500000)⟩, ⟨45, true, (75509/200000)⟩, ⟨39, true, (420553/1000000)⟩, ⟨25, true, (334581/1000000)⟩, ⟨24, true, (75683/200000)⟩, ⟨379, true, (104113/500000)⟩, ⟨259, true, (226793/1000000)⟩, ⟨178, true, (33933/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 50, [97, 20, 80], ⟨48, true, (5644/15625)⟩⟩, ⟨.polynomial 97, [96, 34, 14], ⟨18, true, (46707/125000)⟩⟩, ⟨.polynomial 53, [26, 91, 86], ⟨123, true, (175953/500000)⟩⟩, ⟨.polynomial 98, [93, 19, 35], ⟨245, true, (334697/1000000)⟩⟩, ⟨.polynomial 86, [70, 42, 93], ⟨146, false, (51347/125000)⟩⟩, ⟨.polynomial 56, [95, 50, 19], ⟨249, true, (471807/1000000)⟩⟩, ⟨.polynomial 57, [24, 95, 18], ⟨125, true, (399893/1000000)⟩⟩, ⟨.polynomial 99, [23, 15, 85], ⟨258, true, (400149/1000000)⟩⟩]
def state52 : List Endpoint := [⟨258, true, (400149/1000000)⟩, ⟨125, true, (399893/1000000)⟩, ⟨249, true, (471807/1000000)⟩, ⟨146, false, (51347/125000)⟩, ⟨245, true, (334697/1000000)⟩, ⟨123, true, (175953/500000)⟩, ⟨18, true, (46707/125000)⟩, ⟨48, true, (5644/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 59, [95, 13, 22], ⟨349, true, (421247/1000000)⟩⟩, ⟨.polynomial 60, [40, 89, 16], ⟨148, true, (375793/1000000)⟩⟩, ⟨.polynomial 61, [88, 32, 87], ⟨589, true, (354967/1000000)⟩⟩, ⟨.polynomial 113, [40], ⟨134, false, (435961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [88, 102, 109, 35, 13, 8], ⟨457, true, (95997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 103, 110, 36, 13, 54], ⟨147, true, (73617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [89, 32, 110, 48, 108, 51, 93], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 103, 107, 49, 114, 25, 24], ⟨356, true, (5443/20000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (5443/20000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (73617/500000)⟩, ⟨457, true, (95997/1000000)⟩, ⟨134, false, (435961/500000)⟩, ⟨589, true, (354967/1000000)⟩, ⟨148, true, (375793/1000000)⟩, ⟨349, true, (421247/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [90, 104, 108, 50, 56, 32, 38], ⟨567, true, (23647/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [91, 105, 109, 51, 59, 9, 6], ⟨568, true, (213839/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 102, 113, 37, 38, 66, 25], ⟨678, true, (132037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 103, 114, 38, 58, 24, 66], ⟨679, true, (192861/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [91, 45, 116, 118, 24, 23], ⟨26, true, (96099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [92, 46, 117, 119, 20, 63], ⟨68, true, (18409/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [76, 5, 115, 118, 43, 57, 70], ⟨368, true, (9539/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [93, 5, 1, 119, 24, 106], ⟨456, true, (194141/1000000)⟩⟩]
def state54 : List Endpoint := [⟨456, true, (194141/1000000)⟩, ⟨368, true, (9539/62500)⟩, ⟨68, true, (18409/125000)⟩, ⟨26, true, (96099/1000000)⟩, ⟨679, true, (192861/1000000)⟩, ⟨678, true, (132037/1000000)⟩, ⟨568, true, (213839/500000)⟩, ⟨567, true, (23647/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [94, 102, 44, 64, 22, 82], ⟨178, false, (21739/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [93, 109, 114, 49, 19, 16, 52], ⟨469, true, (109831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [93, 13, 42, 116, 117, 112, 61], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [93, 53, 116, 65, 89, 17], ⟨168, false, (350277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [94, 14, 72, 118, 32, 128], ⟨27, true, (19299/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [81, 110, 75, 119, 66, 56, 14], ⟨179, true, (153329/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [83, 73, 76, 119, 71, 16], ⟨146, true, (8771/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [92, 18, 116, 118, 55, 69, 49], ⟨267, true, (93447/500000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (93447/500000)⟩, ⟨146, true, (8771/50000)⟩, ⟨179, true, (153329/1000000)⟩, ⟨27, true, (19299/100000)⟩, ⟨168, false, (350277/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨469, true, (109831/500000)⟩, ⟨178, false, (21739/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨267, true, (93447/500000)⟩, ⟨146, true, (8771/50000)⟩, ⟨179, true, (153329/1000000)⟩, ⟨27, true, (19299/100000)⟩, ⟨168, false, (350277/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨469, true, (109831/500000)⟩, ⟨178, false, (21739/62500)⟩, ⟨456, true, (194141/1000000)⟩, ⟨368, true, (9539/62500)⟩, ⟨68, true, (18409/125000)⟩, ⟨26, true, (96099/1000000)⟩, ⟨679, true, (192861/1000000)⟩, ⟨678, true, (132037/1000000)⟩, ⟨568, true, (213839/500000)⟩, ⟨567, true, (23647/125000)⟩, ⟨356, true, (5443/20000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (73617/500000)⟩, ⟨457, true, (95997/1000000)⟩, ⟨134, false, (435961/500000)⟩, ⟨589, true, (354967/1000000)⟩, ⟨349, true, (421247/1000000)⟩, ⟨258, true, (400149/1000000)⟩, ⟨125, true, (399893/1000000)⟩, ⟨249, true, (471807/1000000)⟩, ⟨146, false, (51347/125000)⟩, ⟨123, true, (175953/500000)⟩, ⟨39, true, (420553/1000000)⟩, ⟨379, true, (104113/500000)⟩, ⟨259, true, (226793/1000000)⟩, ⟨178, true, (33933/250000)⟩, ⟨239, true, (238263/1000000)⟩, ⟨156, true, (10023/62500)⟩, ⟨168, true, (133433/1000000)⟩, ⟨479, true, (120021/1000000)⟩, ⟨157, true, (198557/1000000)⟩, ⟨257, true, (146493/1000000)⟩, ⟨369, true, (103863/500000)⟩, ⟨256, true, (5861/40000)⟩, ⟨36, true, (119827/1000000)⟩, ⟨38, true, (1591/12500)⟩, ⟨579, true, (168967/1000000)⟩, ⟨149, true, (32443/250000)⟩, ⟨59, true, (17557/125000)⟩, ⟨248, true, (68841/500000)⟩, ⟨346, true, (47053/125000)⟩, ⟨129, true, (61593/200000)⟩, ⟨124, true, (730991/1000000)⟩, ⟨58, true, (731449/1000000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨349, false, (32107825089/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 34, 37, 38, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 59, 60, 62, 68, 69, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [60, 19, 84, 86, 32, 25, 30], ⟨279, true, (269661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 36, 30, 87, 28, 49, 48], ⟨127, true, (424271/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 78, 37, 81, 48, 11, 40], ⟨367, true, (4791/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [61, 79, 38, 82, 4, 37, 20], ⟨167, true, (65759/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [54, 17, 81, 19, 53, 14], ⟨78, true, (175733/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [61, 81, 47, 82, 103, 46, 33], ⟨37, true, (27089/125000)⟩⟩, ⟨.polynomial 0, [98, 19], ⟨58, true, (731887/1000000)⟩⟩, ⟨.polynomial 1, [87, 3], ⟨124, true, (91421/125000)⟩⟩]
def state56 : List Endpoint := [⟨124, true, (91421/125000)⟩, ⟨58, true, (731887/1000000)⟩, ⟨37, true, (27089/125000)⟩, ⟨78, true, (175733/1000000)⟩, ⟨167, true, (65759/500000)⟩, ⟨367, true, (4791/25000)⟩, ⟨127, true, (424271/1000000)⟩, ⟨279, true, (269661/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 2, [11, 104, 97], ⟨24, true, (37899/100000)⟩⟩, ⟨.polynomial 105, [20, 104, 48], ⟨25, true, (41953/125000)⟩⟩, ⟨.polynomial 66, [4, 106, 96], ⟨34, true, (50339/125000)⟩⟩, ⟨.polynomial 114, [51, 106, 27], ⟨35, true, (484977/1000000)⟩⟩, ⟨.polynomial 3, [109, 107, 20], ⟨45, true, (380141/1000000)⟩⟩, ⟨.polynomial 100, [110, 107, 14], ⟨14, true, (18071/50000)⟩⟩, ⟨.polynomial 88, [110, 9, 93], ⟨48, true, (361733/1000000)⟩⟩, ⟨.polynomial 67, [112, 106, 21], ⟨49, true, (202831/500000)⟩⟩]
def state57 : List Endpoint := [⟨49, true, (202831/500000)⟩, ⟨48, true, (361733/1000000)⟩, ⟨14, true, (18071/50000)⟩, ⟨45, true, (380141/1000000)⟩, ⟨35, true, (484977/1000000)⟩, ⟨34, true, (50339/125000)⟩, ⟨25, true, (41953/125000)⟩, ⟨24, true, (37899/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [111, 108, 31], ⟨57, true, (46897/125000)⟩⟩, ⟨.polynomial 69, [86, 0, 94], ⟨78, false, (204037/500000)⟩⟩, ⟨.polynomial 70, [112, 110, 14], ⟨17, true, (158759/500000)⟩⟩, ⟨.polynomial 71, [113, 29, 53], ⟨18, true, (74741/200000)⟩⟩, ⟨.polynomial 72, [112, 111, 32], ⟨79, true, (378861/1000000)⟩⟩, ⟨.polynomial 101, [110, 58, 40], ⟨245, true, (33549/100000)⟩⟩, ⟨.polynomial 89, [87, 111, 20], ⟨147, false, (44363/125000)⟩⟩, ⟨.polynomial 75, [112, 23, 103], ⟨246, true, (186447/500000)⟩⟩]
def state58 : List Endpoint := [⟨246, true, (186447/500000)⟩, ⟨147, false, (44363/125000)⟩, ⟨245, true, (33549/100000)⟩, ⟨79, true, (378861/1000000)⟩, ⟨18, true, (74741/200000)⟩, ⟨17, true, (158759/500000)⟩, ⟨78, false, (204037/500000)⟩, ⟨57, true, (46897/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 90, [113, 23, 59], ⟨249, true, (241341/500000)⟩⟩, ⟨.polynomial 76, [113, 112, 42], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 77, [112, 23, 106], ⟨346, true, (9441/25000)⟩⟩, ⟨.polynomial 78, [111, 32, 104], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 79, [46, 107, 59], ⟨148, true, (187983/500000)⟩⟩, ⟨.polynomial 4, [129, 22, 19, 70, 101], ⟨28, true, (63251/500000)⟩⟩, ⟨.polynomial 102, [21, 125, 20, 127, 100], ⟨26, true, (96317/1000000)⟩⟩, ⟨.polynomial 7, [128, 24, 16, 126, 101], ⟨68, true, (737/5000)⟩⟩]
def state59 : List Endpoint := [⟨68, true, (737/5000)⟩, ⟨26, true, (96317/1000000)⟩, ⟨28, true, (63251/500000)⟩, ⟨148, true, (187983/500000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨346, true, (9441/25000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨249, true, (241341/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨68, true, (737/5000)⟩, ⟨26, true, (96317/1000000)⟩, ⟨28, true, (63251/500000)⟩, ⟨148, true, (187983/500000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨346, true, (9441/25000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨249, true, (241341/500000)⟩, ⟨246, true, (186447/500000)⟩, ⟨147, false, (44363/125000)⟩, ⟨245, true, (33549/100000)⟩, ⟨79, true, (378861/1000000)⟩, ⟨18, true, (74741/200000)⟩, ⟨17, true, (158759/500000)⟩, ⟨78, false, (204037/500000)⟩, ⟨57, true, (46897/125000)⟩, ⟨49, true, (202831/500000)⟩, ⟨14, true, (18071/50000)⟩, ⟨45, true, (380141/1000000)⟩, ⟨35, true, (484977/1000000)⟩, ⟨34, true, (50339/125000)⟩, ⟨124, true, (91421/125000)⟩, ⟨58, true, (731887/1000000)⟩, ⟨167, true, (65759/500000)⟩, ⟨127, true, (424271/1000000)⟩, ⟨279, true, (269661/1000000)⟩, ⟨267, true, (93447/500000)⟩, ⟨179, true, (153329/1000000)⟩, ⟨168, false, (350277/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨178, false, (21739/62500)⟩, ⟨678, true, (132037/1000000)⟩, ⟨568, true, (213839/500000)⟩, ⟨356, true, (5443/20000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨134, false, (435961/500000)⟩, ⟨589, true, (354967/1000000)⟩, ⟨349, true, (421247/1000000)⟩, ⟨258, true, (400149/1000000)⟩, ⟨125, true, (399893/1000000)⟩, ⟨146, false, (51347/125000)⟩, ⟨123, true, (175953/500000)⟩, ⟨39, true, (420553/1000000)⟩, ⟨178, true, (33933/250000)⟩, ⟨156, true, (10023/62500)⟩, ⟨157, true, (198557/1000000)⟩, ⟨256, true, (5861/40000)⟩, ⟨149, true, (32443/250000)⟩, ⟨59, true, (17557/125000)⟩, ⟨248, true, (68841/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 28, 30, 31, 32, 34, 36, 37, 39, 45, 46, 48, 49, 52, 53, 54, 55, 56, 58, 59, 60, 63, 65, 68, 71, 75, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 8, [22, 92, 48, 12, 67], ⟨15, true, (6879/50000)⟩⟩, ⟨.polynomial 9, [42, 50, 90, 22, 61], ⟨234, true, (70263/500000)⟩⟩, ⟨.polynomial 103, [20, 90, 97, 12, 76], ⟨457, true, (48227/500000)⟩⟩, ⟨.polynomial 11, [20, 91, 98, 24, 77], ⟨147, true, (18411/125000)⟩⟩, ⟨.polynomial 12, [2, 7, 25, 88, 39], ⟨248, true, (69301/500000)⟩⟩, ⟨.polynomial 107, [15, 52, 26, 85, 68], ⟨145, true, (25779/200000)⟩⟩, ⟨.polynomial 104, [24, 38, 100, 87, 74], ⟨456, true, (12213/62500)⟩⟩, ⟨.polynomial 13, [6, 43, 29, 84, 64], ⟨59, true, (70961/500000)⟩⟩]
def state60 : List Endpoint := [⟨59, true, (70961/500000)⟩, ⟨456, true, (12213/62500)⟩, ⟨145, true, (25779/200000)⟩, ⟨248, true, (69301/500000)⟩, ⟨147, true, (18411/125000)⟩, ⟨457, true, (48227/500000)⟩, ⟨234, true, (70263/500000)⟩, ⟨15, true, (6879/50000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 17, [29, 85, 14, 2, 70], ⟨149, true, (3253/25000)⟩⟩, ⟨.polynomial 91, [30, 32, 96, 5, 61], ⟨146, true, (43987/250000)⟩⟩, ⟨.polynomial 92, [18, 92, 97, 15, 50], ⟨236, true, (169921/1000000)⟩⟩, ⟨.polynomial 93, [106, 35, 24, 99, 20], ⟨27, true, (9719/50000)⟩⟩, ⟨.polynomial 83, [27, 87, 23, 88, 26], ⟨579, true, (42961/250000)⟩⟩, ⟨.polynomial 18, [15, 17, 35, 102, 74], ⟨38, true, (127721/1000000)⟩⟩, ⟨.polynomial 95, [36, 45, 14, 90, 64], ⟨78, true, (35169/200000)⟩⟩, ⟨.polynomial 109, [35, 102, 20, 112, 111, 56, 79], ⟨36, true, (30183/250000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (30183/250000)⟩, ⟨78, true, (35169/200000)⟩, ⟨38, true, (127721/1000000)⟩, ⟨579, true, (42961/250000)⟩, ⟨27, true, (9719/50000)⟩, ⟨236, true, (169921/1000000)⟩, ⟨146, true, (43987/250000)⟩, ⟨149, true, (3253/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 29, [20, 17, 38, 5, 2, 62, 87], ⟨268, true, (789/4000)⟩⟩, ⟨.polynomial 30, [39, 103, 53, 18, 9, 0, 84], ⟨256, true, (148643/1000000)⟩⟩, ⟨.polynomial 35, [9, 7, 24, 23, 25, 100, 82], ⟨369, true, (210167/1000000)⟩⟩, ⟨.polynomial 36, [17, 64, 40, 102, 60, 16, 54], ⟨257, true, (74469/500000)⟩⟩, ⟨.polynomial 110, [41, 7, 11, 0, 26, 17, 83], ⟨157, true, (100967/500000)⟩⟩, ⟨.polynomial 84, [116, 57, 32, 102, 37, 97, 89], ⟨479, true, (60469/500000)⟩⟩, ⟨.polynomial 37, [26, 115, 44, 104, 8, 66, 93], ⟨168, true, (133817/1000000)⟩⟩, ⟨.polynomial 38, [45, 57, 59, 116, 15, 0, 90], ⟨156, true, (6449/40000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (6449/40000)⟩, ⟨168, true, (133817/1000000)⟩, ⟨479, true, (60469/500000)⟩, ⟨157, true, (100967/500000)⟩, ⟨257, true, (74469/500000)⟩, ⟨369, true, (210167/1000000)⟩, ⟨256, true, (148643/1000000)⟩, ⟨268, true, (789/4000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 96, [22, 58, 61, 111, 31, 106, 64], ⟨239, true, (246377/1000000)⟩⟩, ⟨.polynomial 111, [29, 112, 63, 107, 114, 1, 53], ⟨235, true, (46163/200000)⟩⟩, ⟨.polynomial 112, [45, 101, 18, 55, 68, 102, 40], ⟨359, true, (24879/100000)⟩⟩, ⟨.polynomial 41, [25, 70, 48, 56, 68, 105, 62], ⟨278, true, (161721/1000000)⟩⟩, ⟨.polynomial 42, [49, 103, 19, 0, 34, 106, 91], ⟨178, true, (67999/500000)⟩⟩, ⟨.polynomial 85, [68, 104, 106, 1, 35, 105, 59], ⟨259, true, (232507/1000000)⟩⟩, ⟨.polynomial 43, [49, 105, 34, 41, 16, 17, 98], ⟨379, true, (209677/1000000)⟩⟩, ⟨.polynomial 45, [19, 126, 119], ⟨24, true, (19019/50000)⟩⟩]
def state63 : List Endpoint := [⟨24, true, (19019/50000)⟩, ⟨379, true, (209677/1000000)⟩, ⟨259, true, (232507/1000000)⟩, ⟨178, true, (67999/500000)⟩, ⟨278, true, (161721/1000000)⟩, ⟨359, true, (24879/100000)⟩, ⟨235, true, (46163/200000)⟩, ⟨239, true, (246377/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨24, true, (19019/50000)⟩, ⟨379, true, (209677/1000000)⟩, ⟨259, true, (232507/1000000)⟩, ⟨178, true, (67999/500000)⟩, ⟨278, true, (161721/1000000)⟩, ⟨359, true, (24879/100000)⟩, ⟨235, true, (46163/200000)⟩, ⟨239, true, (246377/1000000)⟩, ⟨156, true, (6449/40000)⟩, ⟨168, true, (133817/1000000)⟩, ⟨479, true, (60469/500000)⟩, ⟨157, true, (100967/500000)⟩, ⟨257, true, (74469/500000)⟩, ⟨369, true, (210167/1000000)⟩, ⟨256, true, (148643/1000000)⟩, ⟨36, true, (30183/250000)⟩, ⟨78, true, (35169/200000)⟩, ⟨38, true, (127721/1000000)⟩, ⟨579, true, (42961/250000)⟩, ⟨27, true, (9719/50000)⟩, ⟨236, true, (169921/1000000)⟩, ⟨146, true, (43987/250000)⟩, ⟨149, true, (3253/25000)⟩, ⟨59, true, (70961/500000)⟩, ⟨456, true, (12213/62500)⟩, ⟨145, true, (25779/200000)⟩, ⟨248, true, (69301/500000)⟩, ⟨147, true, (18411/125000)⟩, ⟨457, true, (48227/500000)⟩, ⟨68, true, (737/5000)⟩, ⟨26, true, (96317/1000000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨346, true, (9441/25000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (186447/500000)⟩, ⟨79, true, (378861/1000000)⟩, ⟨57, true, (46897/125000)⟩, ⟨124, true, (91421/125000)⟩, ⟨58, true, (731887/1000000)⟩, ⟨167, true, (65759/500000)⟩, ⟨127, true, (424271/1000000)⟩, ⟨279, true, (269661/1000000)⟩, ⟨267, true, (93447/500000)⟩, ⟨179, true, (153329/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨356, true, (5443/20000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 36, 37, 38, 40, 43, 47, 53, 54, 55, 56, 57, 58, 59, 61, 65, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 46, [30, 90, 14], ⟨25, true, (8449/25000)⟩⟩, ⟨.polynomial 115, [16, 91, 46], ⟨35, true, (242941/500000)⟩⟩, ⟨.polynomial 47, [17, 88, 15], ⟨39, true, (423899/1000000)⟩⟩, ⟨.polynomial 48, [95, 93, 27], ⟨45, true, (11919/31250)⟩⟩, ⟨.polynomial 49, [96, 93, 25], ⟨14, true, (90487/250000)⟩⟩, ⟨.polynomial 50, [96, 21, 79], ⟨48, true, (72369/200000)⟩⟩, ⟨.polynomial 97, [95, 35, 15], ⟨18, true, (374217/1000000)⟩⟩, ⟨.polynomial 53, [27, 90, 85], ⟨123, true, (355921/1000000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (355921/1000000)⟩, ⟨18, true, (374217/1000000)⟩, ⟨48, true, (72369/200000)⟩, ⟨14, true, (90487/250000)⟩, ⟨45, true, (11919/31250)⟩, ⟨39, true, (423899/1000000)⟩, ⟨35, true, (242941/500000)⟩, ⟨25, true, (8449/25000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 98, [92, 20, 36], ⟨245, true, (42299/125000)⟩⟩, ⟨.polynomial 86, [69, 43, 92], ⟨146, false, (406281/1000000)⟩⟩, ⟨.polynomial 56, [94, 51, 20], ⟨249, true, (483599/1000000)⟩⟩, ⟨.polynomial 57, [25, 94, 19], ⟨125, true, (100717/250000)⟩⟩, ⟨.polynomial 99, [24, 16, 84], ⟨258, true, (403659/1000000)⟩⟩, ⟨.polynomial 59, [94, 14, 23], ⟨349, true, (84723/200000)⟩⟩, ⟨.polynomial 60, [41, 88, 17], ⟨148, true, (188143/500000)⟩⟩, ⟨.polynomial 61, [87, 33, 86], ⟨589, true, (89461/250000)⟩⟩]
def state65 : List Endpoint := [⟨589, true, (89461/250000)⟩, ⟨148, true, (188143/500000)⟩, ⟨349, true, (84723/200000)⟩, ⟨258, true, (403659/1000000)⟩, ⟨125, true, (100717/250000)⟩, ⟨249, true, (483599/1000000)⟩, ⟨146, false, (406281/1000000)⟩, ⟨245, true, (42299/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 113, [41], ⟨134, false, (174221/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [87, 101, 108, 36, 13, 8], ⟨457, true, (12127/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [88, 102, 109, 37, 13, 55], ⟨147, true, (147359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [88, 33, 109, 49, 107, 52, 92], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 102, 106, 50, 18, 26, 25], ⟨356, true, (278009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [89, 103, 107, 51, 57, 33, 39], ⟨567, true, (192041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [90, 104, 108, 52, 60, 9, 6], ⟨568, true, (107561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 101, 112, 38, 39, 67, 26], ⟨678, true, (661/5000)⟩⟩]
def state66 : List Endpoint := [⟨678, true, (661/5000)⟩, ⟨568, true, (107561/250000)⟩, ⟨567, true, (192041/1000000)⟩, ⟨356, true, (278009/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨147, true, (147359/1000000)⟩, ⟨457, true, (12127/125000)⟩, ⟨134, false, (174221/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 102, 113, 39, 59, 25, 67], ⟨679, true, (7733/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [90, 49, 115, 117, 25, 24], ⟨26, true, (96819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [91, 50, 116, 118, 20, 64], ⟨68, true, (18427/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [76, 5, 114, 117, 44, 58, 71], ⟨368, true, (38199/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [92, 5, 1, 118, 24, 105], ⟨456, true, (24643/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [93, 101, 45, 65, 22, 82], ⟨178, false, (68777/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [92, 108, 113, 50, 19, 16, 52], ⟨469, true, (1387/6250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [92, 13, 43, 115, 116, 111, 62], ⟨378, true, (60987/500000)⟩⟩]
def state67 : List Endpoint := [⟨378, true, (60987/500000)⟩, ⟨469, true, (1387/6250)⟩, ⟨178, false, (68777/200000)⟩, ⟨456, true, (24643/125000)⟩, ⟨368, true, (38199/250000)⟩, ⟨68, true, (18427/125000)⟩, ⟨26, true, (96819/1000000)⟩, ⟨679, true, (7733/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [92, 53, 115, 66, 88, 17], ⟨168, false, (345953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [93, 14, 73, 117, 33, 126], ⟨27, true, (194953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [81, 109, 76, 118, 67, 56, 14], ⟨179, true, (76749/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [83, 74, 77, 118, 72, 16], ⟨146, true, (175959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [91, 18, 115, 117, 28, 73, 24], ⟨127, true, (426417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [92, 19, 116, 118, 57, 71, 51], ⟨267, true, (94887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [93, 20, 117, 119, 45, 27, 40], ⟨279, true, (69207/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [93, 110, 49, 113, 71, 11, 52], ⟨367, true, (7691/40000)⟩⟩]
def state68 : List Endpoint := [⟨367, true, (7691/40000)⟩, ⟨279, true, (69207/250000)⟩, ⟨267, true, (94887/500000)⟩, ⟨127, true, (426417/1000000)⟩, ⟨146, true, (175959/1000000)⟩, ⟨179, true, (76749/500000)⟩, ⟨27, true, (194953/1000000)⟩, ⟨168, false, (345953/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨367, true, (7691/40000)⟩, ⟨279, true, (69207/250000)⟩, ⟨267, true, (94887/500000)⟩, ⟨127, true, (426417/1000000)⟩, ⟨146, true, (175959/1000000)⟩, ⟨179, true, (76749/500000)⟩, ⟨27, true, (194953/1000000)⟩, ⟨168, false, (345953/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨469, true, (1387/6250)⟩, ⟨178, false, (68777/200000)⟩, ⟨456, true, (24643/125000)⟩, ⟨68, true, (18427/125000)⟩, ⟨26, true, (96819/1000000)⟩, ⟨679, true, (7733/40000)⟩, ⟨678, true, (661/5000)⟩, ⟨568, true, (107561/250000)⟩, ⟨567, true, (192041/1000000)⟩, ⟨356, true, (278009/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨147, true, (147359/1000000)⟩, ⟨457, true, (12127/125000)⟩, ⟨134, false, (174221/200000)⟩, ⟨589, true, (89461/250000)⟩, ⟨349, true, (84723/200000)⟩, ⟨258, true, (403659/1000000)⟩, ⟨125, true, (100717/250000)⟩, ⟨146, false, (406281/1000000)⟩, ⟨123, true, (355921/1000000)⟩, ⟨39, true, (423899/1000000)⟩, ⟨35, true, (242941/500000)⟩, ⟨178, true, (67999/500000)⟩, ⟨156, true, (6449/40000)⟩, ⟨168, true, (133817/1000000)⟩, ⟨479, true, (60469/500000)⟩, ⟨157, true, (100967/500000)⟩, ⟨257, true, (74469/500000)⟩, ⟨256, true, (148643/1000000)⟩, ⟨36, true, (30183/250000)⟩, ⟨38, true, (127721/1000000)⟩, ⟨579, true, (42961/250000)⟩, ⟨149, true, (3253/25000)⟩, ⟨59, true, (70961/500000)⟩, ⟨248, true, (69301/500000)⟩, ⟨58, true, (731887/1000000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (33556144463/50000000000)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 32, 37, 38, 43, 48, 49, 50, 51, 52, 54, 55, 57, 58, 62, 63, 66, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [53, 68, 34, 71, 4, 33, 19], ⟨167, true, (823/6250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [46, 16, 70, 18, 45, 13], ⟨78, true, (176037/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 70, 42, 71, 32, 41, 31], ⟨37, true, (43679/200000)⟩⟩, ⟨.polynomial 0, [87, 18], ⟨58, true, (14641/20000)⟩⟩, ⟨.polynomial 1, [76, 3], ⟨124, true, (73153/100000)⟩⟩, ⟨.polynomial 2, [11, 93, 86], ⟨24, true, (380953/1000000)⟩⟩, ⟨.polynomial 105, [19, 93, 43], ⟨25, true, (169231/500000)⟩⟩, ⟨.polynomial 66, [4, 95, 85], ⟨34, true, (80879/200000)⟩⟩]
def state69 : List Endpoint := [⟨34, true, (80879/200000)⟩, ⟨25, true, (169231/500000)⟩, ⟨24, true, (380953/1000000)⟩, ⟨124, true, (73153/100000)⟩, ⟨58, true, (14641/20000)⟩, ⟨37, true, (43679/200000)⟩, ⟨78, true, (176037/1000000)⟩, ⟨167, true, (823/6250)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 114, [46, 95, 26], ⟨35, true, (491741/1000000)⟩⟩, ⟨.polynomial 3, [98, 96, 20], ⟨45, true, (47893/125000)⟩⟩, ⟨.polynomial 100, [99, 96, 14], ⟨14, true, (361959/1000000)⟩⟩, ⟨.polynomial 88, [99, 9, 82], ⟨48, true, (362037/1000000)⟩⟩, ⟨.polynomial 67, [101, 95, 21], ⟨49, true, (5099/12500)⟩⟩, ⟨.polynomial 68, [100, 97, 30], ⟨57, true, (378041/1000000)⟩⟩, ⟨.polynomial 69, [76, 0, 83], ⟨78, false, (405209/1000000)⟩⟩, ⟨.polynomial 70, [101, 99, 14], ⟨17, true, (3971/12500)⟩⟩]
def state70 : List Endpoint := [⟨17, true, (3971/12500)⟩, ⟨78, false, (405209/1000000)⟩, ⟨57, true, (378041/1000000)⟩, ⟨49, true, (5099/12500)⟩, ⟨48, true, (362037/1000000)⟩, ⟨14, true, (361959/1000000)⟩, ⟨45, true, (47893/125000)⟩, ⟨35, true, (491741/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 71, [102, 28, 49], ⟨18, true, (374233/1000000)⟩⟩, ⟨.polynomial 72, [101, 100, 31], ⟨79, true, (15173/40000)⟩⟩, ⟨.polynomial 101, [99, 54, 39], ⟨245, true, (169477/500000)⟩⟩, ⟨.polynomial 89, [78, 100, 22], ⟨147, false, (176379/500000)⟩⟩, ⟨.polynomial 75, [101, 22, 92], ⟨246, true, (187887/500000)⟩⟩, ⟨.polynomial 90, [102, 22, 55], ⟨249, true, (245383/500000)⟩⟩, ⟨.polynomial 76, [102, 101, 41], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 77, [101, 23, 95], ⟨346, true, (15131/40000)⟩⟩]
def state71 : List Endpoint := [⟨346, true, (15131/40000)⟩, ⟨129, true, (153987/500000)⟩, ⟨249, true, (245383/500000)⟩, ⟨246, true, (187887/500000)⟩, ⟨147, false, (176379/500000)⟩, ⟨245, true, (169477/500000)⟩, ⟨79, true, (15173/40000)⟩, ⟨18, true, (374233/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 78, [100, 32, 93], ⟨358, true, (153987/500000)⟩⟩, ⟨.polynomial 79, [45, 96, 56], ⟨148, true, (376357/1000000)⟩⟩, ⟨.polynomial 4, [117, 22, 19, 65, 91], ⟨28, true, (63551/500000)⟩⟩, ⟨.polynomial 102, [21, 114, 20, 116, 90], ⟨26, true, (24241/250000)⟩⟩, ⟨.polynomial 7, [117, 24, 16, 115, 91], ⟨68, true, (147463/1000000)⟩⟩, ⟨.polynomial 8, [25, 114, 71, 12, 90], ⟨15, true, (34577/250000)⟩⟩, ⟨.polynomial 9, [58, 73, 112, 25, 85], ⟨234, true, (70803/500000)⟩⟩, ⟨.polynomial 103, [21, 112, 119, 12, 98], ⟨457, true, (48663/500000)⟩⟩]
def state72 : List Endpoint := [⟨457, true, (48663/500000)⟩, ⟨234, true, (70803/500000)⟩, ⟨15, true, (34577/250000)⟩, ⟨68, true, (147463/1000000)⟩, ⟨26, true, (24241/250000)⟩, ⟨28, true, (63551/500000)⟩, ⟨148, true, (376357/1000000)⟩, ⟨358, true, (153987/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 11, [21, 113, 120, 27, 99], ⟨147, true, (147383/1000000)⟩⟩, ⟨.polynomial 12, [2, 7, 28, 110, 55], ⟨248, true, (139279/1000000)⟩⟩, ⟨.polynomial 107, [15, 75, 29, 107, 92], ⟨145, true, (129569/1000000)⟩⟩, ⟨.polynomial 104, [25, 51, 122, 109, 97], ⟨456, true, (49499/250000)⟩⟩, ⟨.polynomial 13, [6, 59, 32, 106, 88], ⟨59, true, (71369/500000)⟩⟩, ⟨.polynomial 17, [32, 107, 14, 2, 94], ⟨149, true, (130389/1000000)⟩⟩, ⟨.polynomial 91, [33, 37, 118, 5, 85], ⟨146, true, (88093/500000)⟩⟩, ⟨.polynomial 92, [18, 114, 119, 15, 66], ⟨236, true, (86303/500000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (86303/500000)⟩, ⟨146, true, (88093/500000)⟩, ⟨149, true, (130389/1000000)⟩, ⟨59, true, (71369/500000)⟩, ⟨456, true, (49499/250000)⟩, ⟨145, true, (129569/1000000)⟩, ⟨248, true, (139279/1000000)⟩, ⟨147, true, (147383/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨236, true, (86303/500000)⟩, ⟨146, true, (88093/500000)⟩, ⟨149, true, (130389/1000000)⟩, ⟨59, true, (71369/500000)⟩, ⟨456, true, (49499/250000)⟩, ⟨145, true, (129569/1000000)⟩, ⟨248, true, (139279/1000000)⟩, ⟨147, true, (147383/1000000)⟩, ⟨457, true, (48663/500000)⟩, ⟨234, true, (70803/500000)⟩, ⟨68, true, (147463/1000000)⟩, ⟨26, true, (24241/250000)⟩, ⟨28, true, (63551/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨346, true, (15131/40000)⟩, ⟨129, true, (153987/500000)⟩, ⟨249, true, (245383/500000)⟩, ⟨246, true, (187887/500000)⟩, ⟨147, false, (176379/500000)⟩, ⟨79, true, (15173/40000)⟩, ⟨17, true, (3971/12500)⟩, ⟨78, false, (405209/1000000)⟩, ⟨57, true, (378041/1000000)⟩, ⟨49, true, (5099/12500)⟩, ⟨35, true, (491741/1000000)⟩, ⟨34, true, (80879/200000)⟩, ⟨124, true, (73153/100000)⟩, ⟨58, true, (14641/20000)⟩, ⟨167, true, (823/6250)⟩, ⟨279, true, (69207/250000)⟩, ⟨267, true, (94887/500000)⟩, ⟨127, true, (426417/1000000)⟩, ⟨179, true, (76749/500000)⟩, ⟨168, false, (345953/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨178, false, (68777/200000)⟩, ⟨678, true, (661/5000)⟩, ⟨356, true, (278009/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨134, false, (174221/200000)⟩, ⟨589, true, (89461/250000)⟩, ⟨349, true, (84723/200000)⟩, ⟨258, true, (403659/1000000)⟩, ⟨125, true, (100717/250000)⟩, ⟨146, false, (406281/1000000)⟩, ⟨123, true, (355921/1000000)⟩, ⟨39, true, (423899/1000000)⟩, ⟨178, true, (67999/500000)⟩, ⟨156, true, (6449/40000)⟩, ⟨157, true, (100967/500000)⟩, ⟨256, true, (148643/1000000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 31, 32, 35, 36, 39, 41, 42, 43, 45, 47, 48, 50, 55, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 77, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 93, [93, 31, 20, 86, 18], ⟨27, true, (196171/1000000)⟩⟩, ⟨.polynomial 83, [23, 74, 20, 75, 22], ⟨579, true, (173823/1000000)⟩⟩, ⟨.polynomial 18, [14, 15, 29, 89, 63], ⟨38, true, (3199/25000)⟩⟩, ⟨.polynomial 95, [30, 39, 13, 77, 54], ⟨78, true, (88039/500000)⟩⟩, ⟨.polynomial 109, [29, 89, 18, 99, 98, 49, 68], ⟨36, true, (121407/1000000)⟩⟩, ⟨.polynomial 29, [18, 16, 32, 5, 2, 55, 75], ⟨268, true, (200103/1000000)⟩⟩, ⟨.polynomial 30, [33, 90, 46, 17, 9, 0, 72], ⟨256, true, (149889/1000000)⟩⟩, ⟨.polynomial 35, [9, 7, 22, 21, 23, 87, 71], ⟨369, true, (211707/1000000)⟩⟩]
def state74 : List Endpoint := [⟨369, true, (211707/1000000)⟩, ⟨256, true, (149889/1000000)⟩, ⟨268, true, (200103/1000000)⟩, ⟨36, true, (121407/1000000)⟩, ⟨78, true, (88039/500000)⟩, ⟨38, true, (3199/25000)⟩, ⟨579, true, (173823/1000000)⟩, ⟨27, true, (196171/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 36, [17, 57, 34, 89, 53, 16, 47], ⟨257, true, (150691/1000000)⟩⟩, ⟨.polynomial 110, [35, 7, 11, 0, 24, 17, 72], ⟨157, true, (204259/1000000)⟩⟩, ⟨.polynomial 84, [103, 50, 29, 89, 33, 84, 77], ⟨479, true, (30383/250000)⟩⟩, ⟨.polynomial 37, [24, 102, 38, 91, 8, 59, 81], ⟨168, true, (134003/1000000)⟩⟩, ⟨.polynomial 38, [39, 50, 52, 103, 15, 0, 78], ⟨156, true, (161709/1000000)⟩⟩, ⟨.polynomial 96, [22, 51, 54, 98, 29, 93, 57], ⟨239, true, (12591/50000)⟩⟩, ⟨.polynomial 111, [27, 99, 56, 94, 101, 1, 47], ⟨235, true, (117387/500000)⟩⟩, ⟨.polynomial 112, [39, 88, 18, 49, 61, 89, 36], ⟨359, true, (50623/200000)⟩⟩]
def state75 : List Endpoint := [⟨359, true, (50623/200000)⟩, ⟨235, true, (117387/500000)⟩, ⟨239, true, (12591/50000)⟩, ⟨156, true, (161709/1000000)⟩, ⟨168, true, (134003/1000000)⟩, ⟨479, true, (30383/250000)⟩, ⟨157, true, (204259/1000000)⟩, ⟨257, true, (150691/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 41, [25, 63, 42, 50, 61, 92, 55], ⟨278, true, (20317/125000)⟩⟩, ⟨.polynomial 42, [43, 90, 19, 0, 32, 93, 80], ⟨178, true, (136189/1000000)⟩⟩, ⟨.polynomial 85, [61, 91, 93, 1, 33, 92, 53], ⟨259, true, (47239/200000)⟩⟩, ⟨.polynomial 43, [43, 92, 32, 38, 16, 17, 86], ⟨379, true, (105447/500000)⟩⟩, ⟨.polynomial 45, [19, 113, 106], ⟨24, true, (382171/1000000)⟩⟩, ⟨.polynomial 46, [32, 113, 14], ⟨25, true, (339853/1000000)⟩⟩, ⟨.polynomial 115, [17, 114, 59], ⟨35, true, (7694/15625)⟩⟩, ⟨.polynomial 47, [18, 111, 15], ⟨39, true, (213057/500000)⟩⟩]
def state76 : List Endpoint := [⟨39, true, (213057/500000)⟩, ⟨35, true, (7694/15625)⟩, ⟨25, true, (339853/1000000)⟩, ⟨24, true, (382171/1000000)⟩, ⟨379, true, (105447/500000)⟩, ⟨259, true, (47239/200000)⟩, ⟨178, true, (136189/1000000)⟩, ⟨278, true, (20317/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 48, [118, 116, 28], ⟨45, true, (95999/250000)⟩⟩, ⟨.polynomial 49, [119, 116, 26], ⟨14, true, (181093/500000)⟩⟩, ⟨.polynomial 50, [119, 22, 102], ⟨48, true, (181039/500000)⟩⟩, ⟨.polynomial 97, [118, 37, 15], ⟨18, true, (187233/500000)⟩⟩, ⟨.polynomial 53, [28, 113, 108], ⟨123, true, (179303/500000)⟩⟩, ⟨.polynomial 98, [115, 20, 37], ⟨245, true, (341017/1000000)⟩⟩, ⟨.polynomial 86, [94, 47, 115], ⟨146, false, (403401/1000000)⟩⟩, ⟨.polynomial 56, [117, 60, 20], ⟨249, true, (3071/6250)⟩⟩]
def state77 : List Endpoint := [⟨249, true, (3071/6250)⟩, ⟨146, false, (403401/1000000)⟩, ⟨245, true, (341017/1000000)⟩, ⟨123, true, (179303/500000)⟩, ⟨18, true, (187233/500000)⟩, ⟨48, true, (181039/500000)⟩, ⟨14, true, (181093/500000)⟩, ⟨45, true, (95999/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 57, [25, 117, 19], ⟨125, true, (202299/500000)⟩⟩, ⟨.polynomial 99, [24, 16, 107], ⟨258, true, (406227/1000000)⟩⟩, ⟨.polynomial 59, [117, 14, 23], ⟨349, true, (212713/500000)⟩⟩, ⟨.polynomial 60, [42, 111, 17], ⟨148, true, (94143/250000)⟩⟩, ⟨.polynomial 61, [110, 34, 109], ⟨589, true, (359823/1000000)⟩⟩, ⟨.polynomial 113, [42], ⟨134, false, (870431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [110, 124, 131, 37, 13, 8], ⟨457, true, (97719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [111, 125, 132, 38, 13, 65], ⟨147, true, (147413/1000000)⟩⟩]
def state78 : List Endpoint := [⟨147, true, (147413/1000000)⟩, ⟨457, true, (97719/1000000)⟩, ⟨134, false, (870431/1000000)⟩, ⟨589, true, (359823/1000000)⟩, ⟨148, true, (94143/250000)⟩, ⟨349, true, (212713/500000)⟩, ⟨258, true, (406227/1000000)⟩, ⟨125, true, (202299/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨147, true, (147413/1000000)⟩, ⟨457, true, (97719/1000000)⟩, ⟨134, false, (870431/1000000)⟩, ⟨589, true, (359823/1000000)⟩, ⟨148, true, (94143/250000)⟩, ⟨349, true, (212713/500000)⟩, ⟨258, true, (406227/1000000)⟩, ⟨125, true, (202299/500000)⟩, ⟨249, true, (3071/6250)⟩, ⟨146, false, (403401/1000000)⟩, ⟨123, true, (179303/500000)⟩, ⟨18, true, (187233/500000)⟩, ⟨48, true, (181039/500000)⟩, ⟨45, true, (95999/250000)⟩, ⟨39, true, (213057/500000)⟩, ⟨35, true, (7694/15625)⟩, ⟨25, true, (339853/1000000)⟩, ⟨24, true, (382171/1000000)⟩, ⟨379, true, (105447/500000)⟩, ⟨259, true, (47239/200000)⟩, ⟨178, true, (136189/1000000)⟩, ⟨359, true, (50623/200000)⟩, ⟨235, true, (117387/500000)⟩, ⟨239, true, (12591/50000)⟩, ⟨156, true, (161709/1000000)⟩, ⟨168, true, (134003/1000000)⟩, ⟨479, true, (30383/250000)⟩, ⟨157, true, (204259/1000000)⟩, ⟨257, true, (150691/1000000)⟩, ⟨369, true, (211707/1000000)⟩, ⟨256, true, (149889/1000000)⟩, ⟨36, true, (121407/1000000)⟩, ⟨78, true, (88039/500000)⟩, ⟨38, true, (3199/25000)⟩, ⟨579, true, (173823/1000000)⟩, ⟨236, true, (86303/500000)⟩, ⟨146, true, (88093/500000)⟩, ⟨149, true, (130389/1000000)⟩, ⟨59, true, (71369/500000)⟩, ⟨456, true, (49499/250000)⟩, ⟨248, true, (139279/1000000)⟩, ⟨26, true, (24241/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨346, true, (15131/40000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (187887/500000)⟩, ⟨79, true, (15173/40000)⟩, ⟨57, true, (378041/1000000)⟩, ⟨124, true, (73153/100000)⟩, ⟨58, true, (14641/20000)⟩, ⟨167, true, (823/6250)⟩, ⟨267, true, (94887/500000)⟩, ⟨127, true, (426417/1000000)⟩, ⟨179, true, (76749/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 51, 53, 54, 55, 57, 59, 62, 66, 67, 68, 70, 71, 72, 74, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 89, 93, 41, 15, 22, 21], ⟨356, true, (282499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 90, 94, 42, 48, 29, 35], ⟨567, true, (97027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [78, 91, 95, 43, 51, 8, 5], ⟨568, true, (432011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 88, 99, 34, 35, 57, 23], ⟨678, true, (33071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 89, 100, 35, 50, 22, 57], ⟨679, true, (38737/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [78, 44, 102, 104, 22, 21], ⟨26, true, (24329/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 45, 103, 105, 18, 55], ⟨68, true, (147469/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [66, 5, 101, 104, 40, 49, 61], ⟨368, true, (76447/500000)⟩⟩]
def state79 : List Endpoint := [⟨368, true, (76447/500000)⟩, ⟨68, true, (147469/1000000)⟩, ⟨26, true, (24329/250000)⟩, ⟨679, true, (38737/200000)⟩, ⟨678, true, (33071/250000)⟩, ⟨568, true, (432011/1000000)⟩, ⟨567, true, (97027/500000)⟩, ⟨356, true, (282499/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [80, 5, 1, 105, 21, 92], ⟨456, true, (199189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [81, 88, 41, 56, 20, 71], ⟨178, false, (68233/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [80, 95, 100, 45, 18, 15, 47], ⟨469, true, (223471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [80, 47, 101, 56, 76, 15], ⟨168, false, (171593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [81, 12, 64, 103, 29, 112], ⟨27, true, (49191/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [70, 95, 64, 104, 57, 50, 68], ⟨179, true, (153623/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [72, 64, 65, 104, 62, 14], ⟨146, true, (176191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [79, 16, 101, 103, 25, 63, 22], ⟨127, true, (428521/1000000)⟩⟩]
def state80 : List Endpoint := [⟨127, true, (428521/1000000)⟩, ⟨146, true, (176191/1000000)⟩, ⟨179, true, (153623/1000000)⟩, ⟨27, true, (49191/250000)⟩, ⟨168, false, (171593/500000)⟩, ⟨469, true, (223471/1000000)⟩, ⟨178, false, (68233/200000)⟩, ⟨456, true, (199189/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [80, 17, 102, 104, 51, 61, 46], ⟨267, true, (47893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [81, 18, 103, 105, 40, 25, 36], ⟨279, true, (281521/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [81, 96, 44, 99, 61, 10, 47], ⟨367, true, (3853/20000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [82, 97, 45, 100, 4, 44, 74], ⟨167, true, (131757/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [76, 16, 99, 18, 69, 13], ⟨78, true, (176177/1000000)⟩⟩, ⟨.polynomial 0, [115, 17], ⟨58, true, (366067/500000)⟩⟩, ⟨.polynomial 1, [104, 2], ⟨124, true, (731607/1000000)⟩⟩, ⟨.polynomial 2, [10, 121, 114], ⟨24, true, (95691/250000)⟩⟩]
def state81 : List Endpoint := [⟨24, true, (95691/250000)⟩, ⟨124, true, (731607/1000000)⟩, ⟨58, true, (366067/500000)⟩, ⟨78, true, (176177/1000000)⟩, ⟨167, true, (131757/1000000)⟩, ⟨367, true, (3853/20000)⟩, ⟨279, true, (281521/1000000)⟩, ⟨267, true, (47893/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨24, true, (95691/250000)⟩, ⟨124, true, (731607/1000000)⟩, ⟨58, true, (366067/500000)⟩, ⟨78, true, (176177/1000000)⟩, ⟨167, true, (131757/1000000)⟩, ⟨367, true, (3853/20000)⟩, ⟨279, true, (281521/1000000)⟩, ⟨267, true, (47893/250000)⟩, ⟨127, true, (428521/1000000)⟩, ⟨146, true, (176191/1000000)⟩, ⟨179, true, (153623/1000000)⟩, ⟨168, false, (171593/500000)⟩, ⟨469, true, (223471/1000000)⟩, ⟨178, false, (68233/200000)⟩, ⟨456, true, (199189/1000000)⟩, ⟨68, true, (147469/1000000)⟩, ⟨26, true, (24329/250000)⟩, ⟨679, true, (38737/200000)⟩, ⟨678, true, (33071/250000)⟩, ⟨568, true, (432011/1000000)⟩, ⟨567, true, (97027/500000)⟩, ⟨356, true, (282499/1000000)⟩, ⟨147, true, (147413/1000000)⟩, ⟨457, true, (97719/1000000)⟩, ⟨134, false, (870431/1000000)⟩, ⟨589, true, (359823/1000000)⟩, ⟨349, true, (212713/500000)⟩, ⟨258, true, (406227/1000000)⟩, ⟨125, true, (202299/500000)⟩, ⟨146, false, (403401/1000000)⟩, ⟨123, true, (179303/500000)⟩, ⟨39, true, (213057/500000)⟩, ⟨178, true, (136189/1000000)⟩, ⟨156, true, (161709/1000000)⟩, ⟨168, true, (134003/1000000)⟩, ⟨479, true, (30383/250000)⟩, ⟨157, true, (204259/1000000)⟩, ⟨257, true, (150691/1000000)⟩, ⟨256, true, (149889/1000000)⟩, ⟨36, true, (121407/1000000)⟩, ⟨38, true, (3199/25000)⟩, ⟨149, true, (130389/1000000)⟩, ⟨59, true, (71369/500000)⟩, ⟨248, true, (139279/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 38, 44, 48, 49, 50, 51, 52, 54, 55, 57, 61, 62, 64, 66, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 105, [16, 89, 38], ⟨25, true, (68041/200000)⟩⟩, ⟨.polynomial 114, [40, 90, 22], ⟨35, true, (248453/500000)⟩⟩, ⟨.polynomial 3, [93, 91, 16], ⟨45, true, (385189/1000000)⟩⟩, ⟨.polynomial 100, [94, 91, 12], ⟨14, true, (362191/1000000)⟩⟩, ⟨.polynomial 88, [94, 7, 77], ⟨48, true, (362177/1000000)⟩⟩, ⟨.polynomial 67, [96, 90, 17], ⟨49, true, (409471/1000000)⟩⟩, ⟨.polynomial 68, [95, 92, 26], ⟨57, true, (190027/500000)⟩⟩, ⟨.polynomial 69, [71, 0, 78], ⟨78, false, (100799/250000)⟩⟩]
def state82 : List Endpoint := [⟨78, false, (100799/250000)⟩, ⟨57, true, (190027/500000)⟩, ⟨49, true, (409471/1000000)⟩, ⟨48, true, (362177/1000000)⟩, ⟨14, true, (362191/1000000)⟩, ⟨45, true, (385189/1000000)⟩, ⟨35, true, (248453/500000)⟩, ⟨25, true, (68041/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 71, [96, 23, 42], ⟨18, true, (46809/125000)⟩⟩, ⟨.polynomial 72, [95, 94, 26], ⟨79, true, (75937/200000)⟩⟩, ⟨.polynomial 101, [93, 47, 33], ⟨245, true, (34141/100000)⟩⟩, ⟨.polynomial 75, [94, 18, 85], ⟨246, true, (94393/250000)⟩⟩, ⟨.polynomial 90, [95, 18, 47], ⟨249, true, (496053/1000000)⟩⟩, ⟨.polynomial 77, [93, 18, 87], ⟨346, true, (7573/20000)⟩⟩, ⟨.polynomial 79, [36, 87, 46], ⟨148, true, (188301/500000)⟩⟩, ⟨.polynomial 4, [108, 17, 14, 55, 82], ⟨28, true, (63729/500000)⟩⟩]
def state83 : List Endpoint := [⟨28, true, (63729/500000)⟩, ⟨148, true, (188301/500000)⟩, ⟨346, true, (7573/20000)⟩, ⟨249, true, (496053/1000000)⟩, ⟨246, true, (94393/250000)⟩, ⟨245, true, (34141/100000)⟩, ⟨79, true, (75937/200000)⟩, ⟨18, true, (46809/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 102, [16, 105, 15, 107, 81], ⟨26, true, (97443/1000000)⟩⟩, ⟨.polynomial 7, [108, 19, 12, 106, 82], ⟨68, true, (73747/500000)⟩⟩, ⟨.polynomial 8, [20, 105, 60, 9, 81], ⟨15, true, (8669/62500)⟩⟩, ⟨.polynomial 116, [19, 27, 111, 102, 80], ⟨27, true, (197977/1000000)⟩⟩, ⟨.polynomial 9, [50, 63, 104, 21, 77], ⟨234, true, (142357/1000000)⟩⟩, ⟨.polynomial 11, [17, 104, 111, 22, 90], ⟨147, true, (4607/31250)⟩⟩, ⟨.polynomial 117, [112, 9, 16, 105, 91], ⟨479, true, (1907/15625)⟩⟩, ⟨.polynomial 12, [2, 8, 24, 102, 47], ⟨248, true, (139759/1000000)⟩⟩]
def state84 : List Endpoint := [⟨248, true, (139759/1000000)⟩, ⟨479, true, (1907/15625)⟩, ⟨147, true, (4607/31250)⟩, ⟨234, true, (142357/1000000)⟩, ⟨27, true, (197977/1000000)⟩, ⟨15, true, (8669/62500)⟩, ⟨68, true, (73747/500000)⟩, ⟨26, true, (97443/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 107, [13, 65, 25, 99, 84], ⟨145, true, (32513/250000)⟩⟩, ⟨.polynomial 104, [22, 44, 114, 101, 89], ⟨456, true, (199777/1000000)⟩⟩, ⟨.polynomial 13, [7, 51, 28, 98, 80], ⟨59, true, (35813/250000)⟩⟩, ⟨.polynomial 17, [28, 99, 72, 2, 86], ⟨149, true, (130577/1000000)⟩⟩, ⟨.polynomial 91, [29, 32, 110, 6, 78], ⟨146, true, (176299/1000000)⟩⟩, ⟨.polynomial 118, [120, 50, 118, 15, 81], ⟨36, true, (121997/1000000)⟩⟩, ⟨.polynomial 92, [18, 107, 112, 16, 59], ⟨236, true, (174339/1000000)⟩⟩, ⟨.polynomial 119, [121, 68, 24, 114, 84], ⟨457, true, (19587/200000)⟩⟩]
def state85 : List Endpoint := [⟨457, true, (19587/200000)⟩, ⟨236, true, (174339/1000000)⟩, ⟨36, true, (121997/1000000)⟩, ⟨146, true, (176299/1000000)⟩, ⟨149, true, (130577/1000000)⟩, ⟨59, true, (35813/250000)⟩, ⟨456, true, (199777/1000000)⟩, ⟨145, true, (32513/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 83, [25, 102, 22, 103, 24], ⟨579, true, (175239/1000000)⟩⟩, ⟨.polynomial 18, [17, 77, 35, 117, 91], ⟨38, true, (1281/10000)⟩⟩, ⟨.polynomial 95, [36, 52, 16, 105, 82], ⟨78, true, (176199/1000000)⟩⟩, ⟨.polynomial 29, [79, 18, 37, 4, 1, 73, 102], ⟨268, true, (201943/1000000)⟩⟩, ⟨.polynomial 30, [38, 117, 61, 19, 9, 0, 99], ⟨256, true, (37683/250000)⟩⟩, ⟨.polynomial 35, [9, 6, 82, 23, 24, 114, 98], ⟨369, true, (2127/10000)⟩⟩, ⟨.polynomial 36, [17, 74, 39, 116, 68, 6, 62], ⟨257, true, (151921/1000000)⟩⟩, ⟨.polynomial 110, [40, 6, 11, 0, 84, 7, 99], ⟨157, true, (205907/1000000)⟩⟩]
def state86 : List Endpoint := [⟨157, true, (205907/1000000)⟩, ⟨257, true, (151921/1000000)⟩, ⟨369, true, (2127/10000)⟩, ⟨256, true, (37683/250000)⟩, ⟨268, true, (201943/1000000)⟩, ⟨78, true, (176199/1000000)⟩, ⟨38, true, (1281/10000)⟩, ⟨579, true, (175239/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨157, true, (205907/1000000)⟩, ⟨257, true, (151921/1000000)⟩, ⟨369, true, (2127/10000)⟩, ⟨256, true, (37683/250000)⟩, ⟨78, true, (176199/1000000)⟩, ⟨38, true, (1281/10000)⟩, ⟨579, true, (175239/1000000)⟩, ⟨457, true, (19587/200000)⟩, ⟨236, true, (174339/1000000)⟩, ⟨36, true, (121997/1000000)⟩, ⟨146, true, (176299/1000000)⟩, ⟨149, true, (130577/1000000)⟩, ⟨59, true, (35813/250000)⟩, ⟨456, true, (199777/1000000)⟩, ⟨145, true, (32513/250000)⟩, ⟨248, true, (139759/1000000)⟩, ⟨479, true, (1907/15625)⟩, ⟨147, true, (4607/31250)⟩, ⟨234, true, (142357/1000000)⟩, ⟨27, true, (197977/1000000)⟩, ⟨68, true, (73747/500000)⟩, ⟨26, true, (97443/1000000)⟩, ⟨346, true, (7573/20000)⟩, ⟨249, true, (496053/1000000)⟩, ⟨246, true, (94393/250000)⟩, ⟨79, true, (75937/200000)⟩, ⟨78, false, (100799/250000)⟩, ⟨57, true, (190027/500000)⟩, ⟨49, true, (409471/1000000)⟩, ⟨35, true, (248453/500000)⟩, ⟨124, true, (731607/1000000)⟩, ⟨58, true, (366067/500000)⟩, ⟨167, true, (131757/1000000)⟩, ⟨279, true, (281521/1000000)⟩, ⟨267, true, (47893/250000)⟩, ⟨127, true, (428521/1000000)⟩, ⟨179, true, (153623/1000000)⟩, ⟨168, false, (171593/500000)⟩, ⟨178, false, (68233/200000)⟩, ⟨356, true, (282499/1000000)⟩, ⟨134, false, (870431/1000000)⟩, ⟨589, true, (359823/1000000)⟩, ⟨349, true, (212713/500000)⟩, ⟨258, true, (406227/1000000)⟩, ⟨125, true, (202299/500000)⟩, ⟨146, false, (403401/1000000)⟩, ⟨123, true, (179303/500000)⟩, ⟨39, true, (213057/500000)⟩, ⟨178, true, (136189/1000000)⟩, ⟨156, true, (161709/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 30, 32, 33, 34, 38, 41, 42, 44, 46, 47, 48, 50, 51, 53, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 37, [50, 94, 31, 83, 5, 49, 73], ⟨168, true, (33527/250000)⟩⟩, ⟨.polynomial 38, [32, 54, 42, 95, 13, 0, 70], ⟨156, true, (81013/500000)⟩⟩, ⟨.polynomial 96, [20, 55, 44, 90, 25, 85, 47], ⟨239, true, (255481/1000000)⟩⟩, ⟨.polynomial 111, [53, 91, 46, 86, 93, 1, 40], ⟨235, true, (29681/125000)⟩⟩, ⟨.polynomial 112, [33, 80, 16, 56, 51, 81, 30], ⟨359, true, (256237/1000000)⟩⟩, ⟨.polynomial 41, [23, 53, 35, 57, 51, 84, 45], ⟨278, true, (40777/250000)⟩⟩, ⟨.polynomial 42, [36, 82, 17, 0, 57, 85, 72], ⟨178, true, (136319/1000000)⟩⟩, ⟨.polynomial 85, [51, 83, 85, 1, 58, 84, 45], ⟨259, true, (119353/500000)⟩⟩]
def state87 : List Endpoint := [⟨259, true, (119353/500000)⟩, ⟨178, true, (136319/1000000)⟩, ⟨278, true, (40777/250000)⟩, ⟨359, true, (256237/1000000)⟩, ⟨235, true, (29681/125000)⟩, ⟨239, true, (255481/1000000)⟩, ⟨156, true, (81013/500000)⟩, ⟨168, true, (33527/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 43, [37, 84, 58, 33, 13, 14, 78], ⟨379, true, (52951/250000)⟩⟩, ⟨.polynomial 45, [28, 105, 98], ⟨24, true, (383977/1000000)⟩⟩, ⟨.polynomial 46, [31, 105, 13], ⟨25, true, (13647/40000)⟩⟩, ⟨.polynomial 115, [20, 106, 50], ⟨35, true, (62187/125000)⟩⟩, ⟨.polynomial 47, [21, 103, 14], ⟨39, true, (427697/1000000)⟩⟩, ⟨.polynomial 48, [110, 108, 26], ⟨45, true, (385777/1000000)⟩⟩, ⟨.polynomial 49, [111, 108, 24], ⟨14, true, (362299/1000000)⟩⟩, ⟨.polynomial 50, [111, 19, 94], ⟨48, true, (362199/1000000)⟩⟩]
def state88 : List Endpoint := [⟨48, true, (362199/1000000)⟩, ⟨14, true, (362299/1000000)⟩, ⟨45, true, (385777/1000000)⟩, ⟨39, true, (427697/1000000)⟩, ⟨35, true, (62187/125000)⟩, ⟨25, true, (13647/40000)⟩, ⟨24, true, (383977/1000000)⟩, ⟨379, true, (52951/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 97, [110, 36, 15], ⟨18, true, (187301/500000)⟩⟩, ⟨.polynomial 53, [25, 105, 100], ⟨123, true, (360339/1000000)⟩⟩, ⟨.polynomial 98, [107, 19, 25], ⟨245, true, (42857/125000)⟩⟩, ⟨.polynomial 86, [86, 43, 107], ⟨146, false, (401603/1000000)⟩⟩, ⟨.polynomial 56, [109, 53, 36], ⟨249, true, (496569/1000000)⟩⟩, ⟨.polynomial 57, [24, 109, 19], ⟨125, true, (202879/500000)⟩⟩, ⟨.polynomial 99, [23, 16, 99], ⟨258, true, (408029/1000000)⟩⟩, ⟨.polynomial 59, [109, 14, 39], ⟨349, true, (106713/250000)⟩⟩]
def state89 : List Endpoint := [⟨349, true, (106713/250000)⟩, ⟨258, true, (408029/1000000)⟩, ⟨125, true, (202879/500000)⟩, ⟨249, true, (496569/1000000)⟩, ⟨146, false, (401603/1000000)⟩, ⟨245, true, (42857/125000)⟩, ⟨123, true, (360339/1000000)⟩, ⟨18, true, (187301/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 60, [41, 103, 17], ⟨148, true, (376743/1000000)⟩⟩, ⟨.polynomial 61, [102, 31, 101], ⟨589, true, (361239/1000000)⟩⟩, ⟨.polynomial 113, [40], ⟨134, false, (217487/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [102, 116, 123, 46, 13, 8], ⟨457, true, (98207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [103, 117, 124, 47, 13, 58], ⟨147, true, (147439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [104, 118, 125, 48, 57, 8], ⟨479, true, (61059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [104, 117, 121, 51, 18, 26, 25], ⟨356, true, (57137/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [105, 118, 122, 52, 58, 32, 37], ⟨567, true, (195473/1000000)⟩⟩]
def state90 : List Endpoint := [⟨567, true, (195473/1000000)⟩, ⟨356, true, (57137/200000)⟩, ⟨479, true, (61059/500000)⟩, ⟨147, true, (147439/1000000)⟩, ⟨457, true, (98207/1000000)⟩, ⟨134, false, (217487/250000)⟩, ⟨589, true, (361239/1000000)⟩, ⟨148, true, (376743/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨567, true, (195473/1000000)⟩, ⟨356, true, (57137/200000)⟩, ⟨479, true, (61059/500000)⟩, ⟨147, true, (147439/1000000)⟩, ⟨457, true, (98207/1000000)⟩, ⟨134, false, (217487/250000)⟩, ⟨589, true, (361239/1000000)⟩, ⟨148, true, (376743/1000000)⟩, ⟨349, true, (106713/250000)⟩, ⟨258, true, (408029/1000000)⟩, ⟨125, true, (202879/500000)⟩, ⟨249, true, (496569/1000000)⟩, ⟨146, false, (401603/1000000)⟩, ⟨123, true, (360339/1000000)⟩, ⟨18, true, (187301/500000)⟩, ⟨48, true, (362199/1000000)⟩, ⟨45, true, (385777/1000000)⟩, ⟨39, true, (427697/1000000)⟩, ⟨25, true, (13647/40000)⟩, ⟨24, true, (383977/1000000)⟩, ⟨379, true, (52951/250000)⟩, ⟨259, true, (119353/500000)⟩, ⟨178, true, (136319/1000000)⟩, ⟨239, true, (255481/1000000)⟩, ⟨156, true, (81013/500000)⟩, ⟨168, true, (33527/250000)⟩, ⟨157, true, (205907/1000000)⟩, ⟨257, true, (151921/1000000)⟩, ⟨369, true, (2127/10000)⟩, ⟨256, true, (37683/250000)⟩, ⟨78, true, (176199/1000000)⟩, ⟨38, true, (1281/10000)⟩, ⟨236, true, (174339/1000000)⟩, ⟨36, true, (121997/1000000)⟩, ⟨146, true, (176299/1000000)⟩, ⟨149, true, (130577/1000000)⟩, ⟨59, true, (35813/250000)⟩, ⟨456, true, (199777/1000000)⟩, ⟨248, true, (139759/1000000)⟩, ⟨26, true, (97443/1000000)⟩, ⟨346, true, (7573/20000)⟩, ⟨246, true, (94393/250000)⟩, ⟨79, true, (75937/200000)⟩, ⟨57, true, (190027/500000)⟩, ⟨124, true, (731607/1000000)⟩, ⟨58, true, (366067/500000)⟩, ⟨167, true, (131757/1000000)⟩, ⟨267, true, (47893/250000)⟩, ⟨127, true, (428521/1000000)⟩, ⟨179, true, (153623/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 47, 53, 54, 56, 57, 59, 62, 63, 64, 66, 67, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [74, 87, 91, 39, 45, 9, 6], ⟨568, true, (27079/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 84, 95, 34, 31, 53, 23], ⟨678, true, (66169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 85, 96, 35, 44, 22, 51], ⟨679, true, (96977/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [74, 40, 98, 100, 22, 21], ⟨26, true, (97737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [75, 41, 99, 101, 19, 49], ⟨68, true, (147497/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [62, 5, 97, 100, 36, 55, 57], ⟨368, true, (76477/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [76, 5, 1, 101, 22, 88], ⟨456, true, (100309/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [77, 84, 37, 50, 21, 67], ⟨178, false, (169629/500000)⟩⟩]
def state91 : List Endpoint := [⟨178, false, (169629/500000)⟩, ⟨456, true, (100309/500000)⟩, ⟨368, true, (76477/500000)⟩, ⟨68, true, (147497/1000000)⟩, ⟨26, true, (97737/1000000)⟩, ⟨679, true, (96977/500000)⟩, ⟨678, true, (66169/500000)⟩, ⟨568, true, (27079/62500)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 91, 96, 40, 19, 16, 43], ⟨469, true, (224547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [76, 43, 97, 50, 72, 16], ⟨168, false, (341459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [77, 13, 58, 99, 29, 108], ⟨27, true, (198573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [66, 91, 58, 100, 62, 46, 64], ⟨179, true, (153709/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [68, 58, 59, 100, 56, 15], ⟨146, true, (176301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [75, 17, 97, 99, 26, 57, 23], ⟨127, true, (214941/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [76, 18, 98, 100, 46, 55, 43], ⟨267, true, (192751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [77, 19, 99, 101, 38, 26, 36], ⟨279, true, (284699/1000000)⟩⟩]
def state92 : List Endpoint := [⟨279, true, (284699/1000000)⟩, ⟨267, true, (192751/1000000)⟩, ⟨127, true, (214941/500000)⟩, ⟨146, true, (176301/1000000)⟩, ⟨179, true, (153709/1000000)⟩, ⟨27, true, (198573/1000000)⟩, ⟨168, false, (341459/1000000)⟩, ⟨469, true, (224547/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [77, 92, 18, 95, 56, 10, 44], ⟨367, true, (48221/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [78, 93, 19, 96, 4, 42, 70], ⟨167, true, (65901/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [72, 16, 95, 18, 63, 13], ⟨78, true, (88131/500000)⟩⟩, ⟨.polynomial 0, [111, 17], ⟨58, true, (183047/250000)⟩⟩, ⟨.polynomial 1, [100, 2], ⟨124, true, (182913/250000)⟩⟩, ⟨.polynomial 2, [10, 117, 110], ⟨24, true, (384573/1000000)⟩⟩, ⟨.polynomial 105, [18, 117, 51], ⟨25, true, (341469/1000000)⟩⟩, ⟨.polynomial 114, [56, 118, 24], ⟨35, true, (250341/500000)⟩⟩]
def state93 : List Endpoint := [⟨35, true, (250341/500000)⟩, ⟨25, true, (341469/1000000)⟩, ⟨24, true, (384573/1000000)⟩, ⟨124, true, (182913/250000)⟩, ⟨58, true, (183047/250000)⟩, ⟨78, true, (88131/500000)⟩, ⟨167, true, (65901/500000)⟩, ⟨367, true, (48221/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 3, [121, 119, 17], ⟨45, true, (193309/500000)⟩⟩, ⟨.polynomial 100, [122, 119, 12], ⟨14, true, (362301/1000000)⟩⟩, ⟨.polynomial 88, [122, 7, 105], ⟨48, true, (181131/500000)⟩⟩, ⟨.polynomial 67, [124, 118, 18], ⟨49, true, (410547/1000000)⟩⟩, ⟨.polynomial 68, [123, 120, 28], ⟨57, true, (381473/1000000)⟩⟩, ⟨.polynomial 69, [99, 0, 106], ⟨78, false, (401777/1000000)⟩⟩, ⟨.polynomial 71, [124, 25, 55], ⟨18, true, (74921/200000)⟩⟩, ⟨.polynomial 72, [123, 122, 28], ⟨79, true, (189977/500000)⟩⟩]
def state94 : List Endpoint := [⟨79, true, (189977/500000)⟩, ⟨18, true, (74921/200000)⟩, ⟨78, false, (401777/1000000)⟩, ⟨57, true, (381473/1000000)⟩, ⟨49, true, (410547/1000000)⟩, ⟨48, true, (181131/500000)⟩, ⟨14, true, (362301/1000000)⟩, ⟨45, true, (193309/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨79, true, (189977/500000)⟩, ⟨18, true, (74921/200000)⟩, ⟨78, false, (401777/1000000)⟩, ⟨57, true, (381473/1000000)⟩, ⟨49, true, (410547/1000000)⟩, ⟨48, true, (181131/500000)⟩, ⟨14, true, (362301/1000000)⟩, ⟨45, true, (193309/500000)⟩, ⟨35, true, (250341/500000)⟩, ⟨25, true, (341469/1000000)⟩, ⟨24, true, (384573/1000000)⟩, ⟨124, true, (182913/250000)⟩, ⟨58, true, (183047/250000)⟩, ⟨167, true, (65901/500000)⟩, ⟨367, true, (48221/250000)⟩, ⟨279, true, (284699/1000000)⟩, ⟨267, true, (192751/1000000)⟩, ⟨127, true, (214941/500000)⟩, ⟨179, true, (153709/1000000)⟩, ⟨168, false, (341459/1000000)⟩, ⟨178, false, (169629/500000)⟩, ⟨678, true, (66169/500000)⟩, ⟨568, true, (27079/62500)⟩, ⟨356, true, (57137/200000)⟩, ⟨479, true, (61059/500000)⟩, ⟨147, true, (147439/1000000)⟩, ⟨457, true, (98207/1000000)⟩, ⟨134, false, (217487/250000)⟩, ⟨589, true, (361239/1000000)⟩, ⟨258, true, (408029/1000000)⟩, ⟨125, true, (202879/500000)⟩, ⟨146, false, (401603/1000000)⟩, ⟨123, true, (360339/1000000)⟩, ⟨39, true, (427697/1000000)⟩, ⟨379, true, (52951/250000)⟩, ⟨178, true, (136319/1000000)⟩, ⟨156, true, (81013/500000)⟩, ⟨157, true, (205907/1000000)⟩, ⟨257, true, (151921/1000000)⟩, ⟨256, true, (37683/250000)⟩, ⟨38, true, (1281/10000)⟩, ⟨149, true, (130577/1000000)⟩, ⟨59, true, (35813/250000)⟩, ⟨248, true, (139759/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 49, 52, 54, 56, 58, 59, 61, 63, 67, 68, 70, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 101, [82, 38, 26], ⟨245, true, (42891/125000)⟩⟩, ⟨.polynomial 75, [83, 17, 74], ⟨246, true, (378751/1000000)⟩⟩, ⟨.polynomial 90, [84, 17, 26], ⟨249, true, (499817/1000000)⟩⟩, ⟨.polynomial 77, [82, 17, 76], ⟨346, true, (94721/250000)⟩⟩, ⟨.polynomial 120, [83, 38, 28], ⟨349, true, (213461/500000)⟩⟩, ⟨.polynomial 79, [30, 77, 40], ⟨148, true, (188379/500000)⟩⟩, ⟨.polynomial 4, [98, 18, 15, 46, 72], ⟨28, true, (127703/1000000)⟩⟩, ⟨.polynomial 102, [17, 95, 16, 97, 71], ⟨26, true, (97857/1000000)⟩⟩]
def state95 : List Endpoint := [⟨26, true, (97857/1000000)⟩, ⟨28, true, (127703/1000000)⟩, ⟨148, true, (188379/500000)⟩, ⟨349, true, (213461/500000)⟩, ⟨346, true, (94721/250000)⟩, ⟨249, true, (499817/1000000)⟩, ⟨246, true, (378751/1000000)⟩, ⟨245, true, (42891/125000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 7, [98, 20, 13, 96, 72], ⟨68, true, (18439/125000)⟩⟩, ⟨.polynomial 8, [21, 95, 51, 10, 71], ⟨15, true, (138951/1000000)⟩⟩, ⟨.polynomial 116, [20, 27, 101, 92, 70], ⟨27, true, (99733/500000)⟩⟩, ⟨.polynomial 9, [43, 54, 94, 22, 67], ⟨234, true, (71431/500000)⟩⟩, ⟨.polynomial 11, [18, 94, 101, 23, 80], ⟨147, true, (29489/200000)⟩⟩, ⟨.polynomial 117, [102, 10, 17, 95, 81], ⟨479, true, (122701/1000000)⟩⟩, ⟨.polynomial 12, [2, 8, 25, 92, 41], ⟨248, true, (70043/500000)⟩⟩, ⟨.polynomial 107, [14, 56, 26, 89, 74], ⟨145, true, (13039/100000)⟩⟩]
def state96 : List Endpoint := [⟨145, true, (13039/100000)⟩, ⟨248, true, (70043/500000)⟩, ⟨479, true, (122701/1000000)⟩, ⟨147, true, (29489/200000)⟩, ⟨234, true, (71431/500000)⟩, ⟨27, true, (99733/500000)⟩, ⟨15, true, (138951/1000000)⟩, ⟨68, true, (18439/125000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 104, [23, 38, 104, 91, 79], ⟨456, true, (100517/500000)⟩⟩, ⟨.polynomial 13, [7, 45, 29, 88, 70], ⟨59, true, (28721/200000)⟩⟩, ⟨.polynomial 17, [29, 89, 63, 2, 76], ⟨149, true, (32677/250000)⟩⟩, ⟨.polynomial 91, [30, 32, 100, 6, 68], ⟨146, true, (44091/250000)⟩⟩, ⟨.polynomial 118, [110, 43, 108, 16, 71], ⟨36, true, (30657/250000)⟩⟩, ⟨.polynomial 92, [19, 97, 102, 17, 52], ⟨236, true, (175447/1000000)⟩⟩, ⟨.polynomial 119, [111, 60, 25, 104, 74], ⟨457, true, (98423/1000000)⟩⟩, ⟨.polynomial 83, [26, 92, 23, 93, 25], ⟨579, true, (22031/125000)⟩⟩]
def state97 : List Endpoint := [⟨579, true, (22031/125000)⟩, ⟨457, true, (98423/1000000)⟩, ⟨236, true, (175447/1000000)⟩, ⟨36, true, (30657/250000)⟩, ⟨146, true, (44091/250000)⟩, ⟨149, true, (32677/250000)⟩, ⟨59, true, (28721/200000)⟩, ⟨456, true, (100517/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 18, [17, 68, 36, 107, 81], ⟨38, true, (32049/250000)⟩⟩, ⟨.polynomial 95, [37, 46, 16, 95, 73], ⟨78, true, (44069/250000)⟩⟩, ⟨.polynomial 29, [70, 18, 38, 4, 1, 65, 92], ⟨268, true, (40633/200000)⟩⟩, ⟨.polynomial 30, [39, 107, 55, 19, 9, 0, 89], ⟨256, true, (37837/250000)⟩⟩, ⟨.polynomial 35, [9, 6, 73, 24, 25, 104, 88], ⟨369, true, (3334/15625)⟩⟩, ⟨.polynomial 36, [17, 66, 40, 106, 61, 6, 56], ⟨257, true, (152797/1000000)⟩⟩, ⟨.polynomial 110, [41, 6, 11, 0, 75, 7, 89], ⟨157, true, (103549/500000)⟩⟩, ⟨.polynomial 37, [75, 118, 43, 107, 6, 67, 97], ⟨168, true, (67089/500000)⟩⟩]
def state98 : List Endpoint := [⟨168, true, (67089/500000)⟩, ⟨157, true, (103549/500000)⟩, ⟨257, true, (152797/1000000)⟩, ⟨369, true, (3334/15625)⟩, ⟨256, true, (37837/250000)⟩, ⟨268, true, (40633/200000)⟩, ⟨78, true, (44069/250000)⟩, ⟨38, true, (32049/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 38, [44, 79, 60, 119, 14, 0, 94], ⟨156, true, (649/4000)⟩⟩, ⟨.polynomial 96, [21, 80, 28, 114, 30, 109, 64], ⟨239, true, (64499/250000)⟩⟩, ⟨.polynomial 111, [78, 115, 63, 110, 117, 1, 53], ⟨235, true, (239201/1000000)⟩⟩, ⟨.polynomial 112, [43, 104, 17, 81, 68, 105, 37], ⟨359, true, (258489/1000000)⟩⟩, ⟨.polynomial 41, [24, 71, 47, 82, 68, 108, 63], ⟨278, true, (163491/1000000)⟩⟩, ⟨.polynomial 42, [48, 106, 18, 0, 82, 109, 96], ⟨178, true, (68203/500000)⟩⟩, ⟨.polynomial 85, [68, 107, 109, 1, 83, 108, 58], ⟨259, true, (240471/1000000)⟩⟩, ⟨.polynomial 43, [47, 108, 83, 39, 14, 15, 102], ⟨379, true, (106233/500000)⟩⟩]
def state99 : List Endpoint := [⟨379, true, (106233/500000)⟩, ⟨259, true, (240471/1000000)⟩, ⟨178, true, (68203/500000)⟩, ⟨278, true, (163491/1000000)⟩, ⟨359, true, (258489/1000000)⟩, ⟨235, true, (239201/1000000)⟩, ⟨239, true, (64499/250000)⟩, ⟨156, true, (649/4000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨379, true, (106233/500000)⟩, ⟨259, true, (240471/1000000)⟩, ⟨178, true, (68203/500000)⟩, ⟨278, true, (163491/1000000)⟩, ⟨359, true, (258489/1000000)⟩, ⟨235, true, (239201/1000000)⟩, ⟨239, true, (64499/250000)⟩, ⟨156, true, (649/4000)⟩, ⟨168, true, (67089/500000)⟩, ⟨157, true, (103549/500000)⟩, ⟨257, true, (152797/1000000)⟩, ⟨369, true, (3334/15625)⟩, ⟨256, true, (37837/250000)⟩, ⟨78, true, (44069/250000)⟩, ⟨38, true, (32049/250000)⟩, ⟨579, true, (22031/125000)⟩, ⟨457, true, (98423/1000000)⟩, ⟨236, true, (175447/1000000)⟩, ⟨36, true, (30657/250000)⟩, ⟨146, true, (44091/250000)⟩, ⟨149, true, (32677/250000)⟩, ⟨456, true, (100517/500000)⟩, ⟨145, true, (13039/100000)⟩, ⟨248, true, (70043/500000)⟩, ⟨479, true, (122701/1000000)⟩, ⟨27, true, (99733/500000)⟩, ⟨26, true, (97857/1000000)⟩, ⟨346, true, (94721/250000)⟩, ⟨246, true, (378751/1000000)⟩, ⟨79, true, (189977/500000)⟩, ⟨57, true, (381473/1000000)⟩, ⟨49, true, (410547/1000000)⟩, ⟨124, true, (182913/250000)⟩, ⟨58, true, (183047/250000)⟩, ⟨167, true, (65901/500000)⟩, ⟨279, true, (284699/1000000)⟩, ⟨267, true, (192751/1000000)⟩, ⟨127, true, (214941/500000)⟩, ⟨179, true, (153709/1000000)⟩, ⟨356, true, (57137/200000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 32, 36, 38, 40, 43, 44, 51, 52, 53, 55, 56, 57, 58, 63, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 45, [25, 82, 76], ⟨24, true, (192733/500000)⟩⟩, ⟨.polynomial 46, [27, 82, 13], ⟨25, true, (68441/200000)⟩⟩, ⟨.polynomial 115, [20, 83, 41], ⟨35, true, (501313/1000000)⟩⟩, ⟨.polynomial 48, [86, 84, 24], ⟨45, true, (193517/500000)⟩⟩, ⟨.polynomial 49, [87, 84, 23], ⟨14, true, (90591/250000)⟩⟩, ⟨.polynomial 50, [87, 18, 71], ⟨48, true, (90569/250000)⟩⟩, ⟨.polynomial 53, [23, 81, 76], ⟨123, true, (361447/1000000)⟩⟩, ⟨.polynomial 98, [83, 17, 23], ⟨245, true, (17211/50000)⟩⟩]
def state100 : List Endpoint := [⟨245, true, (17211/50000)⟩, ⟨123, true, (361447/1000000)⟩, ⟨48, true, (90569/250000)⟩, ⟨14, true, (90591/250000)⟩, ⟨45, true, (193517/500000)⟩, ⟨35, true, (501313/1000000)⟩, ⟨25, true, (68441/200000)⟩, ⟨24, true, (192733/500000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 86, [63, 36, 83], ⟨146, false, (50053/125000)⟩⟩, ⟨.polynomial 56, [85, 44, 33], ⟨249, true, (1251/2500)⟩⟩, ⟨.polynomial 57, [22, 85, 17], ⟨125, true, (203299/500000)⟩⟩, ⟨.polynomial 99, [21, 14, 75], ⟨258, true, (51161/125000)⟩⟩, ⟨.polynomial 59, [85, 12, 36], ⟨349, true, (428167/1000000)⟩⟩, ⟨.polynomial 61, [77, 28, 76], ⟨589, true, (45281/125000)⟩⟩, ⟨.polynomial 113, [36], ⟨134, false, (86961/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [77, 91, 97, 40, 11, 7], ⟨457, true, (308/3125)⟩⟩]
def state101 : List Endpoint := [⟨457, true, (308/3125)⟩, ⟨134, false, (86961/100000)⟩, ⟨589, true, (45281/125000)⟩, ⟨349, true, (428167/1000000)⟩, ⟨258, true, (51161/125000)⟩, ⟨125, true, (203299/500000)⟩, ⟨249, true, (1251/2500)⟩, ⟨146, false, (50053/125000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [78, 92, 98, 41, 11, 48], ⟨147, true, (73727/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [79, 93, 99, 42, 48, 7], ⟨479, true, (122779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 92, 96, 44, 15, 23, 22], ⟨356, true, (287899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 93, 97, 45, 49, 29, 34], ⟨567, true, (39297/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [81, 94, 98, 46, 53, 8, 6], ⟨568, true, (54269/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 91, 101, 39, 34, 63, 23], ⟨678, true, (132379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 92, 102, 40, 51, 22, 60], ⟨679, true, (48537/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [81, 44, 104, 106, 22, 21], ⟨26, true, (98077/1000000)⟩⟩]
def state102 : List Endpoint := [⟨26, true, (98077/1000000)⟩, ⟨679, true, (48537/250000)⟩, ⟨678, true, (132379/1000000)⟩, ⟨568, true, (54269/125000)⟩, ⟨567, true, (39297/200000)⟩, ⟨356, true, (287899/1000000)⟩, ⟨479, true, (122779/1000000)⟩, ⟨147, true, (73727/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [82, 45, 105, 107, 18, 57], ⟨68, true, (73757/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [71, 5, 104, 106, 39, 65, 67], ⟨368, true, (38249/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [83, 5, 1, 107, 22, 95], ⟨456, true, (6301/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 97, 102, 44, 17, 14, 47], ⟨469, true, (225371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [83, 11, 65, 104, 27, 112], ⟨27, true, (199907/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [74, 63, 65, 104, 61, 12], ⟨146, true, (88183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [80, 14, 101, 103, 23, 62, 19], ⟨127, true, (26923/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [81, 15, 102, 104, 48, 59, 43], ⟨267, true, (193563/1000000)⟩⟩]
def state103 : List Endpoint := [⟨267, true, (193563/1000000)⟩, ⟨127, true, (26923/62500)⟩, ⟨146, true, (88183/500000)⟩, ⟨27, true, (199907/1000000)⟩, ⟨469, true, (225371/1000000)⟩, ⟨456, true, (6301/31250)⟩, ⟨368, true, (38249/250000)⟩, ⟨68, true, (73757/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨267, true, (193563/1000000)⟩, ⟨127, true, (26923/62500)⟩, ⟨146, true, (88183/500000)⟩, ⟨27, true, (199907/1000000)⟩, ⟨469, true, (225371/1000000)⟩, ⟨456, true, (6301/31250)⟩, ⟨368, true, (38249/250000)⟩, ⟨68, true, (73757/500000)⟩, ⟨26, true, (98077/1000000)⟩, ⟨679, true, (48537/250000)⟩, ⟨678, true, (132379/1000000)⟩, ⟨568, true, (54269/125000)⟩, ⟨567, true, (39297/200000)⟩, ⟨356, true, (287899/1000000)⟩, ⟨479, true, (122779/1000000)⟩, ⟨457, true, (308/3125)⟩, ⟨134, false, (86961/100000)⟩, ⟨249, true, (1251/2500)⟩, ⟨146, false, (50053/125000)⟩, ⟨123, true, (361447/1000000)⟩, ⟨259, true, (240471/1000000)⟩, ⟨178, true, (68203/500000)⟩, ⟨239, true, (64499/250000)⟩, ⟨156, true, (649/4000)⟩, ⟨168, true, (67089/500000)⟩, ⟨157, true, (103549/500000)⟩, ⟨257, true, (152797/1000000)⟩, ⟨369, true, (3334/15625)⟩, ⟨256, true, (37837/250000)⟩, ⟨38, true, (32049/250000)⟩, ⟨149, true, (32677/250000)⟩, ⟨248, true, (70043/500000)⟩, ⟨346, true, (94721/250000)⟩, ⟨58, true, (183047/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨489, false, (26591988999/40000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 22, 23, 25, 33, 34, 38, 39, 40, 41, 42, 43, 44, 46, 52, 55, 59, 65, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [43, 15, 63, 65, 22, 17, 20], ⟨279, true, (35869/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 56, 15, 59, 33, 7, 28], ⟨367, true, (96521/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [44, 57, 16, 60, 4, 26, 39], ⟨167, true, (32959/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [41, 13, 59, 15, 36, 10], ⟨78, true, (44081/250000)⟩⟩, ⟨.polynomial 0, [75, 14], ⟨58, true, (732229/1000000)⟩⟩, ⟨.polynomial 1, [64, 2], ⟨124, true, (365843/500000)⟩⟩, ⟨.polynomial 2, [9, 80, 74], ⟨24, true, (385907/1000000)⟩⟩, ⟨.polynomial 105, [15, 80, 35], ⟨25, true, (13697/40000)⟩⟩]
def state104 : List Endpoint := [⟨25, true, (13697/40000)⟩, ⟨24, true, (385907/1000000)⟩, ⟨124, true, (365843/500000)⟩, ⟨58, true, (732229/1000000)⟩, ⟨78, true, (44081/250000)⟩, ⟨167, true, (32959/250000)⟩, ⟨367, true, (96521/500000)⟩, ⟨279, true, (35869/125000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 3, [83, 81, 13], ⟨45, true, (24227/62500)⟩⟩, ⟨.polynomial 100, [84, 81, 11], ⟨14, true, (181183/500000)⟩⟩, ⟨.polynomial 88, [84, 6, 68], ⟨48, true, (90581/250000)⟩⟩, ⟨.polynomial 67, [86, 81, 15], ⟨49, true, (411371/1000000)⟩⟩, ⟨.polynomial 68, [85, 83, 24], ⟨57, true, (76497/200000)⟩⟩, ⟨.polynomial 69, [62, 0, 69], ⟨78, false, (80153/200000)⟩⟩, ⟨.polynomial 70, [86, 85, 11], ⟨17, true, (79459/250000)⟩⟩, ⟨.polynomial 72, [86, 85, 24], ⟨79, true, (95037/250000)⟩⟩]
def state105 : List Endpoint := [⟨79, true, (95037/250000)⟩, ⟨17, true, (79459/250000)⟩, ⟨78, false, (80153/200000)⟩, ⟨57, true, (76497/200000)⟩, ⟨49, true, (411371/1000000)⟩, ⟨48, true, (90581/250000)⟩, ⟨14, true, (181183/500000)⟩, ⟨45, true, (24227/62500)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 101, [84, 42, 31], ⟨245, true, (344357/1000000)⟩⟩, ⟨.polynomial 75, [85, 17, 76], ⟨246, true, (379563/1000000)⟩⟩, ⟨.polynomial 90, [86, 17, 32], ⟨249, true, (502731/1000000)⟩⟩, ⟨.polynomial 77, [84, 17, 78], ⟨346, true, (189521/500000)⟩⟩, ⟨.polynomial 4, [97, 15, 12, 49, 72], ⟨28, true, (25577/200000)⟩⟩, ⟨.polynomial 102, [14, 94, 13, 96, 71], ⟨26, true, (49083/500000)⟩⟩, ⟨.polynomial 7, [97, 17, 11, 95, 72], ⟨68, true, (73763/500000)⟩⟩, ⟨.polynomial 116, [16, 24, 99, 91, 71], ⟨27, true, (50129/250000)⟩⟩]
def state106 : List Endpoint := [⟨27, true, (50129/250000)⟩, ⟨68, true, (73763/500000)⟩, ⟨26, true, (49083/500000)⟩, ⟨28, true, (25577/200000)⟩, ⟨346, true, (189521/500000)⟩, ⟨249, true, (502731/1000000)⟩, ⟨246, true, (379563/1000000)⟩, ⟨245, true, (344357/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨27, true, (50129/250000)⟩, ⟨68, true, (73763/500000)⟩, ⟨26, true, (49083/500000)⟩, ⟨28, true, (25577/200000)⟩, ⟨346, true, (189521/500000)⟩, ⟨249, true, (502731/1000000)⟩, ⟨246, true, (379563/1000000)⟩, ⟨245, true, (344357/1000000)⟩, ⟨79, true, (95037/250000)⟩, ⟨17, true, (79459/250000)⟩, ⟨78, false, (80153/200000)⟩, ⟨57, true, (76497/200000)⟩, ⟨49, true, (411371/1000000)⟩, ⟨14, true, (181183/500000)⟩, ⟨45, true, (24227/62500)⟩, ⟨124, true, (365843/500000)⟩, ⟨58, true, (732229/1000000)⟩, ⟨167, true, (32959/250000)⟩, ⟨678, true, (132379/1000000)⟩, ⟨568, true, (54269/125000)⟩, ⟨356, true, (287899/1000000)⟩, ⟨134, false, (86961/100000)⟩, ⟨146, false, (50053/125000)⟩, ⟨123, true, (361447/1000000)⟩, ⟨178, true, (68203/500000)⟩, ⟨156, true, (649/4000)⟩, ⟨157, true, (103549/500000)⟩, ⟨257, true, (152797/1000000)⟩, ⟨149, true, (32677/250000)⟩, ⟨248, true, (70043/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨127, false, (624533/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨35, false, (875743/1000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 21, 34, 35, 37, 40, 42, 43, 45, 47, 49, 50, 54, 55, 58, 59, 60, 62, 63, 64, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 9, [23, 29, 61, 15, 37], ⟨234, true, (28639/200000)⟩⟩, ⟨.polynomial 11, [14, 61, 66, 16, 47], ⟨147, true, (147459/1000000)⟩⟩, ⟨.polynomial 117, [67, 7, 14, 62, 48], ⟨479, true, (24641/200000)⟩⟩, ⟨.polynomial 107, [10, 31, 18, 55, 43], ⟨145, true, (16329/125000)⟩⟩, ⟨.polynomial 104, [18, 23, 68, 57, 45], ⟨456, true, (25241/125000)⟩⟩, ⟨.polynomial 17, [20, 54, 36, 1, 44], ⟨149, true, (65401/500000)⟩⟩, ⟨.polynomial 91, [21, 23, 65, 4, 40], ⟨146, true, (176413/1000000)⟩⟩, ⟨.polynomial 118, [73, 27, 71, 11, 42], ⟨36, true, (61533/500000)⟩⟩]
def state107 : List Endpoint := [⟨36, true, (61533/500000)⟩, ⟨146, true, (176413/1000000)⟩, ⟨149, true, (65401/500000)⟩, ⟨456, true, (25241/125000)⟩, ⟨145, true, (16329/125000)⟩, ⟨479, true, (24641/200000)⟩, ⟨147, true, (147459/1000000)⟩, ⟨234, true, (28639/200000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 92, [14, 62, 67, 12, 30], ⟨236, true, (44047/250000)⟩⟩, ⟨.polynomial 119, [74, 36, 20, 69, 45], ⟨457, true, (24693/250000)⟩⟩, ⟨.polynomial 83, [21, 57, 18, 58, 20], ⟨579, true, (176973/1000000)⟩⟩, ⟨.polynomial 18, [14, 41, 27, 72, 49], ⟨38, true, (128267/1000000)⟩⟩, ⟨.polynomial 95, [28, 30, 13, 60, 45], ⟨78, true, (88167/500000)⟩⟩, ⟨.polynomial 36, [12, 39, 28, 68, 36, 3, 34], ⟨257, true, (30681/200000)⟩⟩, ⟨.polynomial 37, [44, 77, 30, 68, 2, 39, 58], ⟨168, true, (134229/1000000)⟩⟩, ⟨.polynomial 41, [14, 39, 30, 47, 38, 65, 36], ⟨278, true, (5117/31250)⟩⟩]
def state108 : List Endpoint := [⟨278, true, (5117/31250)⟩, ⟨168, true, (134229/1000000)⟩, ⟨257, true, (30681/200000)⟩, ⟨78, true, (88167/500000)⟩, ⟨38, true, (128267/1000000)⟩, ⟨579, true, (176973/1000000)⟩, ⟨457, true, (24693/250000)⟩, ⟨236, true, (44047/250000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨278, true, (5117/31250)⟩, ⟨168, true, (134229/1000000)⟩, ⟨257, true, (30681/200000)⟩, ⟨78, true, (88167/500000)⟩, ⟨579, true, (176973/1000000)⟩, ⟨457, true, (24693/250000)⟩, ⟨236, true, (44047/250000)⟩, ⟨36, true, (61533/500000)⟩, ⟨146, true, (176413/1000000)⟩, ⟨149, true, (65401/500000)⟩, ⟨456, true, (25241/125000)⟩, ⟨479, true, (24641/200000)⟩, ⟨27, true, (50129/250000)⟩, ⟨68, true, (73763/500000)⟩, ⟨26, true, (49083/500000)⟩, ⟨246, true, (379563/1000000)⟩, ⟨17, true, (79459/250000)⟩, ⟨57, true, (76497/200000)⟩, ⟨124, true, (365843/500000)⟩, ⟨58, true, (732229/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, false, (627509/1000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 22, 25, 27, 31, 32, 46, 47, 48, 49, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 42, [18, 29, 9, 0, 21, 32, 24], ⟨178, true, (68233/500000)⟩⟩, ⟨.polynomial 121, [15, 43, 39], ⟨29, true, (142083/500000)⟩⟩, ⟨.polynomial 49, [48, 45, 10], ⟨14, true, (362413/1000000)⟩⟩, ⟨.polynomial 50, [48, 6, 35], ⟨48, true, (181167/500000)⟩⟩, ⟨.polynomial 97, [47, 17, 5], ⟨18, true, (74951/200000)⟩⟩, ⟨.polynomial 53, [11, 44, 39], ⟨123, true, (90547/250000)⟩⟩, ⟨.polynomial 122, [43, 41, 11], ⟨345, true, (71193/250000)⟩⟩, ⟨.polynomial 123, [39, 18, 36], ⟨489, true, (61841/200000)⟩⟩]
def state109 : List Endpoint := [⟨489, true, (61841/200000)⟩, ⟨345, true, (71193/250000)⟩, ⟨123, true, (90547/250000)⟩, ⟨18, true, (74951/200000)⟩, ⟨48, true, (181167/500000)⟩, ⟨14, true, (362413/1000000)⟩, ⟨29, true, (142083/500000)⟩, ⟨178, true, (68233/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 61, [38, 12, 37], ⟨589, true, (362973/1000000)⟩⟩, ⟨.polynomial 124, [2], ⟨135, false, (178807/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [38, 50, 55, 22, 7, 28], ⟨147, true, (29493/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [38, 49, 53, 25, 28, 13, 15], ⟨567, true, (197197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 46, 55, 19, 15, 34, 11], ⟨678, true, (16551/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [38, 23, 57, 59, 9, 32], ⟨68, true, (18441/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [37, 1, 44, 2, 33, 0], ⟨78, true, (11023/62500)⟩⟩]
def state110 : List Endpoint := [⟨78, true, (11023/62500)⟩, ⟨68, true, (18441/125000)⟩, ⟨678, true, (16551/125000)⟩, ⟨567, true, (197197/1000000)⟩, ⟨147, true, (29493/200000)⟩, ⟨135, false, (178807/250000)⟩, ⟨589, true, (362973/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-181167/500000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-732229/1000000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-74951/200000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-90547/250000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-365843/500000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((178807/250000),[])]
def factor7 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-362973/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-18441/125000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-176973/1000000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-79459/250000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-29493/200000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-11023/62500),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor30 : Polynomial := [((178807/250000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor31 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-16551/125000),[])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
def factor36 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-142083/500000),[])]
def factor37 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-61841/200000),[])]
def factor38 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-44047/250000),[])]
def factor39 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-60987/500000),[])]
def factor40 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor44 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-379563/1000000),[])]
namespace CoordinateRelation46
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (1,[(2,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation46
def factor46 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[1, 9]), (1,[1, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
namespace CoordinateRelation47
def rel : Relation := Relation.quad (0,2,4,6) [7] false
end CoordinateRelation47
def factor47 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[7]), (-1,[3, 6]), (1,[0, 6]), ((-449/1000),[])]
namespace CoordinateRelation48
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,3,4)]), (1,[(0,4,5)]), (1,[(3,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation48
def factor48 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), ((2303/5000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[2, 9]), (1,[2, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
namespace CoordinateRelation49
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation49
def factor49 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (181167/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((181167/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (732229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((732229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (74951/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((74951/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (90547/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((90547/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (365843/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((365843/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (178807/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((178807/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (362973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((362973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (18441/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((18441/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (176973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((176973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (79459/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((79459/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (29493/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((29493/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (11023/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((11023/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (71193/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((71193/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (16551/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((16551/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (142083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((142083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (61841/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((61841/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (44047/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((44047/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (60987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((60987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (379563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((379563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation46.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := le_abs_self (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation46.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation47.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation47.rel.index facts true).getD [] = (CoordinateRelation47.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation47.rel.terms) hs (by decide +kernel) hr
    unfold factor47
    norm_num [CoordinateRelation47.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation48.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 2) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 3)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 3) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 3) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (3,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (3,5,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 5) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [CoordinateRelation48.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation49.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation49.rel.index facts true).getD [] = (CoordinateRelation49.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation49.rel.terms) hs (by decide +kernel) hr
    unfold factor49
    norm_num [CoordinateRelation49.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((138811/500000),(413019/1000000)), ((234361/1000000),(408217/1000000)), ((84503/125000),(185633/250000)), ((519971/1000000),(81921/125000)), ((128797/200000),(182249/250000)), ((143041/200000),(100219/125000)), ((58247/250000),(74243/250000)), ((379303/1000000),(489079/1000000)), ((371689/500000),(403681/500000)), ((58597/125000),(604173/1000000)), ((232923/250000),1), ((40577/250000),(58013/200000)), ((268057/1000000),(5451/15625)), ((236231/250000),1)]

def box0 : Box := [((99/800),(24871/50000)), ((124257/1000000),(230237/500000)), ((269763/500000),(875743/1000000)), ((47797/100000),(34887/40000)), ((42963/100000),(875743/1000000)), ((611781/1000000),(34887/40000)), ((124257/1000000),(14243/31250)), ((16403/62500),(642229/1000000)), ((275179/500000),(220/251)), ((127387/500000),(91179/125000)), ((40157/50000),1), ((99/800),(114743/250000)), ((37047/250000),(31657/55000)), ((72957/100000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(47797/100000)⟩, ⟨0,11,false,(509841/1000000)⟩, ⟨1,10,true,(40157/50000)⟩, ⟨1,11,false,(114743/250000)⟩, ⟨2,0,false,(24871/50000)⟩, ⟨3,1,false,(230237/500000)⟩, ⟨3,2,true,(269763/500000)⟩, ⟨4,5,true,(611781/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((99/800),(24871/50000)), ((124257/1000000),(230237/500000)), ((269763/500000),(875743/1000000)), ((47797/100000),(34887/40000)), ((229117/500000),(206681/250000)), ((611781/1000000),(848909/1000000)), ((128247/1000000),(14243/31250)), ((16403/62500),(618397/1000000)), ((275179/500000),(220/251)), ((127387/500000),(91179/125000)), ((40157/50000),1), ((99/800),(114743/250000)), ((211201/1000000),(465967/1000000)), ((16469/20000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(211201/1000000)⟩, ⟨6,4,false,(206681/250000)⟩, ⟨7,4,true,(229117/500000)⟩, ⟨7,12,false,(465967/1000000)⟩, ⟨8,5,false,(848909/1000000)⟩, ⟨8,13,true,(16469/20000)⟩, ⟨9,6,true,(128247/1000000)⟩, ⟨10,7,false,(618397/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((99/800),(30393/62500)), ((124257/1000000),(230237/500000)), ((269763/500000),(875743/1000000)), ((47797/100000),(34887/40000)), ((229117/500000),(206681/250000)), ((611781/1000000),(848909/1000000)), ((143293/1000000),(370871/1000000)), ((135639/500000),(618397/1000000)), ((286923/500000),(220/251)), ((150059/500000),(721837/1000000)), ((40157/50000),1), ((99/800),(114743/250000)), ((211201/1000000),(465967/1000000)), ((16469/20000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(135639/500000)⟩, ⟨12,9,false,(18169/25000)⟩, ⟨13,0,false,(30393/62500)⟩, ⟨14,9,false,(721837/1000000)⟩, ⟨15,9,true,(150059/500000)⟩, ⟨16,6,true,(143293/1000000)⟩, ⟨17,6,false,(370871/1000000)⟩, ⟨18,8,true,(286923/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((99/800),(30393/62500)), ((128247/1000000),(230237/500000)), ((638471/1000000),(871753/1000000)), ((47797/100000),(206681/250000)), ((47797/100000),(206681/250000)), ((31087/50000),(848909/1000000)), ((143293/1000000),(370871/1000000)), ((135639/500000),(618397/1000000)), ((286923/500000),(220/251)), ((150059/500000),(721837/1000000)), ((40157/50000),1), ((99/800),(446389/1000000)), ((211201/1000000),(465967/1000000)), ((16469/20000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(848909/1000000)⟩, ⟨20,2,false,(871753/1000000)⟩, ⟨21,1,true,(128247/1000000)⟩, ⟨22,2,true,(638471/1000000)⟩, ⟨22,5,true,(31087/50000)⟩, ⟨23,3,false,(206681/250000)⟩, ⟨23,4,true,(47797/100000)⟩, ⟨24,11,false,(446389/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125083/1000000),(237077/500000)), ((128483/1000000),(222551/500000)), ((638471/1000000),(871753/1000000)), ((486033/1000000),(206681/250000)), ((47797/100000),(206681/250000)), ((31087/50000),(848909/1000000)), ((143293/1000000),(370871/1000000)), ((135639/500000),(618397/1000000)), ((286923/500000),(220/251)), ((150059/500000),(721837/1000000)), ((208913/250000),1), ((62561/500000),(423613/1000000)), ((211201/1000000),(465967/1000000)), ((16469/20000),1)]
def cutGroup4 : List Cut := [⟨25,0,true,(125083/1000000)⟩, ⟨26,1,true,(128483/1000000)⟩, ⟨0,3,true,(486033/1000000)⟩, ⟨1,10,true,(208913/250000)⟩, ⟨1,11,false,(423613/1000000)⟩, ⟨2,0,false,(237077/500000)⟩, ⟨27,11,true,(62561/500000)⟩, ⟨3,1,false,(222551/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125083/1000000),(237077/500000)), ((128483/1000000),(222551/500000)), ((638471/1000000),(424673/500000)), ((486033/1000000),(206681/250000)), ((562483/1000000),(755577/1000000)), ((163863/250000),(848909/1000000)), ((143293/1000000),(370871/1000000)), ((135639/500000),(618397/1000000)), ((286923/500000),(220/251)), ((150059/500000),(721837/1000000)), ((439227/500000),1), ((62561/500000),(423613/1000000)), ((23589/100000),(465967/1000000)), ((16469/20000),1)]
def cutGroup5 : List Cut := [⟨4,5,true,(163863/250000)⟩, ⟨5,12,true,(23589/100000)⟩, ⟨28,2,false,(867447/1000000)⟩, ⟨29,2,false,(424673/500000)⟩, ⟨29,10,true,(439227/500000)⟩, ⟨30,4,false,(796397/1000000)⟩, ⟨6,4,false,(755577/1000000)⟩, ⟨7,4,true,(562483/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125083/1000000),(237077/500000)), ((128483/1000000),(222551/500000)), ((638471/1000000),(424673/500000)), ((486033/1000000),(206681/250000)), ((562483/1000000),(755577/1000000)), ((163863/250000),(821047/1000000)), ((143293/1000000),(370871/1000000)), ((34077/125000),(573033/1000000)), ((286923/500000),(867447/1000000)), ((150059/500000),(683981/1000000)), ((439227/500000),1), ((62561/500000),(384591/1000000)), ((23589/100000),(195009/500000)), ((110763/125000),1)]
def cutGroup6 : List Cut := [⟨7,11,false,(384591/1000000)⟩, ⟨7,12,false,(195009/500000)⟩, ⟨8,5,false,(821047/1000000)⟩, ⟨8,13,true,(110763/125000)⟩, ⟨10,7,false,(573033/1000000)⟩, ⟨11,7,true,(34077/125000)⟩, ⟨31,8,false,(867447/1000000)⟩, ⟨12,9,false,(683981/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125083/1000000),(113661/250000)), ((128483/1000000),(222551/500000)), ((638471/1000000),(424673/500000)), ((486033/1000000),(821047/1000000)), ((562483/1000000),(755577/1000000)), ((163863/250000),(821047/1000000)), ((1901/12500),(168543/500000)), ((34077/125000),(573033/1000000)), ((84989/125000),(867447/1000000)), ((302497/1000000),(678507/1000000)), ((439227/500000),1), ((62561/500000),(384591/1000000)), ((23589/100000),(195009/500000)), ((110763/125000),1)]
def cutGroup7 : List Cut := [⟨13,0,false,(113661/250000)⟩, ⟨14,9,false,(678507/1000000)⟩, ⟨15,9,true,(301473/1000000)⟩, ⟨32,9,true,(302497/1000000)⟩, ⟨16,6,true,(1901/12500)⟩, ⟨17,6,false,(168543/500000)⟩, ⟨18,8,true,(84989/125000)⟩, ⟨19,3,false,(821047/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66287/500000),(113661/250000)), ((2449/12500),(222551/500000)), ((660137/1000000),(424673/500000)), ((486033/1000000),(755577/1000000)), ((562483/1000000),(755577/1000000)), ((163863/250000),(821047/1000000)), ((1901/12500),(168543/500000)), ((34077/125000),(573033/1000000)), ((84989/125000),(867447/1000000)), ((302497/1000000),(678507/1000000)), ((439227/500000),1), ((32253/250000),(384591/1000000)), ((23589/100000),(195009/500000)), ((110763/125000),1)]
def cutGroup8 : List Cut := [⟨33,0,true,(32253/250000)⟩, ⟨34,11,true,(32253/250000)⟩, ⟨21,1,true,(67193/500000)⟩, ⟨22,2,true,(660137/1000000)⟩, ⟨23,3,false,(755577/1000000)⟩, ⟨35,1,true,(147851/1000000)⟩, ⟨25,0,true,(66287/500000)⟩, ⟨36,1,true,(2449/12500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66287/500000),(111573/250000)), ((2449/12500),(408217/1000000)), ((660137/1000000),(16967/20000)), ((245673/500000),(755577/1000000)), ((562483/1000000),(755577/1000000)), ((143041/200000),(821047/1000000)), ((1901/12500),(168543/500000)), ((34077/125000),(573033/1000000)), ((84989/125000),(867447/1000000)), ((302497/1000000),(678507/1000000)), ((439227/500000),1), ((71163/500000),(93233/250000)), ((268057/1000000),(195009/500000)), ((110763/125000),1)]
def cutGroup9 : List Cut := [⟨0,3,true,(245673/500000)⟩, ⟨1,11,false,(93233/250000)⟩, ⟨2,0,false,(111573/250000)⟩, ⟨27,11,true,(71163/500000)⟩, ⟨3,1,false,(408217/1000000)⟩, ⟨4,5,true,(143041/200000)⟩, ⟨5,12,true,(268057/1000000)⟩, ⟨28,2,false,(16967/20000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((66287/500000),(111573/250000)), ((2449/12500),(408217/1000000)), ((660137/1000000),(769069/1000000)), ((519971/1000000),(755577/1000000)), ((128797/200000),(368583/500000)), ((143041/200000),(821047/1000000)), ((1901/12500),(168543/500000)), ((34077/125000),(573033/1000000)), ((84989/125000),(867447/1000000)), ((302497/1000000),(678507/1000000)), ((232923/250000),1), ((71163/500000),(58013/200000)), ((268057/1000000),(5451/15625)), ((110763/125000),1)]
def cutGroup10 : List Cut := [⟨29,2,false,(769069/1000000)⟩, ⟨29,10,true,(232923/250000)⟩, ⟨6,4,false,(368583/500000)⟩, ⟨37,3,true,(519971/1000000)⟩, ⟨37,11,false,(44493/125000)⟩, ⟨7,4,true,(128797/200000)⟩, ⟨7,11,false,(58013/200000)⟩, ⟨7,12,false,(5451/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((66287/500000),(427101/1000000)), ((2449/12500),(408217/1000000)), ((660137/1000000),(769069/1000000)), ((519971/1000000),(755577/1000000)), ((128797/200000),(368583/500000)), ((143041/200000),(100219/125000)), ((1901/12500),(168543/500000)), ((307403/1000000),(130571/250000)), ((84989/125000),(16967/20000)), ((91793/250000),(635801/1000000)), ((232923/250000),1), ((71163/500000),(58013/200000)), ((268057/1000000),(5451/15625)), ((236231/250000),1)]
def cutGroup11 : List Cut := [⟨8,5,false,(100219/125000)⟩, ⟨8,13,true,(236231/250000)⟩, ⟨38,7,true,(307403/1000000)⟩, ⟨10,7,false,(130571/250000)⟩, ⟨39,9,true,(91793/250000)⟩, ⟨31,8,false,(16967/20000)⟩, ⟨12,9,false,(635801/1000000)⟩, ⟨13,0,false,(427101/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((66287/500000),(413019/1000000)), ((196087/1000000),(408217/1000000)), ((660137/1000000),(769069/1000000)), ((519971/1000000),(755577/1000000)), ((128797/200000),(368583/500000)), ((143041/200000),(100219/125000)), ((1143/6250),(74243/250000)), ((307403/1000000),(130571/250000)), ((371689/500000),(16967/20000)), ((395877/1000000),(604173/1000000)), ((232923/250000),1), ((71163/500000),(58013/200000)), ((268057/1000000),(5451/15625)), ((236231/250000),1)]
def cutGroup12 : List Cut := [⟨14,9,false,(622893/1000000)⟩, ⟨40,9,false,(604173/1000000)⟩, ⟨41,0,false,(413019/1000000)⟩, ⟨42,9,true,(395877/1000000)⟩, ⟨16,6,true,(1143/6250)⟩, ⟨17,1,true,(196087/1000000)⟩, ⟨17,6,false,(74243/250000)⟩, ⟨18,8,true,(371689/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((138811/500000),(413019/1000000)), ((196087/1000000),(408217/1000000)), ((84503/125000),(769069/1000000)), ((519971/1000000),(368583/500000)), ((128797/200000),(368583/500000)), ((143041/200000),(100219/125000)), ((1143/6250),(74243/250000)), ((176841/500000),(130571/250000)), ((371689/500000),(829829/1000000)), ((50707/125000),(604173/1000000)), ((232923/250000),1), ((40577/250000),(58013/200000)), ((268057/1000000),(5451/15625)), ((236231/250000),1)]
def cutGroup13 : List Cut := [⟨43,8,false,(829829/1000000)⟩, ⟨44,9,true,(50707/125000)⟩, ⟨45,7,true,(176841/500000)⟩, ⟨33,0,true,(40577/250000)⟩, ⟨34,11,true,(40577/250000)⟩, ⟨22,2,true,(84503/125000)⟩, ⟨23,3,false,(368583/500000)⟩, ⟨46,0,true,(138811/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((138811/500000),(413019/1000000)), ((234361/1000000),(408217/1000000)), ((84503/125000),(769069/1000000)), ((519971/1000000),(81921/125000)), ((128797/200000),(368583/500000)), ((143041/200000),(100219/125000)), ((58247/250000),(74243/250000)), ((379303/1000000),(489079/1000000)), ((371689/500000),(408319/500000)), ((58597/125000),(604173/1000000)), ((232923/250000),1), ((40577/250000),(58013/200000)), ((268057/1000000),(5451/15625)), ((236231/250000),1)]
def cutGroup14 : List Cut := [⟨46,3,false,(81921/125000)⟩, ⟨46,6,true,(6991/31250)⟩, ⟨46,7,false,(489079/1000000)⟩, ⟨46,8,false,(408319/500000)⟩, ⟨46,9,true,(58597/125000)⟩, ⟨47,7,true,(379303/1000000)⟩, ⟨35,1,true,(234361/1000000)⟩, ⟨48,6,true,(58247/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨48,8,false,(403681/500000)⟩, ⟨49,2,false,(185633/250000)⟩, ⟨49,4,false,(182249/250000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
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
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact coordinate_bounds p hbox hs hstate110


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-83900694703/250000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-148499130217/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10212952941/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-164359863017/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-249375923769/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-141354989233/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-431071155397/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-43322318277/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5184580887/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-86131233673/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-363382397919/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-31729447931/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-23167689509/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-19490170617/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2528878941/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-196676111151/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-11621214327/250000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-55977070987/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((113261775847/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨346, false, (114965256041/250000000000)⟩, ⟨123, false, (50928389449/125000000000)⟩, ⟨57, false, (230060119073/500000000000)⟩, ⟨13, false, (9729582429/25000000000)⟩, ⟨137, true, (174343122131/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (81292083459/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨236, true, (101579998521/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (83900694703/250000000000)⟩, ⟨35, true, (662791284259/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,6) true (114965256041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((114965256041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (50928389449/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((50928389449/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (230060119073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((230060119073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (9729582429/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((9729582429/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (3,1,7) false (174343122131/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-174343122131/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (81292083459/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-81292083459/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (101579998521/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-101579998521/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (83900694703/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-83900694703/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (662791284259/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-662791284259/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (1,[13, 236]), (-1,[36, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,7⟩
def clause : Clause := [[(-1,[34, 137]), (-1,[13, 347]), (1,[37, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 14, 7], ⟨34, true, (260801/500000)⟩⟩, ⟨.polynomial 1, [4, 13, 6], ⟨36, false, (12699/62500)⟩⟩, ⟨.polynomial 2, [12, 11, 7], ⟨123, true, (287579/1000000)⟩⟩, ⟨.polynomial 2, [4, 12, 8], ⟨236, false, (55357/250000)⟩⟩, ⟨.polynomial 3, [3, 17, 21, 19, 2], ⟨45, true, (16941/31250)⟩⟩, ⟨.polynomial 4, [22, 19, 21, 0, 7], ⟨34, true, (52937/100000)⟩⟩, ⟨.polynomial 5, [23, 17, 22, 19, 8], ⟨36, true, (50449/250000)⟩⟩, ⟨.polynomial 5, [5, 9, 23, 20, 18], ⟨35, false, (669657/1000000)⟩⟩]
def state0 : List Endpoint := [⟨35, false, (669657/1000000)⟩, ⟨36, true, (50449/250000)⟩, ⟨34, true, (52937/100000)⟩, ⟨45, true, (16941/31250)⟩, ⟨236, false, (55357/250000)⟩, ⟨123, true, (287579/1000000)⟩, ⟨36, false, (12699/62500)⟩, ⟨34, true, (260801/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 5, [6, 10, 25, 19, 21], ⟨37, false, (85617/250000)⟩⟩, ⟨.polynomial 6, [27, 14, 2, 6, 5], ⟨13, true, (150571/500000)⟩⟩, ⟨.polynomial 7, [4, 16, 0, 18, 2], ⟨134, true, (319781/500000)⟩⟩, ⟨.polynomial 8, [5, 16, 4, 0, 11], ⟨13, true, (387709/1000000)⟩⟩, ⟨.polynomial 8, [15, 12, 6, 17, 5], ⟨134, false, (642921/1000000)⟩⟩, ⟨.polynomial 9, [7, 17, 1, 20, 0], ⟨37, true, (68637/200000)⟩⟩]
def state1 : List Endpoint := [⟨37, true, (68637/200000)⟩, ⟨134, false, (642921/1000000)⟩, ⟨13, true, (387709/1000000)⟩, ⟨134, true, (319781/500000)⟩, ⟨13, true, (150571/500000)⟩, ⟨37, false, (85617/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  exact false_of_endpoints (index := areaIndex (0,3,7))
    (l := 0) (u := 5) (low := (68637/200000)) (high := (85617/250000))
    hstate1 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmmmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmpmm
