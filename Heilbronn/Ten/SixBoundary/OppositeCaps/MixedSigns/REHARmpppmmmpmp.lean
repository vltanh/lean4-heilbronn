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

/-! The scalar contradiction of the HA/RE route Rmpppmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmpmp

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (4,7,9) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨129, false, (49808378193/88000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨235, false, (375743/500000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨14, false, (29937/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨34, false, (827916023427/1000000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (49068916461/500000000000)⟩, ⟨145, true, (5113/40000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (36399178209/125000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨34, true, (1433056089/5000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (411849987551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((411849987551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (14319212669/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((14319212669/27500000000))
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
    cap_seed hs (4,5,1) true (277913853131/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((277913853131/500000000000))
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
    cap_seed hs (2,3,5) true (375743/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375743/500000))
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
    cap_seed hs (0,3,9) true (670878443/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((670878443/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (26217118191/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((26217118191/40000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (222086146869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-222086146869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (-1,[57, 234]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(-1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (1,[179, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (-1,[689, 357]), (1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (1,[157, 89]), (-1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(1,[58, 379]), (-1,[589, 37]), (-1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C96.terms (by
      have h := p.upper_area.1
      norm_num [C96.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    signed_clause hs C101.terms (by
      have h := p.upper_area.2
      norm_num [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 80, 45], ⟨45, true, (284137/1000000)⟩⟩, ⟨.polynomial 1, [93, 71, 89, 86, 24], ⟨28, true, (21581/200000)⟩⟩, ⟨.polynomial 2, [89, 82, 88, 85, 24], ⟨36, true, (103243/1000000)⟩⟩, ⟨.polynomial 3, [86, 81, 84, 83, 25], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [82, 77, 81, 78, 22], ⟨15, true, (25817/250000)⟩⟩, ⟨.polynomial 5, [74, 68, 73, 71, 15], ⟨234, true, (5459/50000)⟩⟩, ⟨.polynomial 6, [75, 57, 74, 59, 11], ⟨235, true, (173417/1000000)⟩⟩, ⟨.polynomial 6, [76, 58, 75, 60, 24], ⟨138, true, (158377/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (158377/1000000)⟩, ⟨235, true, (173417/1000000)⟩, ⟨234, true, (5459/50000)⟩, ⟨15, true, (25817/250000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (103243/1000000)⟩, ⟨28, true, (21581/200000)⟩, ⟨45, true, (284137/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [92, 72, 90, 74, 36], ⟨147, true, (131143/1000000)⟩⟩, ⟨.polynomial 8, [87, 51, 86, 52, 31], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [67, 47, 63, 52, 14], ⟨359, true, (24153/200000)⟩⟩, ⟨.polynomial 10, [64, 47, 63, 49, 17], ⟨157, true, (128753/1000000)⟩⟩, ⟨.polynomial 11, [78, 62, 72, 68, 28], ⟨146, true, (161497/1000000)⟩⟩, ⟨.polynomial 12, [74, 63, 73, 66, 29], ⟨156, true, (104143/1000000)⟩⟩, ⟨.polynomial 13, [12, 65, 92, 82, 25], ⟨38, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [89, 44, 85, 48, 15], ⟨78, true, (131143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (131143/1000000)⟩, ⟨38, true, (2259/20000)⟩, ⟨156, true, (104143/1000000)⟩, ⟨146, true, (161497/1000000)⟩, ⟨157, true, (128753/1000000)⟩, ⟨359, true, (24153/200000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨147, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [89, 6, 86, 53, 16], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 16, [79, 54, 76, 59, 19], ⟨259, true, (49831/500000)⟩⟩, ⟨.polynomial 17, [87, 101, 68, 109, 78, 105, 39], ⟨236, true, (13119/125000)⟩⟩, ⟨.polynomial 18, [71, 89, 54, 4, 8, 3, 39], ⟨379, true, (103719/1000000)⟩⟩, ⟨.polynomial 19, [106, 84, 72, 111, 99, 14, 35], ⟨37, true, (36591/250000)⟩⟩, ⟨.polynomial 20, [74, 86, 7, 15, 71, 88, 35], ⟨356, true, (23053/125000)⟩⟩, ⟨.polynomial 21, [75, 86, 10, 16, 74, 88, 37], ⟨137, true, (173589/1000000)⟩⟩, ⟨.polynomial 22, [8, 81, 70, 112, 93, 4, 46], ⟨268, true, (65161/500000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (65161/500000)⟩, ⟨137, true, (173589/1000000)⟩, ⟨356, true, (23053/125000)⟩, ⟨37, true, (36591/250000)⟩, ⟨379, true, (103719/1000000)⟩, ⟨236, true, (13119/125000)⟩, ⟨259, true, (49831/500000)⟩, ⟨59, true, (21567/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [102, 82, 14, 113, 7, 0, 42], ⟨256, true, (12619/125000)⟩⟩, ⟨.polynomial 24, [116, 77, 89, 111, 107, 18, 33], ⟨27, true, (31103/200000)⟩⟩, ⟨.polynomial 25, [91, 78, 67, 19, 90, 4, 34], ⟨267, true, (106287/1000000)⟩⟩, ⟨.polynomial 26, [60, 16, 56, 80, 59, 79, 33], ⟨179, true, (18787/125000)⟩⟩, ⟨.polynomial 27, [59, 17, 57, 6, 58, 80, 34], ⟨679, true, (10421/100000)⟩⟩, ⟨.polynomial 28, [28, 79, 109, 85, 112, 82, 53], ⟨456, true, (83083/500000)⟩⟩, ⟨.polynomial 29, [110, 7, 102, 83, 109, 80, 54], ⟨567, true, (31761/250000)⟩⟩, ⟨.polynomial 30, [63, 28, 101, 81, 104, 80, 50], ⟨369, true, (3407/25000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (3407/25000)⟩, ⟨567, true, (31761/250000)⟩, ⟨456, true, (83083/500000)⟩, ⟨679, true, (10421/100000)⟩, ⟨179, true, (18787/125000)⟩, ⟨267, true, (106287/1000000)⟩, ⟨27, true, (31103/200000)⟩, ⟨256, true, (12619/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [26, 20, 98, 84, 101, 76, 39], ⟨257, true, (29967/250000)⟩⟩, ⟨.polynomial 32, [18, 67, 80, 109, 103, 83, 56], ⟨168, true, (120431/1000000)⟩⟩, ⟨.polynomial 33, [120, 65, 85, 106, 19, 3, 54], ⟨367, true, (96867/1000000)⟩⟩, ⟨.polynomial 34, [30, 64, 110, 25, 114, 67, 53], ⟨157, true, (2087/15625)⟩⟩, ⟨.polynomial 35, [10, 118, 100], ⟨24, true, (68303/200000)⟩⟩, ⟨.polynomial 36, [126, 117, 12], ⟨25, true, (35869/125000)⟩⟩, ⟨.polynomial 37, [35, 114, 88], ⟨13, true, (289243/1000000)⟩⟩, ⟨.polynomial 38, [122, 119, 9], ⟨45, true, (176083/500000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (176083/500000)⟩, ⟨13, true, (289243/1000000)⟩, ⟨25, true, (35869/125000)⟩, ⟨24, true, (68303/200000)⟩, ⟨157, true, (2087/15625)⟩, ⟨367, true, (96867/1000000)⟩, ⟨168, true, (120431/1000000)⟩, ⟨257, true, (29967/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (176083/500000)⟩, ⟨13, true, (289243/1000000)⟩, ⟨25, true, (35869/125000)⟩, ⟨24, true, (68303/200000)⟩, ⟨157, true, (2087/15625)⟩, ⟨367, true, (96867/1000000)⟩, ⟨168, true, (120431/1000000)⟩, ⟨257, true, (29967/250000)⟩, ⟨369, true, (3407/25000)⟩, ⟨567, true, (31761/250000)⟩, ⟨679, true, (10421/100000)⟩, ⟨179, true, (18787/125000)⟩, ⟨267, true, (106287/1000000)⟩, ⟨27, true, (31103/200000)⟩, ⟨256, true, (12619/125000)⟩, ⟨137, true, (173589/1000000)⟩, ⟨37, true, (36591/250000)⟩, ⟨379, true, (103719/1000000)⟩, ⟨236, true, (13119/125000)⟩, ⟨259, true, (49831/500000)⟩, ⟨59, true, (21567/200000)⟩, ⟨78, true, (131143/1000000)⟩, ⟨38, true, (2259/20000)⟩, ⟨156, true, (104143/1000000)⟩, ⟨146, true, (161497/1000000)⟩, ⟨359, true, (24153/200000)⟩, ⟨147, true, (131143/1000000)⟩, ⟨138, true, (158377/1000000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (103243/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨129, false, (49808378193/88000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨34, false, (827916023427/1000000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 73, 76, 77, 79, 80, 81, 82, 83, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 104, 106, 108, 110, 111, 112, 113, 116, 118, 120, 122, 123, 126, 128, 129, 130, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [89, 85, 24], ⟨14, true, (347497/1000000)⟩⟩, ⟨.polynomial 40, [89, 22, 62], ⟨48, true, (317143/1000000)⟩⟩, ⟨.polynomial 41, [89, 85, 11], ⟨57, true, (78261/250000)⟩⟩, ⟨.polynomial 42, [88, 31, 9], ⟨18, true, (172287/500000)⟩⟩, ⟨.polynomial 43, [87, 86, 14], ⟨79, true, (29021/100000)⟩⟩, ⟨.polynomial 44, [23, 82, 73], ⟨123, true, (36369/125000)⟩⟩, ⟨.polynomial 45, [50, 83, 30], ⟨246, false, (308839/500000)⟩⟩, ⟨.polynomial 46, [51, 85, 33], ⟨127, false, (20251/31250)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (20251/31250)⟩, ⟨246, false, (308839/500000)⟩, ⟨123, true, (36369/125000)⟩, ⟨79, true, (29021/100000)⟩, ⟨18, true, (172287/500000)⟩, ⟨57, true, (78261/250000)⟩, ⟨48, true, (317143/1000000)⟩, ⟨14, true, (347497/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [86, 20, 71], ⟨246, true, (292287/1000000)⟩⟩, ⟨.polynomial 48, [23, 86, 32], ⟨125, true, (59619/200000)⟩⟩, ⟨.polynomial 49, [83, 15, 73], ⟨346, true, (282867/1000000)⟩⟩, ⟨.polynomial 50, [78, 28, 68], ⟨389, true, (289719/1000000)⟩⟩, ⟨.polynomial 51, [16, 71, 70], ⟨158, true, (19973/62500)⟩⟩, ⟨.polynomial 52, [71, 24, 70], ⟨189, true, (42037/125000)⟩⟩, ⟨.polynomial 53, [76, 7], ⟨248, true, (55271/500000)⟩⟩, ⟨.polynomial 54, [9, 7], ⟨237, true, (26661/250000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (26661/250000)⟩, ⟨248, true, (55271/500000)⟩, ⟨189, true, (42037/125000)⟩, ⟨158, true, (19973/62500)⟩, ⟨389, true, (289719/1000000)⟩, ⟨346, true, (282867/1000000)⟩, ⟨125, true, (59619/200000)⟩, ⟨246, true, (292287/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [72, 94, 104, 29, 38, 96, 88], ⟨378, true, (11961/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 95, 105, 30, 16, 96], ⟨147, true, (1123/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [74, 96, 106, 31, 38, 37, 82], ⟨579, true, (95897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [74, 33, 106, 111, 75, 64], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 96, 102, 112, 17, 27, 1], ⟨567, true, (5499/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [74, 94, 109, 37, 41, 46, 85], ⟨579, true, (19557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 90, 107, 51, 22, 97, 88], ⟨456, true, (181107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 91, 108, 52, 109, 92, 10], ⟨568, true, (13771/40000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (13771/40000)⟩, ⟨456, true, (181107/1000000)⟩, ⟨579, true, (19557/200000)⟩, ⟨567, true, (5499/40000)⟩, ⟨246, false, (597/1000)⟩, ⟨579, true, (95897/1000000)⟩, ⟨147, true, (1123/8000)⟩, ⟨378, true, (11961/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [76, 92, 109, 53, 44, 49, 84], ⟨569, true, (24761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 93, 110, 54, 46, 8, 83], ⟨678, true, (98793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 94, 111, 55, 107, 14, 12], ⟨689, true, (17721/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [77, 4, 114, 116, 25, 113], ⟨68, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [78, 5, 115, 117, 81, 66], ⟨346, false, (169961/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [78, 5, 1, 116, 113, 89, 15], ⟨169, true, (59411/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 89, 51, 27, 114, 90, 16], ⟨179, true, (89959/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [79, 37, 3, 116, 125, 25, 111], ⟨236, true, (25809/200000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (25809/200000)⟩, ⟨179, true, (89959/500000)⟩, ⟨169, true, (59411/500000)⟩, ⟨346, false, (169961/250000)⟩, ⟨68, true, (34071/250000)⟩, ⟨689, true, (17721/50000)⟩, ⟨678, true, (98793/1000000)⟩, ⟨569, true, (24761/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨236, true, (25809/200000)⟩, ⟨179, true, (89959/500000)⟩, ⟨169, true, (59411/500000)⟩, ⟨346, false, (169961/250000)⟩, ⟨68, true, (34071/250000)⟩, ⟨689, true, (17721/50000)⟩, ⟨678, true, (98793/1000000)⟩, ⟨569, true, (24761/250000)⟩, ⟨579, true, (19557/200000)⟩, ⟨567, true, (5499/40000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (1123/8000)⟩, ⟨237, true, (26661/250000)⟩, ⟨248, true, (55271/500000)⟩, ⟨389, true, (289719/1000000)⟩, ⟨346, true, (282867/1000000)⟩, ⟨125, true, (59619/200000)⟩, ⟨246, true, (292287/1000000)⟩, ⟨79, true, (29021/100000)⟩, ⟨18, true, (172287/500000)⟩, ⟨14, true, (347497/1000000)⟩, ⟨45, true, (176083/500000)⟩, ⟨13, true, (289243/1000000)⟩, ⟨25, true, (35869/125000)⟩, ⟨24, true, (68303/200000)⟩, ⟨168, true, (120431/1000000)⟩, ⟨257, true, (29967/250000)⟩, ⟨369, true, (3407/25000)⟩, ⟨256, true, (12619/125000)⟩, ⟨137, true, (173589/1000000)⟩, ⟨379, true, (103719/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨78, true, (131143/1000000)⟩, ⟨38, true, (2259/20000)⟩, ⟨146, true, (161497/1000000)⟩, ⟨138, true, (158377/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨148, false, (29937/40000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨129, false, (49808378193/88000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 16, 17, 20, 21, 22, 23, 27, 28, 31, 32, 33, 34, 35, 38, 39, 40, 46, 47, 49, 52, 53, 54, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 5, 83, 4, 21, 68, 67], ⟨456, true, (7913/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [54, 62, 19, 33, 22, 69, 68], ⟨457, true, (60253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [54, 72, 80, 2, 18, 75], ⟨156, true, (105123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [54, 1, 29, 82, 84, 77, 74], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [49, 6, 81, 82, 16, 33, 34], ⟨367, true, (115813/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [50, 7, 82, 83, 86, 40, 19], ⟨368, true, (2126/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [50, 4, 78, 81, 100, 30, 29], ⟨27, true, (83423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 5, 79, 82, 7, 24, 35], ⟨267, true, (1737/12500)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (1737/12500)⟩, ⟨27, true, (83423/500000)⟩, ⟨368, true, (2126/15625)⟩, ⟨367, true, (115813/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨156, true, (105123/1000000)⟩, ⟨457, true, (60253/500000)⟩, ⟨456, true, (7913/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [52, 6, 80, 83, 78, 42, 5], ⟨167, true, (21291/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [12, 75, 4, 84, 82, 78, 6], ⟨157, true, (155179/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [52, 73, 6, 82, 37, 17, 15], ⟨679, true, (151241/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [50, 73, 76, 22, 26, 81, 5], ⟨367, true, (12467/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [49, 74, 75, 2, 102, 34, 45], ⟨37, true, (174227/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [49, 74, 14, 75, 32, 95], ⟨78, true, (139981/1000000)⟩⟩, ⟨.polynomial 55, [96, 73], ⟨289, true, (403967/1000000)⟩⟩, ⟨.polynomial 56, [95, 60], ⟨249, true, (77923/200000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (77923/200000)⟩, ⟨289, true, (403967/1000000)⟩, ⟨78, true, (139981/1000000)⟩, ⟨37, true, (174227/1000000)⟩, ⟨367, true, (12467/100000)⟩, ⟨679, true, (151241/1000000)⟩, ⟨157, true, (155179/1000000)⟩, ⟨167, true, (21291/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [100, 22], ⟨58, true, (698643/1000000)⟩⟩, ⟨.polynomial 58, [101, 23], ⟨89, true, (698643/1000000)⟩⟩, ⟨.polynomial 59, [84, 9], ⟨124, true, (141261/200000)⟩⟩, ⟨.polynomial 60, [12, 107, 98], ⟨24, true, (176423/500000)⟩⟩, ⟨.polynomial 61, [7, 108, 95], ⟨34, true, (360227/1000000)⟩⟩, ⟨.polynomial 0, [110, 108, 20], ⟨45, true, (15353/40000)⟩⟩, ⟨.polynomial 62, [110, 8, 87], ⟨48, true, (325981/1000000)⟩⟩, ⟨.polynomial 63, [110, 107, 32], ⟨57, true, (12939/40000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (12939/40000)⟩, ⟨48, true, (325981/1000000)⟩, ⟨45, true, (15353/40000)⟩, ⟨34, true, (360227/1000000)⟩, ⟨24, true, (176423/500000)⟩, ⟨124, true, (141261/200000)⟩, ⟨89, true, (698643/1000000)⟩, ⟨58, true, (698643/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨57, true, (12939/40000)⟩, ⟨48, true, (325981/1000000)⟩, ⟨45, true, (15353/40000)⟩, ⟨34, true, (360227/1000000)⟩, ⟨24, true, (176423/500000)⟩, ⟨124, true, (141261/200000)⟩, ⟨89, true, (698643/1000000)⟩, ⟨58, true, (698643/1000000)⟩, ⟨249, true, (77923/200000)⟩, ⟨289, true, (403967/1000000)⟩, ⟨37, true, (174227/1000000)⟩, ⟨367, true, (12467/100000)⟩, ⟨679, true, (151241/1000000)⟩, ⟨267, true, (1737/12500)⟩, ⟨378, true, (118069/1000000)⟩, ⟨457, true, (60253/500000)⟩, ⟨456, true, (7913/40000)⟩, ⟨236, true, (25809/200000)⟩, ⟨179, true, (89959/500000)⟩, ⟨169, true, (59411/500000)⟩, ⟨68, true, (34071/250000)⟩, ⟨569, true, (24761/250000)⟩, ⟨579, true, (19557/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (1123/8000)⟩, ⟨248, true, (55271/500000)⟩, ⟨14, true, (347497/1000000)⟩, ⟨168, true, (120431/1000000)⟩, ⟨379, true, (103719/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨38, true, (2259/20000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨125, false, (2069493441/2500000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5113/40000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 20, 22, 23, 24, 25, 26, 28, 31, 32, 34, 35, 37, 44, 49, 54, 55, 57, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [76, 20, 27], ⟨18, true, (69943/200000)⟩⟩, ⟨.polynomial 65, [75, 74, 13], ⟨79, true, (337241/1000000)⟩⟩, ⟨.polynomial 66, [19, 72, 65], ⟨123, true, (63009/200000)⟩⟩, ⟨.polynomial 67, [74, 16, 62], ⟨246, true, (2031/6250)⟩⟩, ⟨.polynomial 68, [74, 73, 23], ⟨129, true, (152411/500000)⟩⟩, ⟨.polynomial 69, [72, 69, 20], ⟨345, true, (153253/500000)⟩⟩, ⟨.polynomial 70, [73, 17, 65], ⟨346, true, (31067/100000)⟩⟩, ⟨.polynomial 71, [71, 21, 63], ⟨358, true, (304069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (304069/1000000)⟩, ⟨346, true, (31067/100000)⟩, ⟨345, true, (153253/500000)⟩, ⟨129, true, (152411/500000)⟩, ⟨246, true, (2031/6250)⟩, ⟨123, true, (63009/200000)⟩, ⟨79, true, (337241/1000000)⟩, ⟨18, true, (69943/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [22, 36, 62], ⟨389, true, (78697/250000)⟩⟩, ⟨.polynomial 73, [33, 67, 64], ⟨148, true, (2611/8000)⟩⟩, ⟨.polynomial 74, [65, 28, 64], ⟨189, true, (182959/500000)⟩⟩, ⟨.polynomial 1, [95, 17, 92, 41, 61], ⟨28, true, (115057/1000000)⟩⟩, ⟨.polynomial 2, [15, 89, 92, 91, 61], ⟨36, true, (22633/200000)⟩⟩, ⟨.polynomial 3, [92, 20, 14, 90, 62], ⟨68, true, (138101/1000000)⟩⟩, ⟨.polynomial 5, [11, 39, 86, 19, 53], ⟨234, true, (60637/500000)⟩⟩, ⟨.polynomial 75, [12, 24, 87, 10, 54], ⟨239, true, (2347/12500)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (2347/12500)⟩, ⟨234, true, (60637/500000)⟩, ⟨68, true, (138101/1000000)⟩, ⟨36, true, (22633/200000)⟩, ⟨28, true, (115057/1000000)⟩, ⟨189, true, (182959/500000)⟩, ⟨148, true, (2611/8000)⟩, ⟨389, true, (78697/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [13, 8, 88, 81, 51], ⟨235, true, (199577/1000000)⟩⟩, ⟨.polynomial 7, [43, 88, 95, 22, 70], ⟨147, true, (71017/500000)⟩⟩, ⟨.polynomial 76, [3, 8, 23, 84, 55], ⟨248, true, (24139/200000)⟩⟩, ⟨.polynomial 8, [26, 79, 48, 80, 68], ⟨589, true, (108699/1000000)⟩⟩, ⟨.polynomial 9, [14, 77, 85, 80, 54], ⟨359, true, (125367/1000000)⟩⟩, ⟨.polynomial 11, [26, 84, 91, 89, 66], ⟨146, true, (163243/1000000)⟩⟩, ⟨.polynomial 77, [27, 79, 17, 84, 63], ⟨149, true, (6321/50000)⟩⟩, ⟨.polynomial 13, [11, 15, 30, 95, 63], ⟨38, true, (119289/1000000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (119289/1000000)⟩, ⟨149, true, (6321/50000)⟩, ⟨146, true, (163243/1000000)⟩, ⟨359, true, (125367/1000000)⟩, ⟨589, true, (108699/1000000)⟩, ⟨248, true, (24139/200000)⟩, ⟨147, true, (71017/500000)⟩, ⟨235, true, (199577/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [23, 78, 30, 79, 55], ⟨78, true, (1413/10000)⟩⟩, ⟨.polynomial 15, [100, 5, 31, 82, 56], ⟨59, true, (21763/200000)⟩⟩, ⟨.polynomial 16, [34, 83, 21, 86, 59], ⟨259, true, (12403/100000)⟩⟩, ⟨.polynomial 78, [48, 15, 96, 34, 0, 13, 73], ⟨256, true, (53351/500000)⟩⟩, ⟨.polynomial 24, [32, 92, 99, 108, 106, 11, 66], ⟨27, true, (86103/500000)⟩⟩, ⟨.polynomial 79, [6, 46, 24, 22, 37, 92, 72], ⟨369, true, (168827/1000000)⟩⟩, ⟨.polynomial 80, [10, 40, 36, 94, 4, 44, 78], ⟨379, true, (13803/125000)⟩⟩, ⟨.polynomial 81, [11, 109, 37, 46, 5, 89, 79], ⟨479, true, (59583/500000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (59583/500000)⟩, ⟨379, true, (13803/125000)⟩, ⟨369, true, (168827/1000000)⟩, ⟨27, true, (86103/500000)⟩, ⟨256, true, (53351/500000)⟩, ⟨259, true, (12403/100000)⟩, ⟨59, true, (21763/200000)⟩, ⟨78, true, (1413/10000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [31, 54, 21, 32, 107, 88, 78], ⟨157, true, (91989/500000)⟩⟩, ⟨.polynomial 31, [18, 0, 38, 97, 30, 48, 70], ⟨257, true, (144423/1000000)⟩⟩, ⟨.polynomial 32, [10, 53, 25, 110, 40, 97, 84], ⟨168, true, (129291/1000000)⟩⟩, ⟨.polynomial 83, [42, 54, 15, 111, 9, 0, 81], ⟨156, true, (12233/100000)⟩⟩, ⟨.polynomial 84, [21, 91, 41, 50, 33, 94, 73], ⟨278, true, (142139/1000000)⟩⟩, ⟨.polynomial 35, [8, 115, 108], ⟨24, true, (179103/500000)⟩⟩, ⟨.polynomial 37, [25, 114, 101], ⟨13, true, (59833/200000)⟩⟩, ⟨.polynomial 39, [118, 115, 17], ⟨14, true, (349243/1000000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (349243/1000000)⟩, ⟨13, true, (59833/200000)⟩, ⟨24, true, (179103/500000)⟩, ⟨278, true, (142139/1000000)⟩, ⟨156, true, (12233/100000)⟩, ⟨168, true, (129291/1000000)⟩, ⟨257, true, (144423/1000000)⟩, ⟨157, true, (91989/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨14, true, (349243/1000000)⟩, ⟨13, true, (59833/200000)⟩, ⟨24, true, (179103/500000)⟩, ⟨278, true, (142139/1000000)⟩, ⟨156, true, (12233/100000)⟩, ⟨168, true, (129291/1000000)⟩, ⟨257, true, (144423/1000000)⟩, ⟨157, true, (91989/500000)⟩, ⟨479, true, (59583/500000)⟩, ⟨379, true, (13803/125000)⟩, ⟨369, true, (168827/1000000)⟩, ⟨27, true, (86103/500000)⟩, ⟨256, true, (53351/500000)⟩, ⟨259, true, (12403/100000)⟩, ⟨59, true, (21763/200000)⟩, ⟨78, true, (1413/10000)⟩, ⟨38, true, (119289/1000000)⟩, ⟨149, true, (6321/50000)⟩, ⟨146, true, (163243/1000000)⟩, ⟨359, true, (125367/1000000)⟩, ⟨248, true, (24139/200000)⟩, ⟨147, true, (71017/500000)⟩, ⟨239, true, (2347/12500)⟩, ⟨234, true, (60637/500000)⟩, ⟨68, true, (138101/1000000)⟩, ⟨36, true, (22633/200000)⟩, ⟨189, true, (182959/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨246, true, (2031/6250)⟩, ⟨123, true, (63009/200000)⟩, ⟨79, true, (337241/1000000)⟩, ⟨57, true, (12939/40000)⟩, ⟨45, true, (15353/40000)⟩, ⟨124, true, (141261/200000)⟩, ⟨89, true, (698643/1000000)⟩, ⟨58, true, (698643/1000000)⟩, ⟨289, true, (403967/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨456, true, (7913/40000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨18, false, (29937/40000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 32, 36, 37, 38, 40, 42, 45, 46, 47, 49, 54, 56, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [85, 15, 66], ⟨48, true, (3273/10000)⟩⟩, ⟨.polynomial 42, [84, 25, 6], ⟨18, true, (45049/125000)⟩⟩, ⟨.polynomial 50, [39, 11, 64], ⟨389, true, (321493/1000000)⟩⟩, ⟨.polynomial 85, [24, 69, 66], ⟨148, true, (164017/500000)⟩⟩, ⟨.polynomial 51, [11, 68, 67], ⟨158, true, (184989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [66, 83, 90, 16, 5, 38], ⟨147, true, (142269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [67, 84, 91, 17, 20, 19, 74], ⟨579, true, (99313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 83, 87, 96, 38, 13, 0], ⟨567, true, (72873/500000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (72873/500000)⟩, ⟨579, true, (99313/1000000)⟩, ⟨147, true, (142269/1000000)⟩, ⟨158, true, (184989/500000)⟩, ⟨148, true, (164017/500000)⟩, ⟨389, true, (321493/1000000)⟩, ⟨18, true, (45049/125000)⟩, ⟨48, true, (3273/10000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 78, 91, 33, 43, 35, 3], ⟨568, true, (74287/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 79, 92, 34, 43, 6, 35], ⟨689, true, (382677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [67, 48, 94, 96, 9, 45], ⟨68, true, (138279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 2, 0, 95, 93, 76, 37], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 76, 27, 43, 94, 77, 38], ⟨179, true, (193749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 18, 2, 96, 104, 42, 92], ⟨236, true, (5361/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 4, 94, 3, 46, 83, 82], ⟨456, true, (220009/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [69, 77, 45, 30, 47, 84, 83], ⟨457, true, (61933/500000)⟩⟩]
def state18 : List Endpoint := [⟨457, true, (61933/500000)⟩, ⟨456, true, (220009/1000000)⟩, ⟨236, true, (5361/40000)⟩, ⟨179, true, (193749/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨68, true, (138279/1000000)⟩, ⟨689, true, (382677/1000000)⟩, ⟨568, true, (74287/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 86, 93, 2, 29, 35, 81], ⟨569, true, (20399/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [70, 87, 94, 3, 20, 54, 80], ⟨678, true, (103529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [70, 2, 24, 96, 97, 91, 45], ⟨378, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [70, 37, 96, 47, 67, 15], ⟨168, false, (49581/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [67, 4, 91, 94, 6, 48, 32], ⟨267, true, (74601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [68, 5, 92, 95, 91, 39, 25], ⟨167, true, (54809/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [67, 86, 3, 93, 44, 35, 58], ⟨279, true, (37067/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [68, 87, 4, 94, 33, 6, 13], ⟨679, true, (81993/500000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (81993/500000)⟩, ⟨279, true, (37067/200000)⟩, ⟨167, true, (54809/500000)⟩, ⟨267, true, (74601/500000)⟩, ⟨168, false, (49581/125000)⟩, ⟨378, true, (15181/125000)⟩, ⟨678, true, (103529/1000000)⟩, ⟨569, true, (20399/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 87, 88, 31, 111, 25, 40], ⟨37, true, (36051/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [65, 87, 12, 88, 23, 59], ⟨78, true, (142739/1000000)⟩⟩, ⟨.polynomial 57, [107, 8], ⟨58, true, (703379/1000000)⟩⟩, ⟨.polynomial 58, [108, 9], ⟨89, true, (703379/1000000)⟩⟩, ⟨.polynomial 59, [95, 6], ⟨124, true, (177367/250000)⟩⟩, ⟨.polynomial 61, [4, 114, 103], ⟨34, true, (73251/200000)⟩⟩, ⟨.polynomial 0, [116, 114, 15], ⟨45, true, (406009/1000000)⟩⟩, ⟨.polynomial 62, [116, 5, 97], ⟨48, true, (328739/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (328739/1000000)⟩, ⟨45, true, (406009/1000000)⟩, ⟨34, true, (73251/200000)⟩, ⟨124, true, (177367/250000)⟩, ⟨89, true, (703379/1000000)⟩, ⟨58, true, (703379/1000000)⟩, ⟨78, true, (142739/1000000)⟩, ⟨37, true, (36051/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨48, true, (328739/1000000)⟩, ⟨45, true, (406009/1000000)⟩, ⟨34, true, (73251/200000)⟩, ⟨124, true, (177367/250000)⟩, ⟨89, true, (703379/1000000)⟩, ⟨58, true, (703379/1000000)⟩, ⟨37, true, (36051/200000)⟩, ⟨679, true, (81993/500000)⟩, ⟨279, true, (37067/200000)⟩, ⟨267, true, (74601/500000)⟩, ⟨168, false, (49581/125000)⟩, ⟨378, true, (15181/125000)⟩, ⟨457, true, (61933/500000)⟩, ⟨456, true, (220009/1000000)⟩, ⟨236, true, (5361/40000)⟩, ⟨179, true, (193749/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨68, true, (138279/1000000)⟩, ⟨689, true, (382677/1000000)⟩, ⟨567, true, (72873/500000)⟩, ⟨579, true, (99313/1000000)⟩, ⟨147, true, (142269/1000000)⟩, ⟨14, true, (349243/1000000)⟩, ⟨24, true, (179103/500000)⟩, ⟨278, true, (142139/1000000)⟩, ⟨168, true, (129291/1000000)⟩, ⟨257, true, (144423/1000000)⟩, ⟨479, true, (59583/500000)⟩, ⟨379, true, (13803/125000)⟩, ⟨59, true, (21763/200000)⟩, ⟨38, true, (119289/1000000)⟩, ⟨149, true, (6321/50000)⟩, ⟨248, true, (24139/200000)⟩, ⟨234, true, (60637/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨249, false, (86546152447/100000000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 32, 34, 35, 37, 38, 40, 41, 46, 48, 49, 52, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [78, 75, 19], ⟨57, true, (165873/500000)⟩⟩, ⟨.polynomial 64, [78, 18, 26], ⟨18, true, (36057/100000)⟩⟩, ⟨.polynomial 65, [77, 76, 9], ⟨79, true, (174993/500000)⟩⟩, ⟨.polynomial 66, [17, 74, 67], ⟨123, true, (12801/40000)⟩⟩, ⟨.polynomial 86, [76, 30, 16], ⟨245, true, (361289/1000000)⟩⟩, ⟨.polynomial 67, [77, 14, 66], ⟨246, true, (167601/500000)⟩⟩, ⟨.polynomial 87, [78, 14, 33], ⟨249, true, (397501/1000000)⟩⟩, ⟨.polynomial 68, [78, 77, 23], ⟨129, true, (61593/200000)⟩⟩]
def state21 : List Endpoint := [⟨129, true, (61593/200000)⟩, ⟨249, true, (397501/1000000)⟩, ⟨246, true, (167601/500000)⟩, ⟨245, true, (361289/1000000)⟩, ⟨123, true, (12801/40000)⟩, ⟨79, true, (174993/500000)⟩, ⟨18, true, (36057/100000)⟩, ⟨57, true, (165873/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 88, [32, 16, 64], ⟨289, true, (210237/500000)⟩⟩, ⟨.polynomial 69, [77, 74, 21], ⟨345, true, (154933/500000)⟩⟩, ⟨.polynomial 71, [75, 21, 68], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 72, [22, 39, 67], ⟨389, true, (40609/125000)⟩⟩, ⟨.polynomial 73, [33, 72, 69], ⟨148, true, (328269/1000000)⟩⟩, ⟨.polynomial 74, [70, 28, 69], ⟨189, true, (379749/1000000)⟩⟩, ⟨.polynomial 1, [99, 18, 96, 44, 66], ⟨28, true, (117691/1000000)⟩⟩, ⟨.polynomial 2, [17, 93, 96, 95, 66], ⟨36, true, (56989/500000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (56989/500000)⟩, ⟨28, true, (117691/1000000)⟩, ⟨189, true, (379749/1000000)⟩, ⟨148, true, (328269/1000000)⟩, ⟨389, true, (40609/125000)⟩, ⟨358, true, (38431/125000)⟩, ⟨345, true, (154933/500000)⟩, ⟨289, true, (210237/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 3, [96, 21, 16, 94, 67], ⟨68, true, (139111/1000000)⟩⟩, ⟨.polynomial 89, [50, 88, 13, 11, 63], ⟨236, true, (67963/500000)⟩⟩, ⟨.polynomial 5, [14, 50, 91, 21, 61], ⟨234, true, (126213/1000000)⟩⟩, ⟨.polynomial 6, [15, 8, 92, 85, 58], ⟨235, true, (203359/1000000)⟩⟩, ⟨.polynomial 7, [42, 92, 99, 23, 75], ⟨147, true, (28539/200000)⟩⟩, ⟨.polynomial 76, [2, 8, 24, 88, 62], ⟨248, true, (61577/500000)⟩⟩, ⟨.polynomial 90, [17, 53, 25, 84, 67], ⟨145, true, (129011/1000000)⟩⟩, ⟨.polynomial 8, [28, 85, 52, 86, 74], ⟨589, true, (109469/1000000)⟩⟩]
def state23 : List Endpoint := [⟨589, true, (109469/1000000)⟩, ⟨145, true, (129011/1000000)⟩, ⟨248, true, (61577/500000)⟩, ⟨147, true, (28539/200000)⟩, ⟨235, true, (203359/1000000)⟩, ⟨234, true, (126213/1000000)⟩, ⟨236, true, (67963/500000)⟩, ⟨68, true, (139111/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 9, [14, 83, 90, 86, 62], ⟨359, true, (125929/1000000)⟩⟩, ⟨.polynomial 11, [28, 89, 96, 94, 73], ⟨146, true, (40923/250000)⟩⟩, ⟨.polynomial 13, [11, 15, 31, 99, 70], ⟨38, true, (24249/200000)⟩⟩, ⟨.polynomial 91, [0, 13, 25, 15, 76], ⟨138, true, (186227/1000000)⟩⟩, ⟨.polynomial 14, [26, 84, 32, 85, 63], ⟨78, true, (143401/1000000)⟩⟩, ⟨.polynomial 15, [105, 5, 33, 88, 64], ⟨59, true, (109557/1000000)⟩⟩, ⟨.polynomial 16, [23, 89, 22, 92, 67], ⟨259, true, (63/500)⟩⟩, ⟨.polynomial 24, [54, 96, 103, 112, 110, 11, 73], ⟨27, true, (43433/250000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (43433/250000)⟩, ⟨259, true, (63/500)⟩, ⟨59, true, (109557/1000000)⟩, ⟨78, true, (143401/1000000)⟩, ⟨138, true, (186227/1000000)⟩, ⟨38, true, (24249/200000)⟩, ⟨146, true, (40923/250000)⟩, ⟨359, true, (125929/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 80, [8, 38, 36, 97, 2, 43, 82], ⟨379, true, (28089/250000)⟩⟩, ⟨.polynomial 81, [9, 112, 37, 45, 3, 93, 83], ⟨479, true, (4907/40000)⟩⟩, ⟨.polynomial 82, [32, 54, 20, 33, 110, 92, 83], ⟨157, true, (48627/250000)⟩⟩, ⟨.polynomial 31, [16, 0, 38, 100, 31, 47, 76], ⟨257, true, (149247/1000000)⟩⟩, ⟨.polynomial 32, [9, 52, 24, 113, 40, 100, 88], ⟨168, true, (65833/500000)⟩⟩, ⟨.polynomial 83, [42, 53, 13, 114, 7, 0, 86], ⟨156, true, (125983/1000000)⟩⟩, ⟨.polynomial 92, [111, 54, 26, 109, 29, 102, 48], ⟨239, true, (203353/1000000)⟩⟩, ⟨.polynomial 93, [35, 57, 11, 109, 112, 55, 82], ⟨369, true, (36469/200000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (36469/200000)⟩, ⟨239, true, (203353/1000000)⟩, ⟨156, true, (125983/1000000)⟩, ⟨168, true, (65833/500000)⟩, ⟨257, true, (149247/1000000)⟩, ⟨157, true, (48627/250000)⟩, ⟨479, true, (4907/40000)⟩, ⟨379, true, (28089/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨369, true, (36469/200000)⟩, ⟨239, true, (203353/1000000)⟩, ⟨156, true, (125983/1000000)⟩, ⟨168, true, (65833/500000)⟩, ⟨257, true, (149247/1000000)⟩, ⟨157, true, (48627/250000)⟩, ⟨479, true, (4907/40000)⟩, ⟨379, true, (28089/250000)⟩, ⟨27, true, (43433/250000)⟩, ⟨259, true, (63/500)⟩, ⟨59, true, (109557/1000000)⟩, ⟨78, true, (143401/1000000)⟩, ⟨38, true, (24249/200000)⟩, ⟨146, true, (40923/250000)⟩, ⟨359, true, (125929/1000000)⟩, ⟨145, true, (129011/1000000)⟩, ⟨248, true, (61577/500000)⟩, ⟨147, true, (28539/200000)⟩, ⟨234, true, (126213/1000000)⟩, ⟨236, true, (67963/500000)⟩, ⟨68, true, (139111/1000000)⟩, ⟨36, true, (56989/500000)⟩, ⟨189, true, (379749/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨246, true, (167601/500000)⟩, ⟨123, true, (12801/40000)⟩, ⟨79, true, (174993/500000)⟩, ⟨57, true, (165873/500000)⟩, ⟨45, true, (406009/1000000)⟩, ⟨124, true, (177367/250000)⟩, ⟨89, true, (703379/1000000)⟩, ⟨58, true, (703379/1000000)⟩, ⟨279, true, (37067/200000)⟩, ⟨378, true, (15181/125000)⟩, ⟨456, true, (220009/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨134, false, (34887/40000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 29, 34, 36, 37, 39, 41, 43, 44, 45, 48, 51, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 84, [18, 57, 29, 33, 25, 60, 42], ⟨278, true, (146373/1000000)⟩⟩, ⟨.polynomial 35, [9, 80, 73], ⟨24, true, (89933/250000)⟩⟩, ⟨.polynomial 37, [23, 79, 66], ⟨13, true, (149989/500000)⟩⟩, ⟨.polynomial 39, [83, 80, 16], ⟨14, true, (87423/250000)⟩⟩, ⟨.polynomial 40, [83, 15, 64], ⟨48, true, (329401/1000000)⟩⟩, ⟨.polynomial 42, [82, 25, 8], ⟨18, true, (363777/1000000)⟩⟩, ⟨.polynomial 44, [25, 77, 70], ⟨123, true, (160963/500000)⟩⟩, ⟨.polynomial 94, [6, 39, 63], ⟨289, true, (106177/250000)⟩⟩]
def state26 : List Endpoint := [⟨289, true, (106177/250000)⟩, ⟨123, true, (160963/500000)⟩, ⟨18, true, (363777/1000000)⟩, ⟨48, true, (329401/1000000)⟩, ⟨14, true, (87423/250000)⟩, ⟨13, true, (149989/500000)⟩, ⟨24, true, (89933/250000)⟩, ⟨278, true, (146373/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [41, 15, 64], ⟨389, true, (81701/250000)⟩⟩, ⟨.polynomial 85, [26, 69, 66], ⟨148, true, (65739/200000)⟩⟩, ⟨.polynomial 51, [15, 68, 67], ⟨158, true, (95127/250000)⟩⟩, ⟨.polynomial 95, [35, 58], ⟨256, true, (13639/125000)⟩⟩, ⟨.polynomial 96, [27], ⟨134, false, (870989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 85, 92, 21, 9, 42], ⟨147, true, (35689/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [69, 86, 93, 22, 24, 23, 76], ⟨579, true, (99679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 85, 89, 98, 42, 19, 0], ⟨567, true, (37061/250000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (37061/250000)⟩, ⟨579, true, (99679/1000000)⟩, ⟨147, true, (35689/250000)⟩, ⟨134, false, (870989/1000000)⟩, ⟨256, true, (13639/125000)⟩, ⟨158, true, (95127/250000)⟩, ⟨148, true, (65739/200000)⟩, ⟨389, true, (81701/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 80, 93, 37, 47, 39, 5], ⟨568, true, (94083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 81, 94, 38, 47, 8, 39], ⟨689, true, (97361/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [69, 52, 96, 98, 13, 49], ⟨68, true, (87/625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 2, 0, 97, 95, 78, 41], ⟨169, true, (123433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 78, 31, 47, 96, 79, 42], ⟨179, true, (100781/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 3, 95, 2, 49, 84, 83], ⟨456, true, (116057/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 78, 48, 33, 50, 85, 84], ⟨457, true, (6311/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 87, 94, 42, 32, 37, 82], ⟨569, true, (51177/500000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (51177/500000)⟩, ⟨457, true, (6311/50000)⟩, ⟨456, true, (116057/500000)⟩, ⟨179, true, (100781/500000)⟩, ⟨169, true, (123433/1000000)⟩, ⟨68, true, (87/625)⟩, ⟨689, true, (97361/250000)⟩, ⟨568, true, (94083/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 88, 95, 43, 23, 57, 81], ⟨678, true, (104609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [72, 2, 29, 97, 98, 92, 48], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [72, 39, 97, 50, 44, 19], ⟨236, true, (137183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [73, 40, 98, 51, 71, 17], ⟨168, false, (77369/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [71, 5, 93, 96, 1, 52, 16], ⟨267, true, (38301/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [72, 6, 94, 97, 93, 42, 31], ⟨167, true, (110303/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [71, 88, 4, 95, 31, 39, 22], ⟨279, true, (193083/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [72, 89, 5, 96, 31, 7, 13], ⟨679, true, (41959/250000)⟩⟩]
def state29 : List Endpoint := [⟨679, true, (41959/250000)⟩, ⟨279, true, (193083/1000000)⟩, ⟨167, true, (110303/1000000)⟩, ⟨267, true, (38301/250000)⟩, ⟨168, false, (77369/200000)⟩, ⟨236, true, (137183/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨678, true, (104609/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨679, true, (41959/250000)⟩, ⟨279, true, (193083/1000000)⟩, ⟨167, true, (110303/1000000)⟩, ⟨267, true, (38301/250000)⟩, ⟨168, false, (77369/200000)⟩, ⟨236, true, (137183/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨678, true, (104609/1000000)⟩, ⟨457, true, (6311/50000)⟩, ⟨456, true, (116057/500000)⟩, ⟨179, true, (100781/500000)⟩, ⟨169, true, (123433/1000000)⟩, ⟨68, true, (87/625)⟩, ⟨689, true, (97361/250000)⟩, ⟨567, true, (37061/250000)⟩, ⟨579, true, (99679/1000000)⟩, ⟨147, true, (35689/250000)⟩, ⟨134, false, (870989/1000000)⟩, ⟨18, true, (363777/1000000)⟩, ⟨14, true, (87423/250000)⟩, ⟨13, true, (149989/500000)⟩, ⟨24, true, (89933/250000)⟩, ⟨278, true, (146373/1000000)⟩, ⟨168, true, (65833/500000)⟩, ⟨157, true, (48627/250000)⟩, ⟨479, true, (4907/40000)⟩, ⟨379, true, (28089/250000)⟩, ⟨59, true, (109557/1000000)⟩, ⟨38, true, (24249/200000)⟩, ⟨248, true, (61577/500000)⟩, ⟨234, true, (126213/1000000)⟩, ⟨89, true, (703379/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (411849987551/500000000000)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 26, 28, 29, 30, 31, 35, 37, 38, 39, 42, 44, 48, 50, 62, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 53, 54, 24, 77, 20, 28], ⟨37, true, (181861/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [34, 53, 11, 54, 19, 32], ⟨78, true, (71917/500000)⟩⟩, ⟨.polynomial 57, [73, 9], ⟨58, true, (704459/1000000)⟩⟩, ⟨.polynomial 58, [74, 10], ⟨89, true, (704459/1000000)⟩⟩, ⟨.polynomial 59, [61, 6], ⟨124, true, (710153/1000000)⟩⟩, ⟨.polynomial 61, [4, 80, 69], ⟨34, true, (367861/1000000)⟩⟩, ⟨.polynomial 0, [82, 80, 15], ⟨45, true, (209057/500000)⟩⟩, ⟨.polynomial 62, [82, 5, 63], ⟨48, true, (164917/500000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (164917/500000)⟩, ⟨45, true, (209057/500000)⟩, ⟨34, true, (367861/1000000)⟩, ⟨124, true, (710153/1000000)⟩, ⟨89, true, (704459/1000000)⟩, ⟨58, true, (704459/1000000)⟩, ⟨78, true, (71917/500000)⟩, ⟨37, true, (181861/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [82, 79, 22], ⟨57, true, (83561/250000)⟩⟩, ⟨.polynomial 64, [82, 21, 32], ⟨18, true, (181933/500000)⟩⟩, ⟨.polynomial 65, [81, 80, 10], ⟨79, true, (88459/250000)⟩⟩, ⟨.polynomial 66, [16, 78, 71], ⟨123, true, (323183/1000000)⟩⟩, ⟨.polynomial 67, [80, 15, 69], ⟨246, true, (84801/250000)⟩⟩, ⟨.polynomial 87, [81, 14, 38], ⟨249, true, (204379/500000)⟩⟩, ⟨.polynomial 68, [81, 80, 25], ⟨129, true, (309433/1000000)⟩⟩, ⟨.polynomial 88, [37, 16, 67], ⟨289, true, (54057/125000)⟩⟩]
def state31 : List Endpoint := [⟨289, true, (54057/125000)⟩, ⟨129, true, (309433/1000000)⟩, ⟨249, true, (204379/500000)⟩, ⟨246, true, (84801/250000)⟩, ⟨123, true, (323183/1000000)⟩, ⟨79, true, (88459/250000)⟩, ⟨18, true, (181933/500000)⟩, ⟨57, true, (83561/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 69, [80, 77, 24], ⟨345, true, (15611/50000)⟩⟩, ⟨.polynomial 71, [78, 23, 71], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 72, [24, 44, 70], ⟨389, true, (327259/1000000)⟩⟩, ⟨.polynomial 73, [35, 75, 72], ⟨148, true, (82189/250000)⟩⟩, ⟨.polynomial 74, [73, 30, 72], ⟨189, true, (193781/500000)⟩⟩, ⟨.polynomial 1, [102, 17, 99, 49, 69], ⟨28, true, (59231/500000)⟩⟩, ⟨.polynomial 2, [16, 96, 99, 98, 69], ⟨36, true, (57097/500000)⟩⟩, ⟨.polynomial 3, [99, 20, 15, 97, 70], ⟨68, true, (34851/250000)⟩⟩]
def state32 : List Endpoint := [⟨68, true, (34851/250000)⟩, ⟨36, true, (57097/500000)⟩, ⟨28, true, (59231/500000)⟩, ⟨189, true, (193781/500000)⟩, ⟨148, true, (82189/250000)⟩, ⟨389, true, (327259/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨345, true, (15611/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 89, [54, 91, 12, 11, 66], ⟨236, true, (139149/1000000)⟩⟩, ⟨.polynomial 5, [13, 54, 94, 20, 65], ⟨234, true, (127709/1000000)⟩⟩, ⟨.polynomial 6, [14, 8, 95, 88, 63], ⟨235, true, (51247/250000)⟩⟩, ⟨.polynomial 7, [46, 95, 102, 22, 78], ⟨147, true, (2232/15625)⟩⟩, ⟨.polynomial 76, [2, 8, 23, 91, 45], ⟨248, true, (12403/100000)⟩⟩, ⟨.polynomial 8, [26, 87, 56, 88, 76], ⟨589, true, (21943/200000)⟩⟩, ⟨.polynomial 9, [13, 85, 92, 88, 66], ⟨359, true, (126323/1000000)⟩⟩, ⟨.polynomial 11, [26, 91, 98, 96, 75], ⟨146, true, (163789/1000000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (163789/1000000)⟩, ⟨359, true, (126323/1000000)⟩, ⟨589, true, (21943/200000)⟩, ⟨248, true, (12403/100000)⟩, ⟨147, true, (2232/15625)⟩, ⟨235, true, (51247/250000)⟩, ⟨234, true, (127709/1000000)⟩, ⟨236, true, (139149/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [10, 14, 29, 101, 73], ⟨38, true, (7607/62500)⟩⟩, ⟨.polynomial 91, [0, 12, 23, 14, 78], ⟨138, true, (5929/31250)⟩⟩, ⟨.polynomial 14, [24, 86, 30, 87, 67], ⟨78, true, (143991/1000000)⟩⟩, ⟨.polynomial 15, [107, 5, 31, 90, 68], ⟨59, true, (13717/125000)⟩⟩, ⟨.polynomial 16, [22, 91, 21, 94, 71], ⟨259, true, (128273/1000000)⟩⟩, ⟨.polynomial 24, [58, 98, 105, 114, 112, 10, 76], ⟨27, true, (87129/500000)⟩⟩, ⟨.polynomial 80, [8, 37, 34, 99, 2, 44, 84], ⟨379, true, (28201/250000)⟩⟩, ⟨.polynomial 81, [9, 114, 35, 47, 3, 95, 85], ⟨479, true, (24953/200000)⟩⟩]
def state34 : List Endpoint := [⟨479, true, (24953/200000)⟩, ⟨379, true, (28201/250000)⟩, ⟨27, true, (87129/500000)⟩, ⟨259, true, (128273/1000000)⟩, ⟨59, true, (13717/125000)⟩, ⟨78, true, (143991/1000000)⟩, ⟨138, true, (5929/31250)⟩, ⟨38, true, (7607/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨479, true, (24953/200000)⟩, ⟨379, true, (28201/250000)⟩, ⟨27, true, (87129/500000)⟩, ⟨259, true, (128273/1000000)⟩, ⟨59, true, (13717/125000)⟩, ⟨78, true, (143991/1000000)⟩, ⟨138, true, (5929/31250)⟩, ⟨38, true, (7607/62500)⟩, ⟨146, true, (163789/1000000)⟩, ⟨359, true, (126323/1000000)⟩, ⟨589, true, (21943/200000)⟩, ⟨248, true, (12403/100000)⟩, ⟨147, true, (2232/15625)⟩, ⟨234, true, (127709/1000000)⟩, ⟨236, true, (139149/1000000)⟩, ⟨68, true, (34851/250000)⟩, ⟨36, true, (57097/500000)⟩, ⟨189, true, (193781/500000)⟩, ⟨389, true, (327259/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨289, true, (54057/125000)⟩, ⟨246, true, (84801/250000)⟩, ⟨123, true, (323183/1000000)⟩, ⟨79, true, (88459/250000)⟩, ⟨18, true, (181933/500000)⟩, ⟨57, true, (83561/250000)⟩, ⟨45, true, (209057/500000)⟩, ⟨124, true, (710153/1000000)⟩, ⟨89, true, (704459/1000000)⟩, ⟨58, true, (704459/1000000)⟩, ⟨279, true, (193083/1000000)⟩, ⟨267, true, (38301/250000)⟩, ⟨168, false, (77369/200000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨457, true, (6311/50000)⟩, ⟨456, true, (116057/500000)⟩, ⟨169, true, (123433/1000000)⟩, ⟨689, true, (97361/250000)⟩, ⟨579, true, (99679/1000000)⟩, ⟨134, false, (870989/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 35, 36, 37, 41, 43, 44, 46, 48, 49, 51, 53, 55, 57, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 82, [24, 38, 17, 25, 79, 61, 52], ⟨157, true, (199097/1000000)⟩⟩, ⟨.polynomial 31, [14, 0, 28, 69, 23, 35, 40], ⟨257, true, (151853/1000000)⟩⟩, ⟨.polynomial 32, [9, 38, 20, 82, 30, 69, 57], ⟨168, true, (132331/1000000)⟩⟩, ⟨.polynomial 83, [32, 39, 13, 83, 7, 0, 55], ⟨156, true, (2549/20000)⟩⟩, ⟨.polynomial 92, [80, 40, 22, 78, 24, 71, 36], ⟨239, true, (106157/500000)⟩⟩, ⟨.polynomial 93, [27, 42, 11, 78, 81, 41, 52], ⟨369, true, (187/1000)⟩⟩, ⟨.polynomial 84, [19, 66, 33, 39, 28, 69, 45], ⟨278, true, (9221/62500)⟩⟩, ⟨.polynomial 35, [9, 89, 82], ⟨24, true, (180129/500000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (180129/500000)⟩, ⟨278, true, (9221/62500)⟩, ⟨369, true, (187/1000)⟩, ⟨239, true, (106157/500000)⟩, ⟨156, true, (2549/20000)⟩, ⟨168, true, (132331/1000000)⟩, ⟨257, true, (151853/1000000)⟩, ⟨157, true, (199097/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [24, 88, 75], ⟨13, true, (150097/500000)⟩⟩, ⟨.polynomial 97, [25, 86, 3], ⟨39, true, (197097/500000)⟩⟩, ⟨.polynomial 39, [93, 90, 18], ⟨14, true, (349789/1000000)⟩⟩, ⟨.polynomial 40, [93, 16, 74], ⟨48, true, (329991/1000000)⟩⟩, ⟨.polynomial 42, [92, 27, 9], ⟨18, true, (72947/200000)⟩⟩, ⟨.polynomial 44, [27, 87, 80], ⟨123, true, (325149/1000000)⟩⟩, ⟨.polynomial 45, [63, 35, 88], ⟨146, false, (439971/1000000)⟩⟩, ⟨.polynomial 94, [8, 45, 74], ⟨289, true, (433619/1000000)⟩⟩]
def state36 : List Endpoint := [⟨289, true, (433619/1000000)⟩, ⟨146, false, (439971/1000000)⟩, ⟨123, true, (325149/1000000)⟩, ⟨18, true, (72947/200000)⟩, ⟨48, true, (329991/1000000)⟩, ⟨14, true, (349789/1000000)⟩, ⟨39, true, (197097/500000)⟩, ⟨13, true, (150097/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [49, 17, 75], ⟨389, true, (327707/1000000)⟩⟩, ⟨.polynomial 85, [29, 80, 77], ⟨148, true, (20553/62500)⟩⟩, ⟨.polynomial 51, [17, 79, 78], ⟨158, true, (385097/1000000)⟩⟩, ⟨.polynomial 95, [40, 69], ⟨256, true, (22083/200000)⟩⟩, ⟨.polynomial 98, [55, 5], ⟨145, true, (66143/500000)⟩⟩, ⟨.polynomial 96, [0], ⟨134, false, (433857/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [80, 97, 104, 24, 11, 49], ⟨147, true, (142861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [81, 98, 105, 25, 27, 26, 88], ⟨579, true, (100009/1000000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (100009/1000000)⟩, ⟨147, true, (142861/1000000)⟩, ⟨134, false, (433857/500000)⟩, ⟨145, true, (66143/500000)⟩, ⟨256, true, (22083/200000)⟩, ⟨158, true, (385097/1000000)⟩, ⟨148, true, (20553/62500)⟩, ⟨389, true, (327707/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 97, 101, 110, 49, 22, 0], ⟨567, true, (7467/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 92, 105, 41, 54, 44, 6], ⟨568, true, (18881/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 93, 106, 42, 54, 9, 43], ⟨689, true, (391593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 62, 108, 110, 15, 56], ⟨68, true, (5577/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [81, 2, 0, 109, 107, 90, 45], ⟨169, true, (124263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 90, 34, 54, 108, 91, 46], ⟨179, true, (2567/12500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [82, 3, 107, 2, 56, 96, 95], ⟨456, true, (59573/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [83, 90, 54, 36, 57, 97, 96], ⟨457, true, (25501/200000)⟩⟩]
def state38 : List Endpoint := [⟨457, true, (25501/200000)⟩, ⟨456, true, (59573/250000)⟩, ⟨179, true, (2567/12500)⟩, ⟨169, true, (124263/1000000)⟩, ⟨68, true, (5577/40000)⟩, ⟨689, true, (391593/1000000)⟩, ⟨568, true, (18881/50000)⟩, ⟨567, true, (7467/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨457, true, (25501/200000)⟩, ⟨456, true, (59573/250000)⟩, ⟨179, true, (2567/12500)⟩, ⟨169, true, (124263/1000000)⟩, ⟨68, true, (5577/40000)⟩, ⟨689, true, (391593/1000000)⟩, ⟨567, true, (7467/50000)⟩, ⟨147, true, (142861/1000000)⟩, ⟨134, false, (433857/500000)⟩, ⟨256, true, (22083/200000)⟩, ⟨148, true, (20553/62500)⟩, ⟨289, true, (433619/1000000)⟩, ⟨123, true, (325149/1000000)⟩, ⟨18, true, (72947/200000)⟩, ⟨14, true, (349789/1000000)⟩, ⟨39, true, (197097/500000)⟩, ⟨13, true, (150097/500000)⟩, ⟨24, true, (180129/500000)⟩, ⟨278, true, (9221/62500)⟩, ⟨369, true, (187/1000)⟩, ⟨239, true, (106157/500000)⟩, ⟨156, true, (2549/20000)⟩, ⟨168, true, (132331/1000000)⟩, ⟨257, true, (151853/1000000)⟩, ⟨479, true, (24953/200000)⟩, ⟨379, true, (28201/250000)⟩, ⟨259, true, (128273/1000000)⟩, ⟨59, true, (13717/125000)⟩, ⟨38, true, (7607/62500)⟩, ⟨146, true, (163789/1000000)⟩, ⟨359, true, (126323/1000000)⟩, ⟨248, true, (12403/100000)⟩, ⟨234, true, (127709/1000000)⟩, ⟨236, true, (139149/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨246, true, (84801/250000)⟩, ⟨89, true, (704459/1000000)⟩, ⟨267, true, (38301/250000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 39, 40, 41, 43, 45, 46, 51, 53, 60, 63, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [50, 66, 73, 33, 26, 30, 61], ⟨569, true, (102733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [51, 67, 74, 34, 19, 39, 60], ⟨678, true, (104839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [51, 2, 25, 76, 77, 71, 36], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [51, 32, 76, 38, 35, 15], ⟨236, true, (140073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [52, 33, 77, 39, 50, 14], ⟨168, false, (191513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [44, 68, 42, 79, 31, 69, 4], ⟨579, true, (10001/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 6, 73, 76, 2, 41, 15], ⟨267, true, (31077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [52, 7, 74, 77, 73, 36, 28], ⟨167, true, (27641/250000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (27641/250000)⟩, ⟨267, true, (31077/200000)⟩, ⟨579, true, (10001/100000)⟩, ⟨168, false, (191513/500000)⟩, ⟨236, true, (140073/1000000)⟩, ⟨378, true, (24393/200000)⟩, ⟨678, true, (104839/1000000)⟩, ⟨569, true, (102733/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [52, 68, 5, 75, 28, 34, 19], ⟨279, true, (98867/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [53, 69, 6, 76, 28, 8, 14], ⟨679, true, (169293/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [50, 68, 12, 69, 26, 38, 25], ⟨37, true, (91247/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [51, 69, 13, 70, 24, 47], ⟨78, true, (36027/250000)⟩⟩, ⟨.polynomial 57, [89, 10], ⟨58, true, (704689/1000000)⟩⟩, ⟨.polynomial 58, [90, 11], ⟨89, true, (704689/1000000)⟩⟩, ⟨.polynomial 59, [77, 6], ⟨124, true, (355207/500000)⟩⟩, ⟨.polynomial 61, [4, 96, 85], ⟨34, true, (184247/500000)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (184247/500000)⟩, ⟨124, true, (355207/500000)⟩, ⟨89, true, (704689/1000000)⟩, ⟨58, true, (704689/1000000)⟩, ⟨78, true, (36027/250000)⟩, ⟨37, true, (91247/500000)⟩, ⟨679, true, (169293/1000000)⟩, ⟨279, true, (98867/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 0, [98, 96, 17], ⟨45, true, (106073/250000)⟩⟩, ⟨.polynomial 62, [98, 5, 79], ⟨48, true, (82527/250000)⟩⟩, ⟨.polynomial 63, [98, 95, 24], ⟨57, true, (16767/50000)⟩⟩, ⟨.polynomial 64, [98, 23, 41], ⟨18, true, (91189/250000)⟩⟩, ⟨.polynomial 65, [97, 96, 10], ⟨79, true, (355293/1000000)⟩⟩, ⟨.polynomial 66, [17, 94, 87], ⟨123, true, (326073/1000000)⟩⟩, ⟨.polynomial 67, [96, 15, 85], ⟨246, true, (68277/200000)⟩⟩, ⟨.polynomial 87, [97, 14, 47], ⟨249, true, (415499/1000000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (415499/1000000)⟩, ⟨246, true, (68277/200000)⟩, ⟨123, true, (326073/1000000)⟩, ⟨79, true, (355293/1000000)⟩, ⟨18, true, (91189/250000)⟩, ⟨57, true, (16767/50000)⟩, ⟨48, true, (82527/250000)⟩, ⟨45, true, (106073/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [97, 96, 27], ⟨129, true, (310263/1000000)⟩⟩, ⟨.polynomial 88, [43, 16, 83], ⟨289, true, (43827/100000)⟩⟩, ⟨.polynomial 69, [96, 93, 26], ⟨345, true, (62701/200000)⟩⟩, ⟨.polynomial 71, [94, 24, 87], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 72, [25, 53, 86], ⟨389, true, (327769/1000000)⟩⟩, ⟨.polynomial 73, [36, 91, 88], ⟨148, true, (328861/1000000)⟩⟩, ⟨.polynomial 74, [89, 32, 88], ⟨189, true, (1223/3125)⟩⟩, ⟨.polynomial 1, [118, 17, 115, 59, 85], ⟨28, true, (59321/500000)⟩⟩]
def state42 : List Endpoint := [⟨28, true, (59321/500000)⟩, ⟨189, true, (1223/3125)⟩, ⟨148, true, (328861/1000000)⟩, ⟨389, true, (327769/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨345, true, (62701/200000)⟩, ⟨289, true, (43827/100000)⟩, ⟨129, true, (310263/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨28, true, (59321/500000)⟩, ⟨189, true, (1223/3125)⟩, ⟨148, true, (328861/1000000)⟩, ⟨389, true, (327769/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨345, true, (62701/200000)⟩, ⟨289, true, (43827/100000)⟩, ⟨129, true, (310263/1000000)⟩, ⟨249, true, (415499/1000000)⟩, ⟨246, true, (68277/200000)⟩, ⟨123, true, (326073/1000000)⟩, ⟨79, true, (355293/1000000)⟩, ⟨18, true, (91189/250000)⟩, ⟨57, true, (16767/50000)⟩, ⟨48, true, (82527/250000)⟩, ⟨45, true, (106073/250000)⟩, ⟨34, true, (184247/500000)⟩, ⟨124, true, (355207/500000)⟩, ⟨89, true, (704689/1000000)⟩, ⟨58, true, (704689/1000000)⟩, ⟨37, true, (91247/500000)⟩, ⟨279, true, (98867/500000)⟩, ⟨267, true, (31077/200000)⟩, ⟨579, true, (10001/100000)⟩, ⟨168, false, (191513/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨457, true, (25501/200000)⟩, ⟨456, true, (59573/250000)⟩, ⟨169, true, (124263/1000000)⟩, ⟨689, true, (391593/1000000)⟩, ⟨134, false, (433857/500000)⟩, ⟨14, true, (349789/1000000)⟩, ⟨24, true, (180129/500000)⟩, ⟨59, true, (13717/125000)⟩, ⟨248, true, (12403/100000)⟩, ⟨234, true, (127709/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 29, 32, 33, 35, 37, 40, 46, 49, 59, 63, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [16, 77, 80, 79, 50], ⟨36, true, (114279/1000000)⟩⟩, ⟨.polynomial 3, [80, 20, 15, 78, 51], ⟨68, true, (8717/62500)⟩⟩, ⟨.polynomial 89, [37, 72, 12, 11, 47], ⟨236, true, (2207/15625)⟩⟩, ⟨.polynomial 5, [13, 37, 75, 20, 46], ⟨234, true, (2008/15625)⟩⟩, ⟨.polynomial 6, [14, 8, 76, 69, 44], ⟨235, true, (103157/500000)⟩⟩, ⟨.polynomial 7, [36, 76, 83, 22, 59], ⟨147, true, (8931/62500)⟩⟩, ⟨.polynomial 76, [2, 8, 23, 72, 36], ⟨248, true, (62423/500000)⟩⟩, ⟨.polynomial 8, [26, 68, 40, 69, 57], ⟨589, true, (10977/100000)⟩⟩]
def state43 : List Endpoint := [⟨589, true, (10977/100000)⟩, ⟨248, true, (62423/500000)⟩, ⟨147, true, (8931/62500)⟩, ⟨235, true, (103157/500000)⟩, ⟨234, true, (2008/15625)⟩, ⟨236, true, (2207/15625)⟩, ⟨68, true, (8717/62500)⟩, ⟨36, true, (114279/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 9, [13, 66, 73, 69, 47], ⟨359, true, (63269/500000)⟩⟩, ⟨.polynomial 11, [26, 72, 79, 77, 56], ⟨146, true, (81913/500000)⟩⟩, ⟨.polynomial 13, [10, 14, 29, 82, 54], ⟨38, true, (121813/1000000)⟩⟩, ⟨.polynomial 91, [0, 12, 23, 14, 59], ⟨138, true, (38169/200000)⟩⟩, ⟨.polynomial 14, [24, 67, 30, 68, 49], ⟨78, true, (72071/500000)⟩⟩, ⟨.polynomial 15, [88, 5, 31, 71, 50], ⟨59, true, (54887/500000)⟩⟩, ⟨.polynomial 16, [22, 72, 21, 75, 52], ⟨259, true, (1037/8000)⟩⟩, ⟨.polynomial 24, [47, 79, 86, 95, 93, 10, 57], ⟨27, true, (21821/125000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (21821/125000)⟩, ⟨259, true, (1037/8000)⟩, ⟨59, true, (54887/500000)⟩, ⟨78, true, (72071/500000)⟩, ⟨138, true, (38169/200000)⟩, ⟨38, true, (121813/1000000)⟩, ⟨146, true, (81913/500000)⟩, ⟨359, true, (63269/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 80, [8, 36, 34, 80, 2, 41, 65], ⟨379, true, (28233/250000)⟩⟩, ⟨.polynomial 81, [9, 95, 35, 43, 3, 76, 66], ⟨479, true, (125841/1000000)⟩⟩, ⟨.polynomial 82, [30, 41, 19, 31, 93, 75, 66], ⟨157, true, (100637/500000)⟩⟩, ⟨.polynomial 31, [15, 0, 36, 83, 29, 45, 49], ⟨257, true, (19233/125000)⟩⟩, ⟨.polynomial 32, [9, 48, 23, 96, 38, 83, 71], ⟨168, true, (132549/1000000)⟩⟩, ⟨.polynomial 83, [40, 49, 13, 97, 7, 0, 69], ⟨156, true, (128189/1000000)⟩⟩, ⟨.polynomial 92, [94, 50, 25, 92, 28, 85, 46], ⟨239, true, (27021/125000)⟩⟩, ⟨.polynomial 93, [33, 52, 11, 92, 95, 51, 66], ⟨369, true, (94711/500000)⟩⟩]
def state45 : List Endpoint := [⟨369, true, (94711/500000)⟩, ⟨239, true, (27021/125000)⟩, ⟨156, true, (128189/1000000)⟩, ⟨168, true, (132549/1000000)⟩, ⟨257, true, (19233/125000)⟩, ⟨157, true, (100637/500000)⟩, ⟨479, true, (125841/1000000)⟩, ⟨379, true, (28233/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 84, [20, 80, 41, 49, 34, 83, 54], ⟨278, true, (4643/31250)⟩⟩, ⟨.polynomial 35, [9, 103, 96], ⟨24, true, (45071/125000)⟩⟩, ⟨.polynomial 37, [25, 102, 89], ⟨13, true, (300279/1000000)⟩⟩, ⟨.polynomial 97, [26, 100, 3], ⟨39, true, (396701/1000000)⟩⟩, ⟨.polynomial 39, [107, 104, 18], ⟨14, true, (174913/500000)⟩⟩, ⟨.polynomial 40, [107, 16, 88], ⟨48, true, (165071/500000)⟩⟩, ⟨.polynomial 42, [106, 28, 9], ⟨18, true, (365021/1000000)⟩⟩, ⟨.polynomial 44, [28, 101, 94], ⟨123, true, (20453/62500)⟩⟩]
def state46 : List Endpoint := [⟨123, true, (20453/62500)⟩, ⟨18, true, (365021/1000000)⟩, ⟨48, true, (165071/500000)⟩, ⟨14, true, (174913/500000)⟩, ⟨39, true, (396701/1000000)⟩, ⟨13, true, (300279/1000000)⟩, ⟨24, true, (45071/125000)⟩, ⟨278, true, (4643/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [77, 41, 102], ⟨146, false, (43779/100000)⟩⟩, ⟨.polynomial 94, [8, 54, 88], ⟨289, true, (43931/100000)⟩⟩, ⟨.polynomial 50, [59, 17, 89], ⟨389, true, (327897/1000000)⟩⟩, ⟨.polynomial 85, [29, 94, 91], ⟨148, true, (5139/15625)⟩⟩, ⟨.polynomial 51, [17, 93, 92], ⟨158, true, (193637/500000)⟩⟩, ⟨.polynomial 95, [46, 83], ⟨256, true, (889/8000)⟩⟩, ⟨.polynomial 98, [65, 5], ⟨145, true, (27263/200000)⟩⟩, ⟨.polynomial 96, [0], ⟨134, false, (172737/200000)⟩⟩]
def state47 : List Endpoint := [⟨134, false, (172737/200000)⟩, ⟨145, true, (27263/200000)⟩, ⟨256, true, (889/8000)⟩, ⟨158, true, (193637/500000)⟩, ⟨148, true, (5139/15625)⟩, ⟨389, true, (327897/1000000)⟩, ⟨289, true, (43931/100000)⟩, ⟨146, false, (43779/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨134, false, (172737/200000)⟩, ⟨256, true, (889/8000)⟩, ⟨158, true, (193637/500000)⟩, ⟨148, true, (5139/15625)⟩, ⟨389, true, (327897/1000000)⟩, ⟨289, true, (43931/100000)⟩, ⟨123, true, (20453/62500)⟩, ⟨18, true, (365021/1000000)⟩, ⟨48, true, (165071/500000)⟩, ⟨14, true, (174913/500000)⟩, ⟨39, true, (396701/1000000)⟩, ⟨13, true, (300279/1000000)⟩, ⟨24, true, (45071/125000)⟩, ⟨278, true, (4643/31250)⟩, ⟨369, true, (94711/500000)⟩, ⟨239, true, (27021/125000)⟩, ⟨156, true, (128189/1000000)⟩, ⟨168, true, (132549/1000000)⟩, ⟨257, true, (19233/125000)⟩, ⟨479, true, (125841/1000000)⟩, ⟨379, true, (28233/250000)⟩, ⟨27, true, (21821/125000)⟩, ⟨259, true, (1037/8000)⟩, ⟨59, true, (54887/500000)⟩, ⟨78, true, (72071/500000)⟩, ⟨38, true, (121813/1000000)⟩, ⟨146, true, (81913/500000)⟩, ⟨359, true, (63269/500000)⟩, ⟨248, true, (62423/500000)⟩, ⟨234, true, (2008/15625)⟩, ⟨236, true, (2207/15625)⟩, ⟨36, true, (114279/1000000)⟩, ⟨189, true, (1223/3125)⟩, ⟨358, true, (61593/200000)⟩, ⟨246, true, (68277/200000)⟩, ⟨79, true, (355293/1000000)⟩, ⟨57, true, (16767/50000)⟩, ⟨45, true, (106073/250000)⟩, ⟨124, true, (355207/500000)⟩, ⟨89, true, (704689/1000000)⟩, ⟨58, true, (704689/1000000)⟩, ⟨267, true, (31077/200000)⟩, ⟨378, true, (24393/200000)⟩, ⟨456, true, (59573/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 36, 37, 39, 41, 44, 49, 51, 53, 55, 57, 58, 59, 62, 65, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [62, 79, 86, 21, 9, 38], ⟨147, true, (142901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [63, 80, 87, 22, 24, 23, 70], ⟨579, true, (100197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 79, 83, 92, 38, 20, 0], ⟨567, true, (149999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [63, 74, 87, 34, 43, 36, 5], ⟨568, true, (75617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 75, 88, 35, 43, 8, 36], ⟨689, true, (196213/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 48, 90, 92, 13, 45], ⟨68, true, (139477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 2, 0, 91, 89, 72, 38], ⟨169, true, (62333/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [64, 72, 31, 43, 90, 73, 39], ⟨179, true, (103591/500000)⟩⟩]
def state48 : List Endpoint := [⟨179, true, (103591/500000)⟩, ⟨169, true, (62333/500000)⟩, ⟨68, true, (139477/1000000)⟩, ⟨689, true, (196213/500000)⟩, ⟨568, true, (75617/200000)⟩, ⟨567, true, (149999/1000000)⟩, ⟨579, true, (100197/1000000)⟩, ⟨147, true, (142901/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 3, 89, 2, 45, 78, 77], ⟨456, true, (30171/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 72, 44, 33, 46, 79, 78], ⟨457, true, (128161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 81, 88, 40, 32, 37, 76], ⟨569, true, (20591/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 82, 89, 41, 24, 53, 75], ⟨678, true, (20999/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [66, 2, 30, 91, 92, 86, 45], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [66, 39, 91, 47, 42, 19], ⟨236, true, (141793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [67, 40, 92, 48, 65, 17], ⟨168, false, (95237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [59, 83, 56, 94, 37, 84, 4], ⟨579, true, (3133/31250)⟩⟩]
def state49 : List Endpoint := [⟨579, true, (3133/31250)⟩, ⟨168, false, (95237/250000)⟩, ⟨236, true, (141793/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨678, true, (20999/200000)⟩, ⟨569, true, (20591/200000)⟩, ⟨457, true, (128161/1000000)⟩, ⟨456, true, (30171/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 6, 88, 91, 2, 50, 17], ⟨267, true, (2447/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [67, 7, 89, 92, 88, 43, 33], ⟨167, true, (110693/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [67, 83, 5, 90, 33, 40, 23], ⟨279, true, (100153/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [68, 84, 6, 91, 33, 8, 14], ⟨679, true, (5313/31250)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [65, 83, 12, 84, 31, 45, 30], ⟨37, true, (182917/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [66, 84, 13, 85, 28, 60], ⟨78, true, (72089/500000)⟩⟩, ⟨.polynomial 57, [104, 10], ⟨58, true, (140969/200000)⟩⟩, ⟨.polynomial 58, [105, 11], ⟨89, true, (140969/200000)⟩⟩]
def state50 : List Endpoint := [⟨89, true, (140969/200000)⟩, ⟨58, true, (140969/200000)⟩, ⟨78, true, (72089/500000)⟩, ⟨37, true, (182917/1000000)⟩, ⟨679, true, (5313/31250)⟩, ⟨279, true, (100153/500000)⟩, ⟨167, true, (110693/1000000)⟩, ⟨267, true, (2447/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨89, true, (140969/200000)⟩, ⟨58, true, (140969/200000)⟩, ⟨78, true, (72089/500000)⟩, ⟨37, true, (182917/1000000)⟩, ⟨679, true, (5313/31250)⟩, ⟨279, true, (100153/500000)⟩, ⟨167, true, (110693/1000000)⟩, ⟨267, true, (2447/15625)⟩, ⟨579, true, (3133/31250)⟩, ⟨168, false, (95237/250000)⟩, ⟨236, true, (141793/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨457, true, (128161/1000000)⟩, ⟨456, true, (30171/125000)⟩, ⟨179, true, (103591/500000)⟩, ⟨169, true, (62333/500000)⟩, ⟨68, true, (139477/1000000)⟩, ⟨689, true, (196213/500000)⟩, ⟨567, true, (149999/1000000)⟩, ⟨147, true, (142901/1000000)⟩, ⟨134, false, (172737/200000)⟩, ⟨14, true, (174913/500000)⟩, ⟨24, true, (45071/125000)⟩, ⟨278, true, (4643/31250)⟩, ⟨168, true, (132549/1000000)⟩, ⟨479, true, (125841/1000000)⟩, ⟨379, true, (28233/250000)⟩, ⟨59, true, (54887/500000)⟩, ⟨38, true, (121813/1000000)⟩, ⟨248, true, (62423/500000)⟩, ⟨234, true, (2008/15625)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 23, 24, 33, 36, 37, 41, 43, 44, 47, 49, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [55, 6], ⟨124, true, (710543/1000000)⟩⟩, ⟨.polynomial 61, [4, 74, 63], ⟨34, true, (368917/1000000)⟩⟩, ⟨.polynomial 0, [76, 74, 15], ⟨45, true, (53421/125000)⟩⟩, ⟨.polynomial 62, [76, 5, 57], ⟨48, true, (165089/500000)⟩⟩, ⟨.polynomial 63, [76, 73, 22], ⟨57, true, (335999/1000000)⟩⟩, ⟨.polynomial 64, [76, 21, 29], ⟨18, true, (182513/500000)⟩⟩, ⟨.polynomial 65, [75, 74, 10], ⟨79, true, (22251/62500)⟩⟩, ⟨.polynomial 66, [17, 72, 65], ⟨123, true, (327793/1000000)⟩⟩]
def state51 : List Endpoint := [⟨123, true, (327793/1000000)⟩, ⟨79, true, (22251/62500)⟩, ⟨18, true, (182513/500000)⟩, ⟨57, true, (335999/1000000)⟩, ⟨48, true, (165089/500000)⟩, ⟨45, true, (53421/125000)⟩, ⟨34, true, (368917/1000000)⟩, ⟨124, true, (710543/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 67, [74, 15, 63], ⟨246, true, (21413/62500)⟩⟩, ⟨.polynomial 87, [75, 14, 34], ⟨249, true, (419147/1000000)⟩⟩, ⟨.polynomial 68, [75, 74, 25], ⟨129, true, (155333/500000)⟩⟩, ⟨.polynomial 88, [34, 16, 61], ⟨289, true, (220941/500000)⟩⟩, ⟨.polynomial 69, [74, 71, 24], ⟨345, true, (314161/1000000)⟩⟩, ⟨.polynomial 71, [72, 24, 65], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 72, [25, 40, 64], ⟨389, true, (65581/200000)⟩⟩, ⟨.polynomial 73, [34, 69, 66], ⟨148, true, (328901/1000000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (328901/1000000)⟩, ⟨389, true, (65581/200000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨345, true, (314161/1000000)⟩, ⟨289, true, (220941/500000)⟩, ⟨129, true, (155333/500000)⟩, ⟨249, true, (419147/1000000)⟩, ⟨246, true, (21413/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 74, [67, 30, 66], ⟨189, true, (196591/500000)⟩⟩, ⟨.polynomial 1, [96, 17, 93, 45, 63], ⟨28, true, (118693/1000000)⟩⟩, ⟨.polynomial 2, [16, 90, 93, 92, 63], ⟨36, true, (3573/31250)⟩⟩, ⟨.polynomial 3, [93, 20, 15, 91, 64], ⟨68, true, (139503/1000000)⟩⟩, ⟨.polynomial 89, [50, 85, 12, 11, 60], ⟨236, true, (71233/500000)⟩⟩, ⟨.polynomial 5, [13, 50, 88, 20, 59], ⟨234, true, (129107/1000000)⟩⟩, ⟨.polynomial 6, [14, 8, 89, 82, 57], ⟨235, true, (20709/100000)⟩⟩, ⟨.polynomial 7, [44, 89, 96, 22, 72], ⟨147, true, (142919/1000000)⟩⟩]
def state53 : List Endpoint := [⟨147, true, (142919/1000000)⟩, ⟨235, true, (20709/100000)⟩, ⟨234, true, (129107/1000000)⟩, ⟨236, true, (71233/500000)⟩, ⟨68, true, (139503/1000000)⟩, ⟨36, true, (3573/31250)⟩, ⟨28, true, (118693/1000000)⟩, ⟨189, true, (196591/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 76, [2, 8, 23, 85, 44], ⟨248, true, (5027/40000)⟩⟩, ⟨.polynomial 8, [26, 81, 52, 82, 70], ⟨589, true, (27449/250000)⟩⟩, ⟨.polynomial 9, [13, 79, 86, 82, 60], ⟨359, true, (15831/125000)⟩⟩, ⟨.polynomial 11, [26, 85, 92, 90, 69], ⟨146, true, (32769/200000)⟩⟩, ⟨.polynomial 13, [10, 14, 29, 95, 67], ⟨38, true, (2437/20000)⟩⟩, ⟨.polynomial 91, [0, 12, 23, 14, 72], ⟨138, true, (191273/1000000)⟩⟩, ⟨.polynomial 14, [24, 80, 30, 81, 62], ⟨78, true, (721/5000)⟩⟩, ⟨.polynomial 15, [101, 5, 31, 84, 63], ⟨59, true, (109799/1000000)⟩⟩]
def state54 : List Endpoint := [⟨59, true, (109799/1000000)⟩, ⟨78, true, (721/5000)⟩, ⟨138, true, (191273/1000000)⟩, ⟨38, true, (2437/20000)⟩, ⟨146, true, (32769/200000)⟩, ⟨359, true, (15831/125000)⟩, ⟨589, true, (27449/250000)⟩, ⟨248, true, (5027/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 16, [22, 85, 21, 88, 65], ⟨259, true, (130349/1000000)⟩⟩, ⟨.polynomial 24, [55, 92, 99, 108, 106, 10, 70], ⟨27, true, (174749/1000000)⟩⟩, ⟨.polynomial 80, [8, 37, 34, 93, 2, 45, 78], ⟨379, true, (113011/1000000)⟩⟩, ⟨.polynomial 81, [9, 108, 35, 47, 3, 89, 79], ⟨479, true, (126397/1000000)⟩⟩, ⟨.polynomial 82, [30, 44, 19, 31, 106, 88, 79], ⟨157, true, (253/1250)⟩⟩, ⟨.polynomial 31, [15, 0, 36, 96, 29, 49, 57], ⟨257, true, (77703/500000)⟩⟩, ⟨.polynomial 32, [9, 53, 23, 109, 38, 96, 84], ⟨168, true, (26529/200000)⟩⟩, ⟨.polynomial 83, [40, 54, 13, 110, 7, 0, 82], ⟨156, true, (64277/500000)⟩⟩]
def state55 : List Endpoint := [⟨156, true, (64277/500000)⟩, ⟨168, true, (26529/200000)⟩, ⟨257, true, (77703/500000)⟩, ⟨157, true, (253/1250)⟩, ⟨479, true, (126397/1000000)⟩, ⟨379, true, (113011/1000000)⟩, ⟨27, true, (174749/1000000)⟩, ⟨259, true, (130349/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 92, [107, 55, 25, 105, 28, 98, 49], ⟨239, true, (5459/25000)⟩⟩, ⟨.polynomial 93, [33, 58, 11, 105, 108, 56, 79], ⟨369, true, (190657/1000000)⟩⟩, ⟨.polynomial 84, [20, 93, 41, 53, 34, 96, 62], ⟨278, true, (149543/1000000)⟩⟩, ⟨.polynomial 35, [9, 116, 109], ⟨24, true, (360749/1000000)⟩⟩, ⟨.polynomial 37, [25, 115, 102], ⟨13, true, (18771/62500)⟩⟩, ⟨.polynomial 97, [26, 113, 3], ⟨39, true, (397993/1000000)⟩⟩, ⟨.polynomial 39, [120, 117, 18], ⟨14, true, (69969/200000)⟩⟩, ⟨.polynomial 40, [120, 16, 101], ⟨48, true, (1651/5000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (1651/5000)⟩, ⟨14, true, (69969/200000)⟩, ⟨39, true, (397993/1000000)⟩, ⟨13, true, (18771/62500)⟩, ⟨24, true, (360749/1000000)⟩, ⟨278, true, (149543/1000000)⟩, ⟨369, true, (190657/1000000)⟩, ⟨239, true, (5459/25000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨48, true, (1651/5000)⟩, ⟨14, true, (69969/200000)⟩, ⟨39, true, (397993/1000000)⟩, ⟨13, true, (18771/62500)⟩, ⟨24, true, (360749/1000000)⟩, ⟨278, true, (149543/1000000)⟩, ⟨369, true, (190657/1000000)⟩, ⟨239, true, (5459/25000)⟩, ⟨156, true, (64277/500000)⟩, ⟨168, true, (26529/200000)⟩, ⟨257, true, (77703/500000)⟩, ⟨157, true, (253/1250)⟩, ⟨479, true, (126397/1000000)⟩, ⟨379, true, (113011/1000000)⟩, ⟨27, true, (174749/1000000)⟩, ⟨259, true, (130349/1000000)⟩, ⟨59, true, (109799/1000000)⟩, ⟨78, true, (721/5000)⟩, ⟨38, true, (2437/20000)⟩, ⟨146, true, (32769/200000)⟩, ⟨359, true, (15831/125000)⟩, ⟨248, true, (5027/40000)⟩, ⟨147, true, (142919/1000000)⟩, ⟨234, true, (129107/1000000)⟩, ⟨236, true, (71233/500000)⟩, ⟨68, true, (139503/1000000)⟩, ⟨36, true, (3573/31250)⟩, ⟨189, true, (196591/500000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨246, true, (21413/62500)⟩, ⟨79, true, (22251/62500)⟩, ⟨57, true, (335999/1000000)⟩, ⟨45, true, (53421/125000)⟩, ⟨124, true, (710543/1000000)⟩, ⟨89, true, (140969/200000)⟩, ⟨58, true, (140969/200000)⟩, ⟨279, true, (100153/500000)⟩, ⟨267, true, (2447/15625)⟩, ⟨378, true, (121973/1000000)⟩, ⟨456, true, (30171/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 29, 31, 34, 39, 41, 43, 45, 47, 48, 49, 53, 55, 59, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 42, [80, 25, 9], ⟨18, true, (91287/250000)⟩⟩, ⟨.polynomial 44, [25, 75, 68], ⟨123, true, (164233/500000)⟩⟩, ⟨.polynomial 45, [51, 31, 76], ⟨146, false, (436567/1000000)⟩⟩, ⟨.polynomial 94, [8, 39, 62], ⟨289, true, (442849/1000000)⟩⟩, ⟨.polynomial 50, [42, 17, 63], ⟨389, true, (20499/62500)⟩⟩, ⟨.polynomial 85, [27, 68, 65], ⟨148, true, (328919/1000000)⟩⟩, ⟨.polynomial 51, [17, 67, 66], ⟨158, true, (971/2500)⟩⟩, ⟨.polynomial 95, [36, 57], ⟨256, true, (111523/1000000)⟩⟩]
def state57 : List Endpoint := [⟨256, true, (111523/1000000)⟩, ⟨158, true, (971/2500)⟩, ⟨148, true, (328919/1000000)⟩, ⟨389, true, (20499/62500)⟩, ⟨289, true, (442849/1000000)⟩, ⟨146, false, (436567/1000000)⟩, ⟨123, true, (164233/500000)⟩, ⟨18, true, (91287/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 98, [47, 5], ⟨145, true, (138363/1000000)⟩⟩, ⟨.polynomial 96, [0], ⟨134, false, (861637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 85, 92, 24, 11, 43], ⟨147, true, (142921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [69, 86, 93, 25, 27, 26, 76], ⟨579, true, (50149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 85, 89, 98, 43, 22, 0], ⟨567, true, (30089/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 80, 93, 39, 48, 41, 6], ⟨568, true, (94579/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 81, 94, 40, 48, 9, 41], ⟨689, true, (392831/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [69, 54, 96, 98, 15, 50], ⟨68, true, (69753/500000)⟩⟩]
def state58 : List Endpoint := [⟨68, true, (69753/500000)⟩, ⟨689, true, (392831/1000000)⟩, ⟨568, true, (94579/250000)⟩, ⟨567, true, (30089/200000)⟩, ⟨579, true, (50149/500000)⟩, ⟨147, true, (142921/1000000)⟩, ⟨134, false, (861637/1000000)⟩, ⟨145, true, (138363/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 2, 0, 97, 95, 78, 43], ⟨169, true, (124859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 78, 34, 48, 96, 79, 44], ⟨179, true, (41621/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 3, 95, 2, 50, 84, 83], ⟨456, true, (2429/10000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 78, 49, 36, 51, 85, 84], ⟨457, true, (128487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 87, 94, 44, 35, 40, 82], ⟨569, true, (103073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 88, 95, 45, 26, 59, 81], ⟨678, true, (52567/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [72, 2, 32, 97, 98, 92, 50], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [72, 42, 97, 52, 46, 21], ⟨236, true, (71397/500000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (71397/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨678, true, (52567/500000)⟩, ⟨569, true, (103073/1000000)⟩, ⟨457, true, (128487/1000000)⟩, ⟨456, true, (2429/10000)⟩, ⟨179, true, (41621/200000)⟩, ⟨169, true, (124859/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [73, 43, 98, 53, 71, 18], ⟨168, false, (379783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [65, 89, 62, 100, 40, 90, 4], ⟨579, true, (100387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [72, 6, 94, 97, 2, 55, 18], ⟨267, true, (1573/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [73, 7, 95, 98, 94, 46, 35], ⟨167, true, (110757/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [73, 89, 5, 96, 35, 43, 24], ⟨279, true, (100897/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [74, 90, 6, 97, 35, 8, 14], ⟨679, true, (34077/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [71, 89, 12, 90, 33, 48, 32], ⟨37, true, (91563/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [72, 90, 13, 91, 30, 65], ⟨78, true, (18027/125000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (18027/125000)⟩, ⟨37, true, (91563/500000)⟩, ⟨679, true, (34077/200000)⟩, ⟨279, true, (100897/500000)⟩, ⟨167, true, (110757/1000000)⟩, ⟨267, true, (1573/10000)⟩, ⟨579, true, (100387/1000000)⟩, ⟨168, false, (379783/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨78, true, (18027/125000)⟩, ⟨37, true, (91563/500000)⟩, ⟨679, true, (34077/200000)⟩, ⟨279, true, (100897/500000)⟩, ⟨167, true, (110757/1000000)⟩, ⟨267, true, (1573/10000)⟩, ⟨579, true, (100387/1000000)⟩, ⟨168, false, (379783/1000000)⟩, ⟨236, true, (71397/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨678, true, (52567/500000)⟩, ⟨457, true, (128487/1000000)⟩, ⟨456, true, (2429/10000)⟩, ⟨179, true, (41621/200000)⟩, ⟨169, true, (124859/1000000)⟩, ⟨68, true, (69753/500000)⟩, ⟨689, true, (392831/1000000)⟩, ⟨567, true, (30089/200000)⟩, ⟨147, true, (142921/1000000)⟩, ⟨134, false, (861637/1000000)⟩, ⟨24, true, (360749/1000000)⟩, ⟨278, true, (149543/1000000)⟩, ⟨168, true, (26529/200000)⟩, ⟨479, true, (126397/1000000)⟩, ⟨379, true, (113011/1000000)⟩, ⟨59, true, (109799/1000000)⟩, ⟨38, true, (2437/20000)⟩, ⟨248, true, (5027/40000)⟩, ⟨234, true, (129107/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨138, false, (34315735997/50000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 36, 37, 41, 44, 45, 48, 50, 53, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 57, [67, 10], ⟨58, true, (88123/125000)⟩⟩, ⟨.polynomial 58, [68, 11], ⟨89, true, (88123/125000)⟩⟩, ⟨.polynomial 59, [55, 6], ⟨124, true, (710607/1000000)⟩⟩, ⟨.polynomial 61, [4, 74, 63], ⟨34, true, (184563/500000)⟩⟩, ⟨.polynomial 0, [76, 74, 16], ⟨45, true, (4289/10000)⟩⟩, ⟨.polynomial 62, [76, 5, 57], ⟨48, true, (41277/125000)⟩⟩, ⟨.polynomial 63, [76, 73, 23], ⟨57, true, (67289/200000)⟩⟩, ⟨.polynomial 64, [76, 22, 29], ⟨18, true, (365151/1000000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (365151/1000000)⟩, ⟨57, true, (67289/200000)⟩, ⟨48, true, (41277/125000)⟩, ⟨45, true, (4289/10000)⟩, ⟨34, true, (184563/500000)⟩, ⟨124, true, (710607/1000000)⟩, ⟨89, true, (88123/125000)⟩, ⟨58, true, (88123/125000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [75, 74, 10], ⟨79, true, (71277/200000)⟩⟩, ⟨.polynomial 66, [17, 72, 65], ⟨123, true, (164397/500000)⟩⟩, ⟨.polynomial 67, [74, 15, 63], ⟨246, true, (3433/10000)⟩⟩, ⟨.polynomial 87, [75, 14, 34], ⟨249, true, (421191/1000000)⟩⟩, ⟨.polynomial 68, [75, 74, 26], ⟨129, true, (310859/1000000)⟩⟩, ⟨.polynomial 88, [34, 16, 61], ⟨289, true, (444337/1000000)⟩⟩, ⟨.polynomial 69, [74, 71, 25], ⟨345, true, (314487/1000000)⟩⟩, ⟨.polynomial 71, [72, 24, 65], ⟨358, true, (153987/500000)⟩⟩]
def state62 : List Endpoint := [⟨358, true, (153987/500000)⟩, ⟨345, true, (314487/1000000)⟩, ⟨289, true, (444337/1000000)⟩, ⟨129, true, (310859/1000000)⟩, ⟨249, true, (421191/1000000)⟩, ⟨246, true, (3433/10000)⟩, ⟨123, true, (164397/500000)⟩, ⟨79, true, (71277/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 72, [25, 40, 64], ⟨389, true, (65597/200000)⟩⟩, ⟨.polynomial 73, [35, 69, 66], ⟨148, true, (328921/1000000)⟩⟩, ⟨.polynomial 74, [67, 31, 66], ⟨189, true, (78821/200000)⟩⟩, ⟨.polynomial 1, [96, 17, 93, 45, 63], ⟨28, true, (118721/1000000)⟩⟩, ⟨.polynomial 2, [16, 90, 93, 92, 63], ⟨36, true, (22873/200000)⟩⟩, ⟨.polynomial 3, [93, 20, 15, 91, 64], ⟨68, true, (69763/500000)⟩⟩, ⟨.polynomial 89, [50, 85, 12, 11, 60], ⟨236, true, (8949/62500)⟩⟩, ⟨.polynomial 5, [13, 50, 88, 20, 59], ⟨234, true, (64797/500000)⟩⟩]
def state63 : List Endpoint := [⟨234, true, (64797/500000)⟩, ⟨236, true, (8949/62500)⟩, ⟨68, true, (69763/500000)⟩, ⟨36, true, (22873/200000)⟩, ⟨28, true, (118721/1000000)⟩, ⟨189, true, (78821/200000)⟩, ⟨148, true, (328921/1000000)⟩, ⟨389, true, (65597/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 6, [14, 8, 89, 82, 57], ⟨235, true, (207539/1000000)⟩⟩, ⟨.polynomial 76, [1, 7, 22, 84, 44], ⟨248, true, (126169/1000000)⟩⟩, ⟨.polynomial 8, [25, 80, 51, 81, 69], ⟨589, true, (54909/500000)⟩⟩, ⟨.polynomial 9, [12, 78, 85, 81, 59], ⟨359, true, (63351/500000)⟩⟩, ⟨.polynomial 11, [25, 84, 91, 89, 68], ⟨146, true, (81927/500000)⟩⟩, ⟨.polynomial 13, [9, 13, 28, 94, 66], ⟨38, true, (30469/250000)⟩⟩, ⟨.polynomial 91, [0, 11, 22, 13, 71], ⟨138, true, (191493/1000000)⟩⟩, ⟨.polynomial 14, [23, 79, 29, 80, 61], ⟨78, true, (28847/200000)⟩⟩]
def state64 : List Endpoint := [⟨78, true, (28847/200000)⟩, ⟨138, true, (191493/1000000)⟩, ⟨38, true, (30469/250000)⟩, ⟨146, true, (81927/500000)⟩, ⟨359, true, (63351/500000)⟩, ⟨589, true, (54909/500000)⟩, ⟨248, true, (126169/1000000)⟩, ⟨235, true, (207539/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 15, [100, 5, 30, 83, 62], ⟨59, true, (109821/1000000)⟩⟩, ⟨.polynomial 16, [21, 84, 20, 87, 64], ⟨259, true, (32687/250000)⟩⟩, ⟨.polynomial 24, [54, 91, 98, 107, 105, 9, 69], ⟨27, true, (87427/500000)⟩⟩, ⟨.polynomial 80, [8, 36, 33, 92, 2, 44, 77], ⟨379, true, (5653/50000)⟩⟩, ⟨.polynomial 81, [9, 107, 34, 47, 3, 88, 78], ⟨479, true, (31671/250000)⟩⟩, ⟨.polynomial 82, [29, 43, 18, 30, 105, 87, 78], ⟨157, true, (12689/62500)⟩⟩, ⟨.polynomial 31, [14, 0, 35, 95, 28, 49, 57], ⟨257, true, (19533/125000)⟩⟩, ⟨.polynomial 32, [9, 53, 22, 108, 37, 95, 83], ⟨168, true, (132701/1000000)⟩⟩]
def state65 : List Endpoint := [⟨168, true, (132701/1000000)⟩, ⟨257, true, (19533/125000)⟩, ⟨157, true, (12689/62500)⟩, ⟨479, true, (31671/250000)⟩, ⟨379, true, (5653/50000)⟩, ⟨27, true, (87427/500000)⟩, ⟨259, true, (32687/250000)⟩, ⟨59, true, (109821/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 83, [39, 54, 13, 109, 7, 0, 81], ⟨156, true, (128741/1000000)⟩⟩, ⟨.polynomial 92, [106, 55, 24, 104, 27, 97, 48], ⟨239, true, (109849/500000)⟩⟩, ⟨.polynomial 93, [32, 58, 11, 104, 107, 56, 78], ⟨369, true, (95669/500000)⟩⟩, ⟨.polynomial 84, [19, 92, 40, 52, 33, 95, 62], ⟨278, true, (150069/1000000)⟩⟩, ⟨.polynomial 37, [23, 113, 100], ⟨13, true, (60073/200000)⟩⟩, ⟨.polynomial 97, [24, 111, 2], ⟨39, true, (398703/1000000)⟩⟩, ⟨.polynomial 39, [118, 115, 17], ⟨14, true, (174927/500000)⟩⟩, ⟨.polynomial 40, [118, 15, 99], ⟨48, true, (66047/200000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (66047/200000)⟩, ⟨14, true, (174927/500000)⟩, ⟨39, true, (398703/1000000)⟩, ⟨13, true, (60073/200000)⟩, ⟨278, true, (150069/1000000)⟩, ⟨369, true, (95669/500000)⟩, ⟨239, true, (109849/500000)⟩, ⟨156, true, (128741/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨48, true, (66047/200000)⟩, ⟨14, true, (174927/500000)⟩, ⟨39, true, (398703/1000000)⟩, ⟨13, true, (60073/200000)⟩, ⟨278, true, (150069/1000000)⟩, ⟨369, true, (95669/500000)⟩, ⟨239, true, (109849/500000)⟩, ⟨156, true, (128741/1000000)⟩, ⟨168, true, (132701/1000000)⟩, ⟨257, true, (19533/125000)⟩, ⟨157, true, (12689/62500)⟩, ⟨479, true, (31671/250000)⟩, ⟨379, true, (5653/50000)⟩, ⟨27, true, (87427/500000)⟩, ⟨259, true, (32687/250000)⟩, ⟨59, true, (109821/1000000)⟩, ⟨78, true, (28847/200000)⟩, ⟨38, true, (30469/250000)⟩, ⟨146, true, (81927/500000)⟩, ⟨359, true, (63351/500000)⟩, ⟨248, true, (126169/1000000)⟩, ⟨234, true, (64797/500000)⟩, ⟨236, true, (8949/62500)⟩, ⟨68, true, (69763/500000)⟩, ⟨36, true, (22873/200000)⟩, ⟨189, true, (78821/200000)⟩, ⟨358, true, (153987/500000)⟩, ⟨246, true, (3433/10000)⟩, ⟨79, true, (71277/200000)⟩, ⟨57, true, (67289/200000)⟩, ⟨45, true, (4289/10000)⟩, ⟨124, true, (710607/1000000)⟩, ⟨89, true, (88123/125000)⟩, ⟨58, true, (88123/125000)⟩, ⟨279, true, (100897/500000)⟩, ⟨267, true, (1573/10000)⟩, ⟨579, true, (100387/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨456, true, (2429/10000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 29, 32, 37, 39, 41, 43, 45, 46, 47, 51, 53, 54, 57, 60, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 42, [78, 23, 8], ⟨18, true, (365227/1000000)⟩⟩, ⟨.polynomial 44, [23, 73, 66], ⟨123, true, (10287/31250)⟩⟩, ⟨.polynomial 45, [49, 29, 74], ⟨146, false, (3487/8000)⟩⟩, ⟨.polynomial 94, [7, 37, 60], ⟨289, true, (444863/1000000)⟩⟩, ⟨.polynomial 50, [41, 16, 61], ⟨389, true, (164017/500000)⟩⟩, ⟨.polynomial 51, [15, 64, 63], ⟨158, true, (12157/31250)⟩⟩, ⟨.polynomial 95, [33, 54], ⟨256, true, (27937/250000)⟩⟩, ⟨.polynomial 98, [45, 4], ⟨145, true, (69703/500000)⟩⟩]
def state67 : List Endpoint := [⟨145, true, (69703/500000)⟩, ⟨256, true, (27937/250000)⟩, ⟨158, true, (12157/31250)⟩, ⟨389, true, (164017/500000)⟩, ⟨289, true, (444863/1000000)⟩, ⟨146, false, (3487/8000)⟩, ⟨123, true, (10287/31250)⟩, ⟨18, true, (365227/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 96, [0], ⟨134, false, (430297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [65, 82, 89, 22, 10, 40], ⟨147, true, (142931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 81, 85, 94, 39, 19, 46], ⟨567, true, (18841/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 76, 89, 35, 44, 37, 5], ⟨568, true, (23653/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 77, 90, 36, 44, 7, 37], ⟨689, true, (49131/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 51, 92, 94, 13, 46], ⟨68, true, (139529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 2, 0, 93, 91, 74, 39], ⟨169, true, (124957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 74, 31, 44, 92, 75, 40], ⟨179, true, (52153/250000)⟩⟩]
def state68 : List Endpoint := [⟨179, true, (52153/250000)⟩, ⟨169, true, (124957/1000000)⟩, ⟨68, true, (139529/1000000)⟩, ⟨689, true, (49131/125000)⟩, ⟨568, true, (23653/62500)⟩, ⟨567, true, (18841/125000)⟩, ⟨147, true, (142931/1000000)⟩, ⟨134, false, (430297/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 3, 91, 2, 46, 80, 79], ⟨456, true, (24367/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 74, 45, 33, 47, 81, 80], ⟨457, true, (2573/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 83, 90, 40, 32, 37, 78], ⟨569, true, (51569/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 84, 91, 41, 23, 56, 77], ⟨678, true, (13151/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [67, 38, 92, 47, 41, 18], ⟨236, true, (143389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [60, 83, 56, 94, 35, 84, 2], ⟨579, true, (100459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 4, 88, 91, 1, 49, 15], ⟨267, true, (78849/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [67, 5, 89, 92, 88, 41, 30], ⟨167, true, (11079/100000)⟩⟩]
def state69 : List Endpoint := [⟨167, true, (11079/100000)⟩, ⟨267, true, (78849/500000)⟩, ⟨579, true, (100459/1000000)⟩, ⟨236, true, (143389/1000000)⟩, ⟨678, true, (13151/125000)⟩, ⟨569, true, (51569/500000)⟩, ⟨457, true, (2573/20000)⟩, ⟨456, true, (24367/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [67, 83, 61, 90, 30, 38, 20], ⟨279, true, (202649/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [68, 84, 62, 91, 30, 6, 12], ⟨679, true, (170587/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [66, 83, 10, 84, 29, 43, 28], ⟨37, true, (45811/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [67, 84, 11, 85, 26, 59], ⟨78, true, (28849/200000)⟩⟩, ⟨.polynomial 57, [104, 8], ⟨58, true, (352529/500000)⟩⟩, ⟨.polynomial 58, [105, 9], ⟨89, true, (352529/500000)⟩⟩, ⟨.polynomial 59, [92, 6], ⟨124, true, (8883/12500)⟩⟩, ⟨.polynomial 61, [4, 111, 100], ⟨34, true, (92311/250000)⟩⟩]
def state70 : List Endpoint := [⟨34, true, (92311/250000)⟩, ⟨124, true, (8883/12500)⟩, ⟨89, true, (352529/500000)⟩, ⟨58, true, (352529/500000)⟩, ⟨78, true, (28849/200000)⟩, ⟨37, true, (45811/250000)⟩, ⟨679, true, (170587/1000000)⟩, ⟨279, true, (202649/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨34, true, (92311/250000)⟩, ⟨124, true, (8883/12500)⟩, ⟨89, true, (352529/500000)⟩, ⟨58, true, (352529/500000)⟩, ⟨78, true, (28849/200000)⟩, ⟨37, true, (45811/250000)⟩, ⟨679, true, (170587/1000000)⟩, ⟨279, true, (202649/1000000)⟩, ⟨267, true, (78849/500000)⟩, ⟨579, true, (100459/1000000)⟩, ⟨236, true, (143389/1000000)⟩, ⟨457, true, (2573/20000)⟩, ⟨456, true, (24367/100000)⟩, ⟨179, true, (52153/250000)⟩, ⟨169, true, (124957/1000000)⟩, ⟨68, true, (139529/1000000)⟩, ⟨689, true, (49131/125000)⟩, ⟨567, true, (18841/125000)⟩, ⟨147, true, (142931/1000000)⟩, ⟨134, false, (430297/500000)⟩, ⟨389, true, (164017/500000)⟩, ⟨14, true, (174927/500000)⟩, ⟨168, true, (132701/1000000)⟩, ⟨479, true, (31671/250000)⟩, ⟨59, true, (109821/1000000)⟩, ⟨38, true, (30469/250000)⟩, ⟨248, true, (126169/1000000)⟩, ⟨234, true, (64797/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (14319212669/27500000000)⟩, ⟨145, false, (277913853131/500000000000)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (3542168393/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 33, 40, 43, 47, 49, 52, 53, 58, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 0, [72, 70, 12], ⟨45, true, (42967/100000)⟩⟩, ⟨.polynomial 62, [72, 5, 53], ⟨48, true, (66049/200000)⟩⟩, ⟨.polynomial 63, [72, 69, 19], ⟨57, true, (42091/125000)⟩⟩, ⟨.polynomial 64, [72, 18, 25], ⟨18, true, (36523/100000)⟩⟩, ⟨.polynomial 65, [71, 70, 10], ⟨79, true, (356587/1000000)⟩⟩, ⟨.polynomial 66, [15, 68, 61], ⟨123, true, (329389/1000000)⟩⟩, ⟨.polynomial 67, [70, 14, 59], ⟨246, true, (171849/500000)⟩⟩, ⟨.polynomial 87, [71, 14, 30], ⟨249, true, (422333/1000000)⟩⟩]
def state71 : List Endpoint := [⟨249, true, (422333/1000000)⟩, ⟨246, true, (171849/500000)⟩, ⟨123, true, (329389/1000000)⟩, ⟨79, true, (356587/1000000)⟩, ⟨18, true, (36523/100000)⟩, ⟨57, true, (42091/125000)⟩, ⟨48, true, (66049/200000)⟩, ⟨45, true, (42967/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 68, [71, 70, 22], ⟨129, true, (310957/1000000)⟩⟩, ⟨.polynomial 69, [69, 66, 20], ⟨345, true, (6293/20000)⟩⟩, ⟨.polynomial 73, [28, 62, 59], ⟨148, true, (328931/1000000)⟩⟩, ⟨.polynomial 74, [60, 24, 59], ⟨189, true, (98653/250000)⟩⟩, ⟨.polynomial 1, [89, 14, 86, 37, 56], ⟨28, true, (59369/500000)⟩⟩, ⟨.polynomial 2, [13, 83, 86, 85, 56], ⟨36, true, (5719/50000)⟩⟩, ⟨.polynomial 3, [86, 17, 12, 84, 57], ⟨68, true, (6977/50000)⟩⟩, ⟨.polynomial 89, [42, 78, 9, 8, 53], ⟨236, true, (7181/50000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (7181/50000)⟩, ⟨68, true, (6977/50000)⟩, ⟨36, true, (5719/50000)⟩, ⟨28, true, (59369/500000)⟩, ⟨189, true, (98653/250000)⟩, ⟨148, true, (328931/1000000)⟩, ⟨345, true, (6293/20000)⟩, ⟨129, true, (310957/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 5, [10, 42, 81, 17, 52], ⟨234, true, (32471/250000)⟩⟩, ⟨.polynomial 7, [38, 81, 88, 18, 64], ⟨147, true, (17867/125000)⟩⟩, ⟨.polynomial 76, [1, 7, 19, 77, 37], ⟨248, true, (63219/500000)⟩⟩, ⟨.polynomial 8, [22, 73, 43, 74, 62], ⟨589, true, (109831/1000000)⟩⟩, ⟨.polynomial 9, [10, 71, 78, 74, 53], ⟨359, true, (12673/100000)⟩⟩, ⟨.polynomial 11, [22, 77, 84, 82, 61], ⟨146, true, (81929/500000)⟩⟩, ⟨.polynomial 13, [9, 50, 25, 87, 59], ⟨38, true, (12189/100000)⟩⟩, ⟨.polynomial 91, [0, 11, 19, 43, 64], ⟨138, true, (9581/50000)⟩⟩]
def state73 : List Endpoint := [⟨138, true, (9581/50000)⟩, ⟨38, true, (12189/100000)⟩, ⟨146, true, (81929/500000)⟩, ⟨359, true, (12673/100000)⟩, ⟨589, true, (109831/1000000)⟩, ⟨248, true, (63219/500000)⟩, ⟨147, true, (17867/125000)⟩, ⟨234, true, (32471/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 14, [20, 72, 26, 73, 55], ⟨78, true, (2254/15625)⟩⟩, ⟨.polynomial 15, [93, 5, 27, 76, 56], ⟨59, true, (13729/125000)⟩⟩, ⟨.polynomial 16, [18, 77, 17, 80, 58], ⟨259, true, (13097/100000)⟩⟩, ⟨.polynomial 80, [7, 32, 29, 84, 1, 56, 69], ⟨379, true, (113087/1000000)⟩⟩, ⟨.polynomial 82, [24, 37, 16, 25, 96, 78, 69], ⟨157, true, (40677/200000)⟩⟩, ⟨.polynomial 31, [12, 0, 30, 86, 23, 40, 48], ⟨257, true, (156731/1000000)⟩⟩, ⟨.polynomial 32, [7, 44, 50, 99, 32, 86, 74], ⟨168, true, (132731/1000000)⟩⟩, ⟨.polynomial 83, [34, 45, 11, 100, 5, 0, 72], ⟨156, true, (64419/500000)⟩⟩]
def state74 : List Endpoint := [⟨156, true, (64419/500000)⟩, ⟨168, true, (132731/1000000)⟩, ⟨257, true, (156731/1000000)⟩, ⟨157, true, (40677/200000)⟩, ⟨379, true, (113087/1000000)⟩, ⟨259, true, (13097/100000)⟩, ⟨59, true, (13729/125000)⟩, ⟨78, true, (2254/15625)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 93, [26, 48, 8, 94, 97, 46, 68], ⟨369, true, (191731/1000000)⟩⟩, ⟨.polynomial 84, [16, 82, 34, 62, 27, 85, 52], ⟨278, true, (150351/1000000)⟩⟩, ⟨.polynomial 37, [20, 103, 90], ⟨13, true, (15019/50000)⟩⟩, ⟨.polynomial 97, [21, 101, 2], ⟨39, true, (399111/1000000)⟩⟩, ⟨.polynomial 40, [107, 11, 88], ⟨48, true, (20641/62500)⟩⟩, ⟨.polynomial 42, [106, 22, 6], ⟨18, true, (365271/1000000)⟩⟩, ⟨.polynomial 44, [22, 101, 94], ⟨123, true, (16481/50000)⟩⟩, ⟨.polynomial 45, [77, 32, 102], ⟨146, false, (435477/1000000)⟩⟩]
def state75 : List Endpoint := [⟨146, false, (435477/1000000)⟩, ⟨123, true, (16481/50000)⟩, ⟨18, true, (365271/1000000)⟩, ⟨48, true, (20641/62500)⟩, ⟨39, true, (399111/1000000)⟩, ⟨13, true, (15019/50000)⟩, ⟨278, true, (150351/1000000)⟩, ⟨369, true, (191731/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨146, false, (435477/1000000)⟩, ⟨123, true, (16481/50000)⟩, ⟨18, true, (365271/1000000)⟩, ⟨48, true, (20641/62500)⟩, ⟨39, true, (399111/1000000)⟩, ⟨13, true, (15019/50000)⟩, ⟨278, true, (150351/1000000)⟩, ⟨369, true, (191731/1000000)⟩, ⟨156, true, (64419/500000)⟩, ⟨168, true, (132731/1000000)⟩, ⟨257, true, (156731/1000000)⟩, ⟨157, true, (40677/200000)⟩, ⟨379, true, (113087/1000000)⟩, ⟨259, true, (13097/100000)⟩, ⟨59, true, (13729/125000)⟩, ⟨78, true, (2254/15625)⟩, ⟨38, true, (12189/100000)⟩, ⟨146, true, (81929/500000)⟩, ⟨359, true, (12673/100000)⟩, ⟨248, true, (63219/500000)⟩, ⟨147, true, (17867/125000)⟩, ⟨234, true, (32471/250000)⟩, ⟨236, true, (7181/50000)⟩, ⟨36, true, (5719/50000)⟩, ⟨189, true, (98653/250000)⟩, ⟨246, true, (171849/500000)⟩, ⟨79, true, (356587/1000000)⟩, ⟨57, true, (42091/125000)⟩, ⟨45, true, (42967/100000)⟩, ⟨89, true, (352529/500000)⟩, ⟨58, true, (352529/500000)⟩, ⟨267, true, (78849/500000)⟩, ⟨579, true, (100459/1000000)⟩, ⟨456, true, (24367/100000)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨358, false, (104268438539/200000000000)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28, 33, 35, 37, 39, 42, 43, 48, 49, 52, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 50, [35, 12, 52], ⟨389, true, (328061/1000000)⟩⟩, ⟨.polynomial 85, [21, 57, 54], ⟨148, true, (41117/125000)⟩⟩, ⟨.polynomial 51, [13, 56, 55], ⟨158, true, (77877/200000)⟩⟩, ⟨.polynomial 95, [28, 46], ⟨256, true, (55939/500000)⟩⟩, ⟨.polynomial 98, [37, 4], ⟨145, true, (139943/1000000)⟩⟩, ⟨.polynomial 96, [0], ⟨134, false, (860057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 71, 75, 84, 33, 16, 38], ⟨567, true, (18863/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 67, 79, 30, 37, 41, 4], ⟨568, true, (94631/250000)⟩⟩]
def state76 : List Endpoint := [⟨568, true, (94631/250000)⟩, ⟨567, true, (18863/125000)⟩, ⟨134, false, (860057/1000000)⟩, ⟨145, true, (139943/1000000)⟩, ⟨256, true, (55939/500000)⟩, ⟨158, true, (77877/200000)⟩, ⟨148, true, (41117/125000)⟩, ⟨389, true, (328061/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [57, 68, 80, 31, 37, 7, 32], ⟨689, true, (393167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [56, 42, 82, 84, 12, 39], ⟨68, true, (69771/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [56, 2, 0, 83, 81, 65, 34], ⟨169, true, (125011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 65, 26, 38, 82, 66, 35], ⟨179, true, (26113/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [57, 3, 81, 2, 40, 71, 70], ⟨456, true, (244061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 65, 39, 28, 41, 72, 71], ⟨457, true, (32183/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [58, 74, 80, 36, 27, 32, 69], ⟨569, true, (103173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 75, 81, 37, 21, 50, 68], ⟨678, true, (3289/31250)⟩⟩]
def state77 : List Endpoint := [⟨678, true, (3289/31250)⟩, ⟨569, true, (103173/1000000)⟩, ⟨457, true, (32183/250000)⟩, ⟨456, true, (244061/1000000)⟩, ⟨179, true, (26113/125000)⟩, ⟨169, true, (125011/1000000)⟩, ⟨68, true, (69771/500000)⟩, ⟨689, true, (393167/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [58, 33, 82, 41, 37, 17], ⟨236, true, (71871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [53, 74, 48, 84, 30, 75, 2], ⟨579, true, (100499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 4, 79, 81, 1, 43, 14], ⟨267, true, (157929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [58, 5, 80, 82, 79, 36, 27], ⟨167, true, (110807/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [58, 74, 55, 81, 27, 5, 11], ⟨679, true, (170701/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [58, 73, 9, 74, 26, 37, 25], ⟨37, true, (183311/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [59, 74, 10, 75, 24, 51], ⟨78, true, (144261/1000000)⟩⟩, ⟨.polynomial 57, [93, 7], ⟨58, true, (352549/500000)⟩⟩]
def state78 : List Endpoint := [⟨58, true, (352549/500000)⟩, ⟨78, true, (144261/1000000)⟩, ⟨37, true, (183311/1000000)⟩, ⟨679, true, (170701/1000000)⟩, ⟨167, true, (110807/1000000)⟩, ⟨267, true, (157929/1000000)⟩, ⟨579, true, (100499/1000000)⟩, ⟨236, true, (71871/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨58, true, (352549/500000)⟩, ⟨78, true, (144261/1000000)⟩, ⟨37, true, (183311/1000000)⟩, ⟨679, true, (170701/1000000)⟩, ⟨167, true, (110807/1000000)⟩, ⟨267, true, (157929/1000000)⟩, ⟨579, true, (100499/1000000)⟩, ⟨236, true, (71871/500000)⟩, ⟨678, true, (3289/31250)⟩, ⟨457, true, (32183/250000)⟩, ⟨456, true, (244061/1000000)⟩, ⟨179, true, (26113/125000)⟩, ⟨169, true, (125011/1000000)⟩, ⟨68, true, (69771/500000)⟩, ⟨689, true, (393167/1000000)⟩, ⟨567, true, (18863/125000)⟩, ⟨134, false, (860057/1000000)⟩, ⟨148, true, (41117/125000)⟩, ⟨389, true, (328061/1000000)⟩, ⟨168, true, (132731/1000000)⟩, ⟨59, true, (13729/125000)⟩, ⟨38, true, (12189/100000)⟩, ⟨248, true, (63219/500000)⟩, ⟨234, true, (32471/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨189, false, (69/100)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (222086146869/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 22, 23, 33, 38, 40, 43, 45, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 58, [58, 8], ⟨89, true, (352549/500000)⟩⟩, ⟨.polynomial 59, [46, 5], ⟨124, true, (710657/1000000)⟩⟩, ⟨.polynomial 61, [4, 64, 53], ⟨34, true, (369311/1000000)⟩⟩, ⟨.polynomial 0, [66, 64, 13], ⟨45, true, (430061/1000000)⟩⟩, ⟨.polynomial 62, [66, 5, 48], ⟨48, true, (330261/1000000)⟩⟩, ⟨.polynomial 63, [66, 63, 20], ⟨57, true, (42113/125000)⟩⟩, ⟨.polynomial 64, [66, 19, 25], ⟨18, true, (365273/1000000)⟩⟩, ⟨.polynomial 65, [65, 64, 10], ⟨79, true, (356701/1000000)⟩⟩]
def state79 : List Endpoint := [⟨79, true, (356701/1000000)⟩, ⟨18, true, (365273/1000000)⟩, ⟨57, true, (42113/125000)⟩, ⟨48, true, (330261/1000000)⟩, ⟨45, true, (430061/1000000)⟩, ⟨34, true, (369311/1000000)⟩, ⟨124, true, (710657/1000000)⟩, ⟨89, true, (352549/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 66, [15, 62, 56], ⟨123, true, (164871/500000)⟩⟩, ⟨.polynomial 67, [64, 14, 54], ⟨246, true, (343929/1000000)⟩⟩, ⟨.polynomial 74, [51, 21, 50], ⟨189, true, (49363/125000)⟩⟩, ⟨.polynomial 1, [79, 10, 76, 32, 47], ⟨28, true, (118747/1000000)⟩⟩, ⟨.polynomial 2, [9, 73, 76, 75, 47], ⟨36, true, (11439/100000)⟩⟩, ⟨.polynomial 3, [76, 13, 8, 74, 48], ⟨68, true, (34887/250000)⟩⟩, ⟨.polynomial 89, [37, 68, 5, 4, 44], ⟨236, true, (71939/500000)⟩⟩, ⟨.polynomial 5, [6, 37, 71, 13, 43], ⟨234, true, (130047/1000000)⟩⟩]
def state80 : List Endpoint := [⟨234, true, (130047/1000000)⟩, ⟨236, true, (71939/500000)⟩, ⟨68, true, (34887/250000)⟩, ⟨36, true, (11439/100000)⟩, ⟨28, true, (118747/1000000)⟩, ⟨189, true, (49363/125000)⟩, ⟨246, true, (343929/1000000)⟩, ⟨123, true, (164871/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 76, [0, 33, 14, 66, 32], ⟨248, true, (63291/500000)⟩⟩, ⟨.polynomial 8, [17, 63, 37, 64, 52], ⟨589, true, (54919/500000)⟩⟩, ⟨.polynomial 11, [16, 66, 72, 70, 50], ⟨146, true, (163861/1000000)⟩⟩, ⟨.polynomial 13, [7, 43, 19, 75, 48], ⟨38, true, (60949/500000)⟩⟩, ⟨.polynomial 91, [0, 9, 13, 38, 53], ⟨138, true, (191691/1000000)⟩⟩, ⟨.polynomial 14, [14, 61, 20, 62, 47], ⟨78, true, (144267/1000000)⟩⟩, ⟨.polynomial 15, [81, 4, 21, 65, 48], ⟨59, true, (109839/1000000)⟩⟩, ⟨.polynomial 80, [5, 25, 22, 72, 0, 48, 57], ⟨379, true, (56551/500000)⟩⟩]
def state81 : List Endpoint := [⟨379, true, (56551/500000)⟩, ⟨59, true, (109839/1000000)⟩, ⟨78, true, (144267/1000000)⟩, ⟨138, true, (191691/1000000)⟩, ⟨38, true, (60949/500000)⟩, ⟨146, true, (163861/1000000)⟩, ⟨589, true, (54919/500000)⟩, ⟨248, true, (63291/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 82, [17, 30, 13, 18, 83, 66, 57], ⟨157, true, (101799/500000)⟩⟩, ⟨.polynomial 31, [9, 0, 23, 74, 16, 34, 41], ⟨257, true, (31397/200000)⟩⟩, ⟨.polynomial 32, [6, 38, 44, 86, 25, 74, 62], ⟨168, true, (33187/250000)⟩⟩, ⟨.polynomial 83, [27, 39, 9, 87, 4, 0, 60], ⟨156, true, (128891/1000000)⟩⟩, ⟨.polynomial 93, [19, 42, 7, 81, 84, 40, 56], ⟨369, true, (4799/25000)⟩⟩, ⟨.polynomial 84, [13, 70, 27, 54, 20, 73, 45], ⟨278, true, (18813/125000)⟩⟩, ⟨.polynomial 37, [17, 90, 78], ⟨13, true, (30039/100000)⟩⟩, ⟨.polynomial 97, [18, 88, 2], ⟨39, true, (7987/20000)⟩⟩]
def state82 : List Endpoint := [⟨39, true, (7987/20000)⟩, ⟨13, true, (30039/100000)⟩, ⟨278, true, (18813/125000)⟩, ⟨369, true, (4799/25000)⟩, ⟨156, true, (128891/1000000)⟩, ⟨168, true, (33187/250000)⟩, ⟨257, true, (31397/200000)⟩, ⟨157, true, (101799/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨39, true, (7987/20000)⟩, ⟨13, true, (30039/100000)⟩, ⟨278, true, (18813/125000)⟩, ⟨156, true, (128891/1000000)⟩, ⟨168, true, (33187/250000)⟩, ⟨257, true, (31397/200000)⟩, ⟨157, true, (101799/500000)⟩, ⟨379, true, (56551/500000)⟩, ⟨78, true, (144267/1000000)⟩, ⟨38, true, (60949/500000)⟩, ⟨146, true, (163861/1000000)⟩, ⟨248, true, (63291/500000)⟩, ⟨234, true, (130047/1000000)⟩, ⟨236, true, (71939/500000)⟩, ⟨68, true, (34887/250000)⟩, ⟨36, true, (11439/100000)⟩, ⟨189, true, (49363/125000)⟩, ⟨246, true, (343929/1000000)⟩, ⟨79, true, (356701/1000000)⟩, ⟨57, true, (42113/125000)⟩, ⟨45, true, (430061/1000000)⟩, ⟨89, true, (352549/500000)⟩, ⟨58, true, (352549/500000)⟩, ⟨579, true, (100499/1000000)⟩, ⟨456, true, (244061/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨189, false, (69/100)⟩, ⟨345, false, (4457831607/8000000000)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨13, false, (26217118191/40000000000)⟩, ⟨29, false, (593247808127/1100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28, 31, 32, 38, 42, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 39, [63, 60, 10], ⟨14, true, (349861/1000000)⟩⟩, ⟨.polynomial 40, [63, 9, 46], ⟨48, true, (330267/1000000)⟩⟩, ⟨.polynomial 42, [62, 16, 6], ⟨18, true, (22831/62500)⟩⟩, ⟨.polynomial 44, [16, 57, 52], ⟨123, true, (164939/500000)⟩⟩, ⟨.polynomial 45, [35, 21, 58], ⟨146, false, (217623/500000)⟩⟩, ⟨.polynomial 50, [31, 12, 46], ⟨389, true, (82019/250000)⟩⟩, ⟨.polynomial 51, [12, 49, 48], ⟨158, true, (194799/500000)⟩⟩, ⟨.polynomial 95, [24, 39], ⟨256, true, (111953/1000000)⟩⟩]
def state83 : List Endpoint := [⟨256, true, (111953/1000000)⟩, ⟨158, true, (194799/500000)⟩, ⟨389, true, (82019/250000)⟩, ⟨146, false, (217623/500000)⟩, ⟨123, true, (164939/500000)⟩, ⟨18, true, (22831/62500)⟩, ⟨48, true, (330267/1000000)⟩, ⟨14, true, (349861/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 98, [32, 3], ⟨145, true, (70111/500000)⟩⟩, ⟨.polynomial 96, [0], ⟨134, false, (429889/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [49, 63, 67, 76, 29, 15, 33], ⟨567, true, (30201/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [49, 60, 71, 26, 33, 36, 4], ⟨568, true, (47321/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [48, 36, 73, 75, 10, 34], ⟨68, true, (139549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [48, 1, 0, 74, 72, 57, 29], ⟨169, true, (62521/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [49, 57, 22, 33, 73, 58, 30], ⟨179, true, (209077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [49, 56, 33, 23, 35, 63, 62], ⟨457, true, (128773/1000000)⟩⟩]
def state84 : List Endpoint := [⟨457, true, (128773/1000000)⟩, ⟨179, true, (209077/1000000)⟩, ⟨169, true, (62521/500000)⟩, ⟨68, true, (139549/1000000)⟩, ⟨568, true, (47321/125000)⟩, ⟨567, true, (30201/200000)⟩, ⟨134, false, (429889/500000)⟩, ⟨145, true, (70111/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 65, 70, 29, 18, 42, 58], ⟨678, true, (10527/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [48, 27, 71, 34, 29, 13], ⟨236, true, (143949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 2, 68, 70, 0, 35, 10], ⟨267, true, (158063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [47, 3, 69, 71, 68, 29, 22], ⟨167, true, (3463/31250)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [47, 61, 5, 62, 21, 29, 20], ⟨37, true, (183351/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [48, 62, 6, 63, 18, 42], ⟨78, true, (14427/100000)⟩⟩, ⟨.polynomial 57, [80, 5], ⟨58, true, (4407/6250)⟩⟩, ⟨.polynomial 58, [81, 6], ⟨89, true, (4407/6250)⟩⟩]
def state85 : List Endpoint := [⟨89, true, (4407/6250)⟩, ⟨58, true, (4407/6250)⟩, ⟨78, true, (14427/100000)⟩, ⟨37, true, (183351/1000000)⟩, ⟨167, true, (3463/31250)⟩, ⟨267, true, (158063/1000000)⟩, ⟨236, true, (143949/1000000)⟩, ⟨678, true, (10527/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨89, true, (4407/6250)⟩, ⟨58, true, (4407/6250)⟩, ⟨78, true, (14427/100000)⟩, ⟨37, true, (183351/1000000)⟩, ⟨167, true, (3463/31250)⟩, ⟨267, true, (158063/1000000)⟩, ⟨236, true, (143949/1000000)⟩, ⟨678, true, (10527/100000)⟩, ⟨457, true, (128773/1000000)⟩, ⟨179, true, (209077/1000000)⟩, ⟨169, true, (62521/500000)⟩, ⟨68, true, (139549/1000000)⟩, ⟨567, true, (30201/200000)⟩, ⟨134, false, (429889/500000)⟩, ⟨389, true, (82019/250000)⟩, ⟨14, true, (349861/1000000)⟩, ⟨168, true, (33187/250000)⟩, ⟨38, true, (60949/500000)⟩, ⟨248, true, (63291/500000)⟩, ⟨234, true, (130047/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨189, false, (69/100)⟩, ⟨128, false, (207199965867/250000000000)⟩, ⟨258, false, (670362473/800000000)⟩, ⟨124, false, (34887/40000)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨58, false, (701/800)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (670878443/800000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47938905927/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 23, 28, 33, 35, 36, 49, 50, 51, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 59, [36, 4], ⟨124, true, (355333/500000)⟩⟩, ⟨.polynomial 61, [4, 50, 41], ⟨34, true, (369351/1000000)⟩⟩, ⟨.polynomial 62, [51, 4, 37], ⟨48, true, (33027/100000)⟩⟩, ⟨.polynomial 63, [51, 48, 15], ⟨57, true, (67401/200000)⟩⟩, ⟨.polynomial 99, [51, 49, 8], ⟨17, true, (18551/62500)⟩⟩, ⟨.polynomial 64, [52, 16, 21], ⟨18, true, (365297/1000000)⟩⟩, ⟨.polynomial 66, [12, 48, 43], ⟨123, true, (329949/1000000)⟩⟩, ⟨.polynomial 67, [50, 12, 43], ⟨246, true, (344063/1000000)⟩⟩]
def state86 : List Endpoint := [⟨246, true, (344063/1000000)⟩, ⟨123, true, (329949/1000000)⟩, ⟨18, true, (365297/1000000)⟩, ⟨17, true, (18551/62500)⟩, ⟨57, true, (67401/200000)⟩, ⟨48, true, (33027/100000)⟩, ⟨34, true, (369351/1000000)⟩, ⟨124, true, (355333/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 68, [50, 49, 18], ⟨129, true, (155521/500000)⟩⟩, ⟨.polynomial 69, [49, 47, 17], ⟨345, true, (314773/1000000)⟩⟩, ⟨.polynomial 100, [46, 45, 17], ⟨468, true, (29127/100000)⟩⟩, ⟨.polynomial 74, [43, 20, 42], ⟨189, true, (395077/1000000)⟩⟩, ⟨.polynomial 1, [66, 12, 64, 29, 41], ⟨28, true, (3711/31250)⟩⟩, ⟨.polynomial 2, [11, 61, 64, 63, 41], ⟨36, true, (22879/200000)⟩⟩, ⟨.polynomial 3, [64, 15, 11, 62, 42], ⟨68, true, (4361/31250)⟩⟩, ⟨.polynomial 89, [34, 57, 8, 7, 40], ⟨236, true, (144027/1000000)⟩⟩]
def state87 : List Endpoint := [⟨236, true, (144027/1000000)⟩, ⟨68, true, (4361/31250)⟩, ⟨36, true, (22879/200000)⟩, ⟨28, true, (3711/31250)⟩, ⟨189, true, (395077/1000000)⟩, ⟨468, true, (29127/100000)⟩, ⟨345, true, (314773/1000000)⟩, ⟨129, true, (155521/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 5, [9, 34, 60, 15, 39], ⟨234, true, (130137/1000000)⟩⟩, ⟨.polynomial 7, [32, 60, 66, 16, 47], ⟨147, true, (7147/50000)⟩⟩, ⟨.polynomial 13, [5, 38, 19, 62, 42], ⟨38, true, (60951/500000)⟩⟩, ⟨.polynomial 14, [13, 50, 19, 51, 41], ⟨78, true, (144273/1000000)⟩⟩, ⟨.polynomial 32, [1, 30, 34, 67, 20, 57, 49], ⟨168, true, (132757/1000000)⟩⟩, ⟨.polynomial 84, [4, 53, 20, 42, 14, 56, 34], ⟨278, true, (75293/500000)⟩⟩, ⟨.polynomial 37, [8, 69, 59], ⟨13, true, (60079/200000)⟩⟩, ⟨.polynomial 40, [72, 3, 58], ⟨48, true, (330273/1000000)⟩⟩]
def state88 : List Endpoint := [⟨48, true, (330273/1000000)⟩, ⟨13, true, (60079/200000)⟩, ⟨278, true, (75293/500000)⟩, ⟨168, true, (132757/1000000)⟩, ⟨78, true, (144273/1000000)⟩, ⟨38, true, (60951/500000)⟩, ⟨147, true, (7147/50000)⟩, ⟨234, true, (130137/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨48, true, (330273/1000000)⟩, ⟨13, true, (60079/200000)⟩, ⟨278, true, (75293/500000)⟩, ⟨168, true, (132757/1000000)⟩, ⟨78, true, (144273/1000000)⟩, ⟨147, true, (7147/50000)⟩, ⟨236, true, (144027/1000000)⟩, ⟨68, true, (4361/31250)⟩, ⟨189, true, (395077/1000000)⟩, ⟨468, true, (29127/100000)⟩, ⟨345, true, (314773/1000000)⟩, ⟨129, true, (155521/500000)⟩, ⟨17, true, (18551/62500)⟩, ⟨57, true, (67401/200000)⟩, ⟨124, true, (355333/500000)⟩, ⟨89, true, (4407/6250)⟩, ⟨58, true, (4407/6250)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨189, false, (69/100)⟩, ⟨123, false, (13108546041/20000000000)⟩, ⟨58, false, (701/800)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 14, 15, 19, 20, 23, 24, 25, 44, 45, 46, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 74, 77, 78] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 42, [36, 7, 3], ⟨18, true, (365309/1000000)⟩⟩, ⟨.polynomial 44, [7, 33, 29], ⟨123, true, (330027/1000000)⟩⟩, ⟨.polynomial 101, [12], ⟨135, false, (685227/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [24, 27, 7, 16, 38, 28, 11], ⟨179, true, (104589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [24, 32, 36, 10, 6, 22, 27], ⟨678, true, (52641/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [24, 27, 1, 28, 4, 20], ⟨78, true, (5771/40000)⟩⟩]
def state89 : List Endpoint := [⟨78, true, (5771/40000)⟩, ⟨678, true, (52641/500000)⟩, ⟨179, true, (104589/500000)⟩, ⟨135, false, (685227/1000000)⟩, ⟨123, true, (330027/1000000)⟩, ⟨18, true, (365309/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-330273/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-4407/6250),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-4407/6250),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-365309/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-330027/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-355333/500000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-155521/500000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((685227/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-4361/31250),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-7147/50000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-5771/40000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor26 : Polynomial := [((685227/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor27 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-29127/100000),[])]
def factor28 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-18551/62500),[])]
def factor30 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor35 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-60079/200000),[])]
def factor36 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-52641/500000),[])]
def factor37 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,2,4,6) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[7]), (-1,[3, 6]), (1,[0, 6]), ((-449/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (330273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((330273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (4407/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((4407/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (4407/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((4407/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (365309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((365309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (330027/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((330027/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (355333/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((355333/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (155521/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((155521/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (685227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((685227/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨68, true, (4361/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((4361/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (7147/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((7147/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (5771/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((5771/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (314773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((314773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (29127/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((29127/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (18551/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((18551/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨13, true, (60079/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((60079/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (52641/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((52641/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((65681/500000),(13737/31250)), ((34073/200000),(92231/200000)), ((684403/1000000),(208161/250000)), ((453657/1000000),(695147/1000000)), ((281609/500000),(695147/1000000)), ((704807/1000000),(12374/15625)), ((40021/250000),(173163/500000)), ((13963/50000),(540657/1000000)), ((348987/500000),(842383/1000000)), ((72877/250000),(132359/250000)), ((221711/250000),1), ((65681/500000),(3749/10000)), ((24817/100000),(380099/1000000)), ((117997/125000),1)]

def box0 : Box := [((99/800),(253433/500000)), ((124257/1000000),(124337/250000)), ((106487/200000),(875743/1000000)), ((437209/1000000),(34887/40000)), ((42963/100000),(875743/1000000)), ((550861/1000000),(34887/40000)), ((124257/1000000),(14243/31250)), ((16403/62500),(642229/1000000)), ((275179/500000),(220/251)), ((127387/500000),(91179/125000)), ((804701/1000000),1), ((99/800),(52207/100000)), ((159139/1000000),(31657/55000)), ((82887/100000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(437209/1000000)⟩, ⟨1,11,false,(52207/100000)⟩, ⟨2,10,true,(804701/1000000)⟩, ⟨2,13,true,(82887/100000)⟩, ⟨3,0,false,(253433/500000)⟩, ⟨4,1,false,(124337/250000)⟩, ⟨5,5,true,(550861/1000000)⟩, ⟨6,12,true,(159139/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((99/800),(253433/500000)), ((124257/1000000),(124337/250000)), ((106487/200000),(875743/1000000)), ((437209/1000000),(34887/40000)), ((42963/100000),(161961/200000)), ((550861/1000000),(85707/100000)), ((6341/50000),(226691/500000)), ((131651/500000),(626759/1000000)), ((275179/500000),(220/251)), ((10721/40000),(72737/100000)), ((804701/1000000),1), ((99/800),(52207/100000)), ((159139/1000000),(31657/55000)), ((82887/100000),1)]
def cutGroup1 : List Cut := [⟨7,4,false,(161961/200000)⟩, ⟨8,5,false,(85707/100000)⟩, ⟨9,6,true,(6341/50000)⟩, ⟨10,7,false,(626759/1000000)⟩, ⟨11,7,true,(131651/500000)⟩, ⟨12,9,false,(72737/100000)⟩, ⟨13,9,true,(10721/40000)⟩, ⟨14,6,false,(226691/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((99/800),(253433/500000)), ((6341/50000),(124337/250000)), ((632391/1000000),(43659/50000)), ((437209/1000000),(161961/200000)), ((437209/1000000),(161961/200000)), ((155181/250000),(85707/100000)), ((6341/50000),(226691/500000)), ((131651/500000),(626759/1000000)), ((550657/1000000),(220/251)), ((10721/40000),(72737/100000)), ((804701/1000000),1), ((99/800),(52207/100000)), ((159139/1000000),(31657/55000)), ((82887/100000),1)]
def cutGroup2 : List Cut := [⟨15,8,true,(550657/1000000)⟩, ⟨16,3,false,(85707/100000)⟩, ⟨17,2,false,(43659/50000)⟩, ⟨18,1,true,(6341/50000)⟩, ⟨19,2,true,(632391/1000000)⟩, ⟨19,5,true,(155181/250000)⟩, ⟨20,3,false,(161961/200000)⟩, ⟨20,4,true,(437209/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31151/250000),(491761/1000000)), ((15871/125000),(124337/250000)), ((632391/1000000),(43659/50000)), ((220599/500000),(161961/200000)), ((437209/1000000),(161961/200000)), ((155181/250000),(85707/100000)), ((6341/50000),(226691/500000)), ((131651/500000),(626759/1000000)), ((550657/1000000),(220/251)), ((10721/40000),(72737/100000)), ((32197/40000),1), ((124629/1000000),(119883/250000)), ((159139/1000000),(31657/55000)), ((51827/62500),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(31151/250000)⟩, ⟨22,1,true,(15871/125000)⟩, ⟨0,3,true,(220599/500000)⟩, ⟨0,11,false,(119883/250000)⟩, ⟨2,10,true,(32197/40000)⟩, ⟨2,13,true,(51827/62500)⟩, ⟨3,0,false,(491761/1000000)⟩, ⟨23,11,true,(124629/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31151/250000),(491761/1000000)), ((15871/125000),(122029/250000)), ((632391/1000000),(864269/1000000)), ((220599/500000),(161961/200000)), ((448049/1000000),(717511/1000000)), ((155181/250000),(819301/1000000)), ((6341/50000),(226691/500000)), ((131651/500000),(626759/1000000)), ((550657/1000000),(220/251)), ((10721/40000),(72737/100000)), ((52923/62500),1), ((124629/1000000),(119883/250000)), ((40569/200000),(31657/55000)), ((51827/62500),1)]
def cutGroup4 : List Cut := [⟨4,1,false,(122029/250000)⟩, ⟨6,12,true,(40569/200000)⟩, ⟨24,2,false,(864269/1000000)⟩, ⟨25,10,true,(52923/62500)⟩, ⟨26,4,false,(752147/1000000)⟩, ⟨7,4,false,(717511/1000000)⟩, ⟨8,4,true,(448049/1000000)⟩, ⟨8,5,false,(819301/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31151/250000),(475871/1000000)), ((15871/125000),(122029/250000)), ((632391/1000000),(864269/1000000)), ((220599/500000),(161961/200000)), ((448049/1000000),(717511/1000000)), ((155181/250000),(819301/1000000)), ((133871/1000000),(226691/500000)), ((264159/1000000),(58479/100000)), ((550657/1000000),(864269/1000000)), ((10721/40000),(72737/100000)), ((52923/62500),1), ((124629/1000000),(59529/125000)), ((40569/200000),(472307/1000000)), ((428781/500000),1)]
def cutGroup5 : List Cut := [⟨8,12,false,(472307/1000000)⟩, ⟨8,13,true,(428781/500000)⟩, ⟨27,11,false,(59529/125000)⟩, ⟨9,6,true,(133871/1000000)⟩, ⟨10,7,false,(58479/100000)⟩, ⟨11,7,true,(264159/1000000)⟩, ⟨28,8,false,(864269/1000000)⟩, ⟨29,0,false,(475871/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25227/200000),(475871/1000000)), ((15871/125000),(122029/250000)), ((632391/1000000),(864269/1000000)), ((220599/500000),(161961/200000)), ((448049/1000000),(717511/1000000)), ((155181/250000),(819301/1000000)), ((149853/1000000),(19547/50000)), ((264159/1000000),(58479/100000)), ((602403/1000000),(864269/1000000)), ((67223/250000),(667169/1000000)), ((52923/62500),1), ((25227/200000),(59529/125000)), ((40569/200000),(472307/1000000)), ((428781/500000),1)]
def cutGroup6 : List Cut := [⟨12,9,false,(167783/250000)⟩, ⟨13,9,true,(67223/250000)⟩, ⟨30,9,false,(667169/1000000)⟩, ⟨31,6,true,(149853/1000000)⟩, ⟨14,6,false,(19547/50000)⟩, ⟨15,8,true,(602403/1000000)⟩, ⟨32,0,true,(25227/200000)⟩, ⟨33,11,true,(25227/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127431/1000000),(475871/1000000)), ((67209/500000),(240771/500000)), ((82693/125000),(86397/100000)), ((220599/500000),(717511/1000000)), ((448049/1000000),(717511/1000000)), ((627341/1000000),(819301/1000000)), ((149853/1000000),(19547/50000)), ((264159/1000000),(58479/100000)), ((602403/1000000),(864269/1000000)), ((67223/250000),(667169/1000000)), ((52923/62500),1), ((25227/200000),(59529/125000)), ((40569/200000),(472307/1000000)), ((428781/500000),1)]
def cutGroup7 : List Cut := [⟨17,2,false,(86397/100000)⟩, ⟨18,1,true,(67083/500000)⟩, ⟨19,2,true,(82693/125000)⟩, ⟨19,5,true,(627341/1000000)⟩, ⟨20,3,false,(717511/1000000)⟩, ⟨34,1,false,(240771/500000)⟩, ⟨21,0,true,(127431/1000000)⟩, ⟨22,1,true,(67209/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127431/1000000),(222957/500000)), ((67209/500000),(92231/200000)), ((82693/125000),(86397/100000)), ((453657/1000000),(717511/1000000)), ((448049/1000000),(717511/1000000)), ((704807/1000000),(819301/1000000)), ((149853/1000000),(19547/50000)), ((264159/1000000),(58479/100000)), ((602403/1000000),(864269/1000000)), ((67223/250000),(667169/1000000)), ((52923/62500),1), ((5099/40000),(193619/500000)), ((24817/100000),(472307/1000000)), ((428781/500000),1)]
def cutGroup8 : List Cut := [⟨35,0,false,(47161/100000)⟩, ⟨0,3,true,(453657/1000000)⟩, ⟨0,11,false,(193619/500000)⟩, ⟨2,0,false,(222957/500000)⟩, ⟨23,11,true,(5099/40000)⟩, ⟨4,1,false,(92231/200000)⟩, ⟨5,5,true,(704807/1000000)⟩, ⟨6,12,true,(24817/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127431/1000000),(222957/500000)), ((67209/500000),(92231/200000)), ((82693/125000),(842383/1000000)), ((453657/1000000),(717511/1000000)), ((281609/500000),(695147/1000000)), ((704807/1000000),(12374/15625)), ((149853/1000000),(19547/50000)), ((264159/1000000),(58479/100000)), ((602403/1000000),(864269/1000000)), ((67223/250000),(667169/1000000)), ((221711/250000),1), ((5099/40000),(193619/500000)), ((24817/100000),(380099/1000000)), ((428781/500000),1)]
def cutGroup9 : List Cut := [⟨24,2,false,(842383/1000000)⟩, ⟨24,10,true,(851289/1000000)⟩, ⟨25,10,true,(221711/250000)⟩, ⟨26,4,false,(713749/1000000)⟩, ⟨7,4,false,(695147/1000000)⟩, ⟨8,4,true,(281609/500000)⟩, ⟨8,5,false,(12374/15625)⟩, ⟨8,12,false,(380099/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((127431/1000000),(13737/31250)), ((67209/500000),(92231/200000)), ((82693/125000),(842383/1000000)), ((453657/1000000),(717511/1000000)), ((281609/500000),(695147/1000000)), ((704807/1000000),(12374/15625)), ((149853/1000000),(19547/50000)), ((266989/1000000),(540657/1000000)), ((602403/1000000),(842383/1000000)), ((67933/250000),(604163/1000000)), ((221711/250000),1), ((5099/40000),(3749/10000)), ((24817/100000),(380099/1000000)), ((117997/125000),1)]
def cutGroup10 : List Cut := [⟨8,13,true,(117997/125000)⟩, ⟨27,11,false,(3749/10000)⟩, ⟨10,7,false,(540657/1000000)⟩, ⟨11,7,true,(266989/1000000)⟩, ⟨28,8,false,(842383/1000000)⟩, ⟨29,0,false,(13737/31250)⟩, ⟨12,9,false,(604163/1000000)⟩, ⟨13,9,true,(67933/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((127431/1000000),(13737/31250)), ((67209/500000),(92231/200000)), ((82693/125000),(842383/1000000)), ((453657/1000000),(717511/1000000)), ((281609/500000),(695147/1000000)), ((704807/1000000),(12374/15625)), ((40021/250000),(173163/500000)), ((67329/250000),(540657/1000000)), ((348987/500000),(842383/1000000)), ((72877/250000),(132359/250000)), ((221711/250000),1), ((5099/40000),(3749/10000)), ((24817/100000),(380099/1000000)), ((117997/125000),1)]
def cutGroup11 : List Cut := [⟨36,9,true,(13859/50000)⟩, ⟨30,9,false,(57533/100000)⟩, ⟨37,7,true,(67329/250000)⟩, ⟨38,9,true,(72877/250000)⟩, ⟨31,6,true,(40021/250000)⟩, ⟨14,6,false,(173163/500000)⟩, ⟨15,8,true,(348987/500000)⟩, ⟨39,9,false,(132359/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((65681/500000),(13737/31250)), ((34073/200000),(92231/200000)), ((684403/1000000),(420669/500000)), ((453657/1000000),(695147/1000000)), ((281609/500000),(695147/1000000)), ((704807/1000000),(12374/15625)), ((40021/250000),(173163/500000)), ((13963/50000),(540657/1000000)), ((348987/500000),(842383/1000000)), ((72877/250000),(132359/250000)), ((221711/250000),1), ((65681/500000),(3749/10000)), ((24817/100000),(380099/1000000)), ((117997/125000),1)]
def cutGroup12 : List Cut := [⟨32,0,true,(65681/500000)⟩, ⟨33,11,true,(65681/500000)⟩, ⟨17,2,false,(420669/500000)⟩, ⟨18,1,true,(70393/500000)⟩, ⟨19,2,true,(684403/1000000)⟩, ⟨20,3,false,(695147/1000000)⟩, ⟨40,7,true,(13963/50000)⟩, ⟨41,1,true,(34073/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨42,2,false,(208161/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact coordinate_bounds p hbox hs hstate89


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11470225617/62500000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-16434772447/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((25486120629/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-15894992323/50000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-109365108833/1000000000000))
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
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-3529225359/31250000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-301342060673/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-66981038619/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((10770046967/250000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-30897490599/125000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-54511496291/200000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-83284149071/1000000000000))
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
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((137475607/50000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-127549786003/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-20309684253/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-142117263459/500000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((5302347047/100000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-88913209611/500000000000))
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
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((68711565469/100000000000))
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

def seeds : List Endpoint := [⟨189, false, (102631774211/200000000000)⟩, ⟨358, false, (722058513/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (4281614799/25000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨359, true, (183119/1000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1838850737/3125000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (102631774211/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((102631774211/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (722058513/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((722058513/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,7,9) true (4281614799/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 false
              [(-1,[8, 13]), (1,[5, 8]), (1,[9, 12]), (-1,[5, 12])] ((-4281614799/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (183119/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-183119/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1838850737/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1838850737/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(-1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (1,[179, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

def clauses : List Clause := [C0.clause, C1.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 3, 2], ⟨189, true, (22329/62500)⟩⟩, ⟨.polynomial 0, [1, 5, 3], ⟨179, false, (327159/1000000)⟩⟩, ⟨.polynomial 1, [0, 3, 6, 7, 4, 9, 8], ⟨189, false, (124623/250000)⟩⟩, ⟨.polynomial 1, [7, 8, 5, 10, 2, 9, 4], ⟨179, true, (290779/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,5, false⟩, [1, 6, 0, 8, 11, 5, 9], ⟨357, false, (41189/500000)⟩⟩]
def state0 : List Endpoint := [⟨357, false, (41189/500000)⟩, ⟨179, true, (290779/1000000)⟩, ⟨189, false, (124623/250000)⟩, ⟨179, false, (327159/1000000)⟩, ⟨189, true, (22329/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (3,5,7))
    (l := 11) (u := 0) (low := (93/1000)) (high := (41189/500000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmmmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmpmp
