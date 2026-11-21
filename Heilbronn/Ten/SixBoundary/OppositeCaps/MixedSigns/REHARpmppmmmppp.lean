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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppmmmpp

/-! The scalar contradiction of the HA/RE route Rpmppmmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppp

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

def facts : List SFact := [Bracket.fact (7,9,8) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((2998835041779/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((5620962752681/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-246985189/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-11019799293867/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4274218980547/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((13982024439/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-17813/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((23932889769509/3937562500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7765299519453/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,4,0) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨168, false, (7543033003/15750250000)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (7543033003/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((7543033003/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (21338399822181/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((21338399822181/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (3834251049/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((3834251049/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (6552349141/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((6552349141/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52147477439/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52147477439/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (13028825751/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((13028825751/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (15094773/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((15094773/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (8703173927819/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-8703173927819/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(1,[15, 68]), (-1,[56, 18]), (-1,[58, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(-1,[12, 168]), (1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,6,8⟩
def clause : Clause := [[(-1,[124, 168]), (-1,[126, 148]), (1,[128, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,5,6,8⟩
def clause : Clause := [[(-1,[125, 168]), (-1,[126, 158]), (1,[128, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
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
def rel : Relation := Relation.plucker ⟨8,2,1,6,7⟩
def clause : Clause := [[(-1,[128, 678]), (-1,[268, 178]), (1,[278, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 3 0 1 7 8
def clause : Clause := [[(-1,[17, 238]), (-1,[178, 23]), (-1,[78, 123]), (1,[18, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [[(1,[137, 289]), (-1,[179, 238]), (-1,[379, 128]), (-1,[139, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 7 0 2 8 9
def clause : Clause := [[(-1,[28, 379]), (1,[289, 37]), (-1,[89, 237]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 2 1 6 8
def clause : Clause := [[(-1,[126, 478]), (-1,[168, 247]), (1,[268, 147]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 0 2 5 6
def clause : Clause := [[(-1,[25, 168]), (1,[256, 18]), (-1,[56, 128]), (-1,[26, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (1,[569, 18]), (-1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (-1,[128, 67]), (1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 2 4 1 6
def clause : Clause := [[(-1,[124, 678]), (1,[146, 278]), (-1,[126, 478]), (-1,[246, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (2,7,5,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,6,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (-1,[126, 468]), (1,[268, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(-1,[138, 678]), (-1,[368, 178]), (1,[378, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (-1,[168, 24]), (1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (1,[589, 46]), (-1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 8 2 4 5 1
def clause : Clause := [[(-1,[245, 18]), (-1,[145, 28]), (-1,[125, 48]), (1,[124, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 1 0 5 8 9
def clause : Clause := [[(-1,[58, 129]), (-1,[589, 12]), (1,[89, 125]), (-1,[59, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(1,[58, 279]), (-1,[589, 27]), (-1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 5 2 1 6 8
def clause : Clause := [[(-1,[126, 458]), (-1,[168, 245]), (-1,[268, 145]), (1,[128, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(1,[14, 567]), (-1,[147, 56]), (-1,[17, 456]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (1,[38, 279]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (-1,[46]), (1,[26]), (1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(1,[26, 79]), (-1,[27, 69]), (-1,[29, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨0,4,5,6,7⟩
def clause : Clause := [[(-1,[45, 67]), (1,[46, 57]), (-1,[47, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(1,[124, 278]), (-1,[247, 128]), (-1,[248, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(-1,[26, 168]), (1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (-1,[126, 568]), (1,[268, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,1,6,8⟩
def clause : Clause := [[(-1,[127, 678]), (-1,[267, 178]), (1,[278, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(-1,[147, 678]), (-1,[467, 178]), (1,[478, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,1,6,8,9⟩
def clause : Clause := [[(1,[167, 789]), (-1,[178, 679]), (-1,[179, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨8,2,4,1,7⟩
def clause : Clause := [[(1,[248, 178]), (-1,[128, 478]), (1,[278, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 4 2 6 7 8
def clause : Clause := [[(1,[267, 48]), (-1,[678, 24]), (-1,[278, 46]), (-1,[268, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [[(1,[167, 58]), (-1,[678, 15]), (-1,[178, 56]), (-1,[168, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 6 2 5 7 8
def clause : Clause := [[(-1,[257, 68]), (-1,[578, 26]), (-1,[278, 56]), (1,[258, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 6 2 5 8 9
def clause : Clause := [[(-1,[258, 69]), (-1,[589, 26]), (-1,[289, 56]), (1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (1,[158, 46]), (-1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (-1,[259, 47]), (1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 0 7 2 1 6 8
def clause : Clause := [[(-1,[126, 78]), (-1,[168, 27]), (1,[268, 17]), (-1,[128, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 0 7 4 5 1 8
def clause : Clause := [[(-1,[145, 78]), (-1,[158, 47]), (1,[148, 57]), (-1,[458, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 2 1 0 4 8 9
def clause : Clause := [[(-1,[48, 129]), (-1,[489, 12]), (1,[89, 124]), (-1,[49, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 2 6 4 1 8 9
def clause : Clause := [[(-1,[148, 269]), (1,[189, 246]), (-1,[489, 126]), (-1,[149, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 2 7 0 5 1 6
def clause : Clause := [[(1,[15, 267]), (-1,[156, 27]), (-1,[16, 257]), (-1,[56, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 2 7 0 5 6 8
def clause : Clause := [[(-1,[56, 278]), (-1,[568, 27]), (-1,[68, 257]), (1,[58, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (-1,[168, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 4 5 0 1 7 8
def clause : Clause := [[(-1,[17, 458]), (-1,[178, 45]), (-1,[78, 145]), (1,[18, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 4 7 0 2 5 6
def clause : Clause := [[(1,[25, 467]), (-1,[256, 47]), (-1,[56, 247]), (-1,[26, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (-1,[457, 16]), (1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 1 7 0 4 5 9
def clause : Clause := [[(-1,[45, 179]), (-1,[459, 17]), (-1,[59, 147]), (1,[49, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 6 8 2 5 7 9
def clause : Clause := [[(-1,[257, 689]), (-1,[579, 268]), (1,[279, 568]), (-1,[259, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 6 9 2 5 1 7
def clause : Clause := [[(1,[125, 679]), (-1,[157, 269]), (-1,[127, 569]), (-1,[257, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 7 8 0 4 5 1
def clause : Clause := [[(-1,[45, 178]), (-1,[145, 78]), (-1,[15, 478]), (1,[14, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 7 8 0 5 6 9
def clause : Clause := [[(-1,[56, 789]), (1,[569, 78]), (-1,[69, 578]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 7 8 2 5 1 6
def clause : Clause := [[(-1,[125, 678]), (1,[156, 278]), (-1,[126, 578]), (-1,[256, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 7 8 2 1 6 9
def clause : Clause := [[(-1,[126, 789]), (1,[169, 278]), (-1,[269, 178]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 7 8 4 5 1 6
def clause : Clause := [[(-1,[145, 678]), (-1,[156, 478]), (1,[146, 578]), (-1,[456, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 7 8 4 1 6 9
def clause : Clause := [[(1,[146, 789]), (-1,[169, 478]), (-1,[469, 178]), (-1,[149, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (-1,[47]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C173

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 7) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,6,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,5,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 24], ⟨67, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [7, 25], ⟨267, false, (116091/500000)⟩⟩, ⟨.polynomial 2, [23, 65, 50], ⟨26, false, (295109/1000000)⟩⟩, ⟨.polynomial 3, [14, 71, 30], ⟨68, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [13, 61, 56], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [14, 61, 56], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 6, [12, 58, 33], ⟨268, false, (7188/15625)⟩⟩, ⟨.polynomial 7, [86, 76, 83, 82, 25], ⟨25, true, (52503/250000)⟩⟩]
def state0 : List Endpoint := [⟨25, true, (52503/250000)⟩, ⟨268, false, (7188/15625)⟩, ⟨147, false, (100899/200000)⟩, ⟨146, false, (100899/200000)⟩, ⟨68, false, (380989/1000000)⟩, ⟨26, false, (295109/1000000)⟩, ⟨267, false, (116091/500000)⟩, ⟨67, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 74, 86, 82, 27], ⟨28, true, (110897/1000000)⟩⟩, ⟨.polynomial 9, [80, 75, 79, 77, 22], ⟨68, true, (68553/500000)⟩⟩, ⟨.polynomial 10, [67, 60, 65, 62, 19], ⟨268, true, (230777/1000000)⟩⟩, ⟨.polynomial 11, [58, 47, 56, 49, 14], ⟨148, true, (13973/125000)⟩⟩, ⟨.polynomial 12, [90, 39, 78, 64, 18], ⟨16, true, (27189/250000)⟩⟩, ⟨.polynomial 13, [74, 43, 62, 57, 21], ⟨139, true, (104941/500000)⟩⟩, ⟨.polynomial 14, [72, 44, 63, 52, 22], ⟨149, true, (23921/200000)⟩⟩, ⟨.polynomial 15, [73, 42, 67, 3, 21], ⟨146, true, (245209/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (245209/1000000)⟩, ⟨149, true, (23921/200000)⟩, ⟨139, true, (104941/500000)⟩, ⟨16, true, (27189/250000)⟩, ⟨148, true, (13973/125000)⟩, ⟨268, true, (230777/1000000)⟩, ⟨68, true, (68553/500000)⟩, ⟨28, true, (110897/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 43, 68, 47, 22], ⟨156, true, (29883/200000)⟩⟩, ⟨.polynomial 17, [67, 47, 66, 48, 25], ⟨189, true, (6859/40000)⟩⟩, ⟨.polynomial 18, [5, 42, 82, 45, 14], ⟨167, true, (94651/1000000)⟩⟩, ⟨.polynomial 19, [71, 41, 67, 46, 12], ⟨169, true, (22561/200000)⟩⟩, ⟨.polynomial 20, [93, 71, 87, 76, 14], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 21, [12, 62, 87, 81, 27], ⟨38, true, (57379/500000)⟩⟩, ⟨.polynomial 22, [94, 53, 88, 58, 34], ⟨148, true, (80967/500000)⟩⟩, ⟨.polynomial 23, [95, 51, 85, 59, 35], ⟨489, true, (103239/1000000)⟩⟩]
def state2 : List Endpoint := [⟨489, true, (103239/1000000)⟩, ⟨148, true, (80967/500000)⟩, ⟨38, true, (57379/500000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨169, true, (22561/200000)⟩, ⟨167, true, (94651/1000000)⟩, ⟨189, true, (6859/40000)⟩, ⟨156, true, (29883/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 48, 14, 50, 24], ⟨78, true, (161391/1000000)⟩⟩, ⟨.polynomial 25, [0, 7, 87, 51, 36], ⟨789, true, (122467/1000000)⟩⟩, ⟨.polynomial 26, [76, 50, 15, 52, 26], ⟨278, true, (179581/1000000)⟩⟩, ⟨.polynomial 27, [58, 51, 56, 53, 27], ⟨578, true, (21609/200000)⟩⟩, ⟨.polynomial 28, [97, 4, 90, 63, 42], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 29, [90, 100, 71, 21, 81, 104, 42], ⟨236, true, (143543/1000000)⟩⟩, ⟨.polynomial 30, [89, 17, 68, 107, 88, 101, 38], ⟨46, true, (12851/100000)⟩⟩, ⟨.polynomial 31, [90, 98, 69, 10, 85, 104, 40], ⟨57, true, (140771/1000000)⟩⟩]
def state3 : List Endpoint := [⟨57, true, (140771/1000000)⟩, ⟨46, true, (12851/100000)⟩, ⟨236, true, (143543/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨578, true, (21609/200000)⟩, ⟨278, true, (179581/1000000)⟩, ⟨789, true, (122467/1000000)⟩, ⟨78, true, (161391/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [99, 92, 58, 111, 7, 93, 43], ⟨237, true, (6609/62500)⟩⟩, ⟨.polynomial 33, [2, 83, 66, 111, 105, 85, 42], ⟨68, true, (160959/1000000)⟩⟩, ⟨.polynomial 34, [59, 94, 73, 84, 20, 7, 38], ⟨137, true, (63253/500000)⟩⟩, ⟨.polynomial 35, [26, 74, 97, 2, 111, 75, 39], ⟨37, true, (15637/125000)⟩⟩, ⟨.polynomial 36, [88, 68, 63, 92, 86, 70, 29], ⟨147, true, (107751/500000)⟩⟩, ⟨.polynomial 37, [29, 64, 108, 87, 114, 68, 48], ⟨256, true, (197789/1000000)⟩⟩, ⟨.polynomial 38, [109, 64, 102, 69, 6, 65, 49], ⟨567, true, (19581/200000)⟩⟩, ⟨.polynomial 39, [110, 21, 102, 70, 108, 66, 50], ⟨569, true, (79407/500000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (79407/500000)⟩, ⟨567, true, (19581/200000)⟩, ⟨256, true, (197789/1000000)⟩, ⟨147, true, (107751/500000)⟩, ⟨37, true, (15637/125000)⟩, ⟨137, true, (63253/500000)⟩, ⟨68, true, (160959/1000000)⟩, ⟨237, true, (6609/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (79407/500000)⟩, ⟨567, true, (19581/200000)⟩, ⟨256, true, (197789/1000000)⟩, ⟨147, true, (107751/500000)⟩, ⟨37, true, (15637/125000)⟩, ⟨137, true, (63253/500000)⟩, ⟨68, true, (160959/1000000)⟩, ⟨237, true, (6609/62500)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (12851/100000)⟩, ⟨236, true, (143543/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨578, true, (21609/200000)⟩, ⟨789, true, (122467/1000000)⟩, ⟨78, true, (161391/1000000)⟩, ⟨148, true, (80967/500000)⟩, ⟨38, true, (57379/500000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨169, true, (22561/200000)⟩, ⟨167, true, (94651/1000000)⟩, ⟨189, true, (6859/40000)⟩, ⟨156, true, (29883/200000)⟩, ⟨146, true, (245209/1000000)⟩, ⟨149, true, (23921/200000)⟩, ⟨16, true, (27189/250000)⟩, ⟨28, true, (110897/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨26, false, (295109/1000000)⟩, ⟨267, false, (116091/500000)⟩, ⟨67, false, (153139/1000000)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 31, 35, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 63, 64, 66, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 90, 92, 93, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 111, 113, 116, 117, 118, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [84, 49, 67, 77, 25, 19, 39], ⟨267, true, (5557/50000)⟩⟩, ⟨.polynomial 41, [74, 19, 59, 67, 73, 1, 37], ⟨469, true, (5783/31250)⟩⟩, ⟨.polynomial 42, [74, 51, 70, 55, 73, 52, 28], ⟨278, true, (196509/1000000)⟩⟩, ⟨.polynomial 43, [20, 84, 73], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 44, [13, 80, 2], ⟨49, true, (203283/500000)⟩⟩, ⟨.polynomial 45, [86, 19, 58], ⟨48, true, (347391/1000000)⟩⟩, ⟨.polynomial 46, [86, 30, 27], ⟨15, true, (351171/1000000)⟩⟩, ⟨.polynomial 47, [87, 83, 7], ⟨59, true, (172407/500000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (172407/500000)⟩, ⟨15, true, (351171/1000000)⟩, ⟨48, true, (347391/1000000)⟩, ⟨49, true, (203283/500000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨278, true, (196509/1000000)⟩, ⟨469, true, (5783/31250)⟩, ⟨267, true, (5557/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [16, 22, 20], ⟨58, true, (410207/1000000)⟩⟩, ⟨.polynomial 49, [33, 86, 28], ⟨17, true, (296407/1000000)⟩⟩, ⟨.polynomial 50, [16, 86, 48], ⟨689, false, (77817/125000)⟩⟩, ⟨.polynomial 51, [25, 49, 24], ⟨79, false, (592637/1000000)⟩⟩, ⟨.polynomial 52, [19, 81, 74], ⟨235, true, (9117/31250)⟩⟩, ⟨.polynomial 53, [23, 81, 74], ⟨123, true, (329543/1000000)⟩⟩, ⟨.polynomial 54, [51, 82, 36], ⟨246, false, (269143/500000)⟩⟩, ⟨.polynomial 55, [17, 83, 36], ⟨125, true, (110051/250000)⟩⟩]
def state6 : List Endpoint := [⟨125, true, (110051/250000)⟩, ⟨246, false, (269143/500000)⟩, ⟨123, true, (329543/1000000)⟩, ⟨235, true, (9117/31250)⟩, ⟨79, false, (592637/1000000)⟩, ⟨689, false, (77817/125000)⟩, ⟨17, true, (296407/1000000)⟩, ⟨58, true, (410207/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [84, 15, 35], ⟨127, true, (298791/1000000)⟩⟩, ⟨.polynomial 57, [85, 83, 35], ⟨129, true, (59761/200000)⟩⟩, ⟨.polynomial 58, [23, 78, 68], ⟨138, true, (156253/500000)⟩⟩, ⟨.polynomial 59, [20, 31, 68], ⟨568, true, (5979/20000)⟩⟩, ⟨.polynomial 60, [39, 70, 69], ⟨168, true, (280651/1000000)⟩⟩, ⟨.polynomial 61, [70, 69, 34], ⟨689, true, (308467/1000000)⟩⟩, ⟨.polynomial 62, [104, 10], ⟨27, true, (117371/1000000)⟩⟩, ⟨.polynomial 63, [51, 50], ⟨27, false, (81579/250000)⟩⟩]
def state7 : List Endpoint := [⟨27, false, (81579/250000)⟩, ⟨27, true, (117371/1000000)⟩, ⟨689, true, (308467/1000000)⟩, ⟨168, true, (280651/1000000)⟩, ⟨568, true, (5979/20000)⟩, ⟨138, true, (156253/500000)⟩, ⟨129, true, (59761/200000)⟩, ⟨127, true, (298791/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [53, 0], ⟨26, false, (224867/1000000)⟩⟩, ⟨.polynomial 65, [79, 10], ⟨248, true, (66097/500000)⟩⟩, ⟨.polynomial 66, [80, 15], ⟨489, true, (109217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 89, 35, 31, 21, 91, 83], ⟨478, true, (14999/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,8, false⟩, [71, 50, 52, 37, 22, 107], ⟨68, true, (168617/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [70, 50, 53, 109, 114, 16, 15], ⟨236, true, (159081/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [71, 51, 54, 110, 26, 103, 102], ⟨246, true, (339711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [72, 52, 55, 111, 8, 100, 14], ⟨267, true, (25503/200000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (25503/200000)⟩, ⟨246, true, (339711/1000000)⟩, ⟨236, true, (159081/1000000)⟩, ⟨68, true, (168617/1000000)⟩, ⟨478, true, (14999/125000)⟩, ⟨489, true, (109217/1000000)⟩, ⟨248, true, (66097/500000)⟩, ⟨26, false, (224867/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [73, 53, 56, 112, 113, 89, 35], ⟨467, true, (110261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [72, 12, 4, 57, 25, 84, 44], ⟨569, true, (37897/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [73, 84, 48, 24, 29, 57, 7], ⟨479, true, (18521/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [74, 85, 49, 25, 26, 87], ⟨578, true, (55059/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [73, 58, 104, 5, 10, 103], ⟨268, true, (141503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 59, 105, 6, 111, 101, 18], ⟨368, true, (7123/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [75, 60, 106, 7, 75], ⟨146, false, (55473/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [76, 61, 107, 8, 73, 54], ⟨168, false, (404089/1000000)⟩⟩]
def state9 : List Endpoint := [⟨168, false, (404089/1000000)⟩, ⟨146, false, (55473/125000)⟩, ⟨368, true, (7123/40000)⟩, ⟨268, true, (141503/500000)⟩, ⟨578, true, (55059/500000)⟩, ⟨479, true, (18521/125000)⟩, ⟨569, true, (37897/200000)⟩, ⟨467, true, (110261/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨168, false, (404089/1000000)⟩, ⟨146, false, (55473/125000)⟩, ⟨368, true, (7123/40000)⟩, ⟨268, true, (141503/500000)⟩, ⟨578, true, (55059/500000)⟩, ⟨479, true, (18521/125000)⟩, ⟨569, true, (37897/200000)⟩, ⟨467, true, (110261/1000000)⟩, ⟨267, true, (25503/200000)⟩, ⟨246, true, (339711/1000000)⟩, ⟨236, true, (159081/1000000)⟩, ⟨68, true, (168617/1000000)⟩, ⟨478, true, (14999/125000)⟩, ⟨248, true, (66097/500000)⟩, ⟨26, false, (224867/1000000)⟩, ⟨689, true, (308467/1000000)⟩, ⟨168, true, (280651/1000000)⟩, ⟨568, true, (5979/20000)⟩, ⟨138, true, (156253/500000)⟩, ⟨129, true, (59761/200000)⟩, ⟨127, true, (298791/1000000)⟩, ⟨125, true, (110051/250000)⟩, ⟨246, false, (269143/500000)⟩, ⟨123, true, (329543/1000000)⟩, ⟨59, true, (172407/500000)⟩, ⟨15, true, (351171/1000000)⟩, ⟨48, true, (347391/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨278, true, (196509/1000000)⟩, ⟨256, true, (197789/1000000)⟩, ⟨147, true, (107751/500000)⟩, ⟨137, true, (63253/500000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (12851/100000)⟩, ⟨789, true, (122467/1000000)⟩, ⟨38, true, (57379/500000)⟩, ⟨169, true, (22561/200000)⟩, ⟨189, true, (6859/40000)⟩, ⟨149, true, (23921/200000)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 34, 36, 37, 42, 43, 45, 48, 49, 53, 56, 58, 60, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 95, 96, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [46, 30, 20, 72, 74, 66, 18], ⟨378, true, (11629/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [23, 8, 9, 73, 20, 39, 37], ⟨179, true, (30503/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [46, 6, 30, 73, 84, 81, 13], ⟨67, true, (10151/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [47, 7, 31, 74, 84, 27, 78], ⟨79, true, (341357/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [48, 8, 32, 75, 72, 10, 19], ⟨679, true, (70097/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,4, true⟩, [48, 21, 8, 75, 32, 57, 31], ⟨46, false, (278569/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [49, 22, 9, 76, 89, 84], ⟨16, true, (108941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [50, 23, 10, 77, 53, 20], ⟨246, false, (4681/10000)⟩⟩]
def state10 : List Endpoint := [⟨246, false, (4681/10000)⟩, ⟨16, true, (108941/1000000)⟩, ⟨46, false, (278569/1000000)⟩, ⟨679, true, (70097/500000)⟩, ⟨79, true, (341357/1000000)⟩, ⟨67, true, (10151/100000)⟩, ⟨179, true, (30503/200000)⟩, ⟨378, true, (11629/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [51, 24, 11, 78, 51], ⟨268, false, (458381/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [52, 25, 12, 79, 30, 68], ⟨156, true, (179489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [53, 26, 13, 80, 29, 47], ⟨169, true, (23991/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [54, 68, 39, 31, 84, 73, 72], ⟨457, true, (60497/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,9, false⟩, [54, 1, 80, 82, 67, 89], ⟨69, false, (138177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [53, 18, 76, 80, 97, 40, 94], ⟨27, true, (135977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [54, 19, 77, 81, 24, 23, 82], ⟨267, true, (26523/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [54, 49, 78, 14, 38, 84, 34], ⟨127, true, (17919/50000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (17919/50000)⟩, ⟨267, true, (26523/200000)⟩, ⟨27, true, (135977/1000000)⟩, ⟨69, false, (138177/500000)⟩, ⟨457, true, (60497/500000)⟩, ⟨169, true, (23991/200000)⟩, ⟨156, true, (179489/1000000)⟩, ⟨268, false, (458381/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [55, 50, 79, 15, 80, 32, 5], ⟨167, true, (30817/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,5, false⟩, [17, 73, 74, 0, 42, 96, 66], ⟨57, false, (46353/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [18, 74, 75, 1, 96, 29], ⟨78, true, (3102/15625)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,9, false⟩, [19, 75, 76, 2, 96, 6, 66], ⟨79, false, (515247/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [20, 76, 77, 3, 90, 11], ⟨267, false, (225987/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [21, 77, 78, 4, 90, 24], ⟨278, true, (44971/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [22, 78, 79, 5, 41, 90, 63], ⟨279, false, (95719/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [23, 79, 80, 6, 82, 40], ⟨578, true, (132643/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (132643/1000000)⟩, ⟨279, false, (95719/250000)⟩, ⟨278, true, (44971/200000)⟩, ⟨267, false, (225987/1000000)⟩, ⟨79, false, (515247/1000000)⟩, ⟨78, true, (3102/15625)⟩, ⟨57, false, (46353/125000)⟩, ⟨167, true, (30817/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, true, (132643/1000000)⟩, ⟨279, false, (95719/250000)⟩, ⟨278, true, (44971/200000)⟩, ⟨267, false, (225987/1000000)⟩, ⟨79, false, (515247/1000000)⟩, ⟨78, true, (3102/15625)⟩, ⟨57, false, (46353/125000)⟩, ⟨167, true, (30817/250000)⟩, ⟨127, true, (17919/50000)⟩, ⟨267, true, (26523/200000)⟩, ⟨27, true, (135977/1000000)⟩, ⟨457, true, (60497/500000)⟩, ⟨169, true, (23991/200000)⟩, ⟨156, true, (179489/1000000)⟩, ⟨268, false, (458381/1000000)⟩, ⟨246, false, (4681/10000)⟩, ⟨16, true, (108941/1000000)⟩, ⟨46, false, (278569/1000000)⟩, ⟨679, true, (70097/500000)⟩, ⟨79, true, (341357/1000000)⟩, ⟨67, true, (10151/100000)⟩, ⟨179, true, (30503/200000)⟩, ⟨378, true, (11629/100000)⟩, ⟨168, false, (404089/1000000)⟩, ⟨146, false, (55473/125000)⟩, ⟨368, true, (7123/40000)⟩, ⟨569, true, (37897/200000)⟩, ⟨467, true, (110261/1000000)⟩, ⟨246, true, (339711/1000000)⟩, ⟨236, true, (159081/1000000)⟩, ⟨478, true, (14999/125000)⟩, ⟨26, false, (224867/1000000)⟩, ⟨256, true, (197789/1000000)⟩, ⟨137, true, (63253/500000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (12851/100000)⟩, ⟨789, true, (122467/1000000)⟩, ⟨38, true, (57379/500000)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 33, 34, 36, 38, 53, 55, 56, 57, 58, 59, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 94, 95, 96, 98, 100, 101, 103, 104, 105, 106, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 1,8, false⟩, [23, 52, 53, 7, 23], ⟨178, false, (187821/1000000)⟩⟩, ⟨.polynomial 0, [21, 53], ⟨18, true, (8767/12500)⟩⟩, ⟨.polynomial 67, [22, 54], ⟨89, true, (8767/12500)⟩⟩, ⟨.polynomial 68, [30, 10], ⟨124, true, (740379/1000000)⟩⟩, ⟨.polynomial 1, [13, 56], ⟨128, true, (146493/200000)⟩⟩, ⟨.polynomial 69, [15, 75, 70], ⟨24, true, (321977/1000000)⟩⟩, ⟨.polynomial 70, [76, 11, 36], ⟨48, true, (1286/3125)⟩⟩, ⟨.polynomial 71, [41, 12, 7], ⟨58, true, (235971/500000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (235971/500000)⟩, ⟨48, true, (1286/3125)⟩, ⟨24, true, (321977/1000000)⟩, ⟨128, true, (146493/200000)⟩, ⟨124, true, (740379/1000000)⟩, ⟨89, true, (8767/12500)⟩, ⟨18, true, (8767/12500)⟩, ⟨178, false, (187821/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [77, 75, 34], ⟨59, true, (75097/200000)⟩⟩, ⟨.polynomial 73, [25, 29, 16], ⟨17, true, (333719/1000000)⟩⟩, ⟨.polynomial 74, [55, 15, 63], ⟨17, false, (461461/1000000)⟩⟩, ⟨.polynomial 74, [56, 1, 64], ⟨78, false, (32627/100000)⟩⟩, ⟨.polynomial 75, [41, 75, 72], ⟨123, true, (345081/1000000)⟩⟩, ⟨.polynomial 76, [78, 77, 24], ⟨245, true, (153497/500000)⟩⟩, ⟨.polynomial 5, [57, 79, 22], ⟨147, false, (85023/200000)⟩⟩, ⟨.polynomial 77, [47, 78, 28], ⟨125, true, (235139/500000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (235139/500000)⟩, ⟨147, false, (85023/200000)⟩, ⟨245, true, (153497/500000)⟩, ⟨123, true, (345081/1000000)⟩, ⟨78, false, (32627/100000)⟩, ⟨17, false, (461461/1000000)⟩, ⟨17, true, (333719/1000000)⟩, ⟨59, true, (75097/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [56, 24, 69], ⟨278, false, (95163/250000)⟩⟩, ⟨.polynomial 79, [80, 79, 29], ⟨129, true, (61191/200000)⟩⟩, ⟨.polynomial 80, [51, 40, 71], ⟨138, true, (83949/250000)⟩⟩, ⟨.polynomial 81, [46, 49, 71], ⟨468, true, (323253/1000000)⟩⟩, ⟨.polynomial 82, [27, 73, 72], ⟨168, true, (77317/250000)⟩⟩, ⟨.polynomial 83, [73, 39, 57], ⟨689, true, (355661/1000000)⟩⟩, ⟨.polynomial 84, [96, 19, 93, 59, 73], ⟨28, true, (29389/250000)⟩⟩, ⟨.polynomial 85, [39, 28, 21, 43, 12], ⟨68, true, (4023/20000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (4023/20000)⟩, ⟨28, true, (29389/250000)⟩, ⟨689, true, (355661/1000000)⟩, ⟨168, true, (77317/250000)⟩, ⟨468, true, (323253/1000000)⟩, ⟨138, true, (83949/250000)⟩, ⟨129, true, (61191/200000)⟩, ⟨278, false, (95163/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [16, 80, 15, 81, 74], ⟨589, true, (57109/500000)⟩⟩, ⟨.polynomial 12, [98, 4, 23, 88, 65], ⟨16, true, (56481/500000)⟩⟩, ⟨.polynomial 13, [13, 80, 8, 87, 68], ⟨139, true, (58639/250000)⟩⟩, ⟨.polynomial 14, [23, 81, 9, 85, 69], ⟨149, true, (64419/500000)⟩⟩, ⟨.polynomial 16, [12, 7, 91, 83, 68], ⟨156, true, (12863/62500)⟩⟩, ⟨.polynomial 17, [24, 83, 11, 84, 71], ⟨189, true, (18483/100000)⟩⟩, ⟨.polynomial 87, [58, 9, 93, 10, 54], ⟨268, true, (152241/500000)⟩⟩, ⟨.polynomial 19, [94, 9, 93, 10, 45], ⟨169, true, (67453/500000)⟩⟩]
def state16 : List Endpoint := [⟨169, true, (67453/500000)⟩, ⟨268, true, (152241/500000)⟩, ⟨189, true, (18483/100000)⟩, ⟨156, true, (12863/62500)⟩, ⟨149, true, (64419/500000)⟩, ⟨139, true, (58639/250000)⟩, ⟨16, true, (56481/500000)⟩, ⟨589, true, (57109/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [102, 40, 22, 97, 17], ⟨27, true, (75703/500000)⟩⟩, ⟨.polynomial 88, [23, 85, 53, 86, 21], ⟨167, true, (124057/1000000)⟩⟩, ⟨.polynomial 89, [99, 86, 36, 61, 37], ⟨478, true, (7399/50000)⟩⟩, ⟨.polynomial 23, [28, 10, 32, 92, 81], ⟨489, true, (128043/1000000)⟩⟩, ⟨.polynomial 24, [34, 88, 12, 89, 59], ⟨78, true, (20771/100000)⟩⟩, ⟨.polynomial 25, [0, 7, 34, 90, 82], ⟨789, true, (17201/125000)⟩⟩, ⟨.polynomial 26, [33, 90, 7, 91, 61], ⟨278, true, (4773/20000)⟩⟩, ⟨.polynomial 90, [20, 91, 64, 92, 62], ⟨378, true, (59133/500000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (59133/500000)⟩, ⟨278, true, (4773/20000)⟩, ⟨789, true, (17201/125000)⟩, ⟨78, true, (20771/100000)⟩, ⟨489, true, (128043/1000000)⟩, ⟨478, true, (7399/50000)⟩, ⟨167, true, (124057/1000000)⟩, ⟨27, true, (75703/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨378, true, (59133/500000)⟩, ⟨278, true, (4773/20000)⟩, ⟨789, true, (17201/125000)⟩, ⟨78, true, (20771/100000)⟩, ⟨489, true, (128043/1000000)⟩, ⟨478, true, (7399/50000)⟩, ⟨167, true, (124057/1000000)⟩, ⟨27, true, (75703/500000)⟩, ⟨169, true, (67453/500000)⟩, ⟨189, true, (18483/100000)⟩, ⟨156, true, (12863/62500)⟩, ⟨149, true, (64419/500000)⟩, ⟨139, true, (58639/250000)⟩, ⟨16, true, (56481/500000)⟩, ⟨68, true, (4023/20000)⟩, ⟨28, true, (29389/250000)⟩, ⟨168, true, (77317/250000)⟩, ⟨129, true, (61191/200000)⟩, ⟨278, false, (95163/250000)⟩, ⟨125, true, (235139/500000)⟩, ⟨245, true, (153497/500000)⟩, ⟨123, true, (345081/1000000)⟩, ⟨17, true, (333719/1000000)⟩, ⟨59, true, (75097/200000)⟩, ⟨48, true, (1286/3125)⟩, ⟨24, true, (321977/1000000)⟩, ⟨128, true, (146493/200000)⟩, ⟨124, true, (740379/1000000)⟩, ⟨89, true, (8767/12500)⟩, ⟨18, true, (8767/12500)⟩, ⟨178, false, (187821/1000000)⟩, ⟨279, false, (95719/250000)⟩, ⟨79, false, (515247/1000000)⟩, ⟨57, false, (46353/125000)⟩, ⟨127, true, (17919/50000)⟩, ⟨457, true, (60497/500000)⟩, ⟨268, false, (458381/1000000)⟩, ⟨246, false, (4681/10000)⟩, ⟨46, false, (278569/1000000)⟩, ⟨679, true, (70097/500000)⟩, ⟨79, true, (341357/1000000)⟩, ⟨67, true, (10151/100000)⟩, ⟨179, true, (30503/200000)⟩, ⟨146, false, (55473/125000)⟩, ⟨467, true, (110261/1000000)⟩, ⟨246, true, (339711/1000000)⟩, ⟨26, false, (224867/1000000)⟩, ⟨46, true, (12851/100000)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 22, 23, 24, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 44, 46, 48, 51, 54, 55, 57, 58, 59, 60, 61, 64, 67, 68, 71, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 91, [71, 24, 16, 25, 26, 47, 59], ⟨268, true, (77019/250000)⟩⟩, ⟨.polynomial 30, [21, 14, 68, 81, 28, 78, 53], ⟨46, true, (138959/1000000)⟩⟩, ⟨.polynomial 92, [68, 77, 6, 79, 67, 16, 40], ⟨589, true, (35237/250000)⟩⟩, ⟨.polynomial 31, [23, 25, 70, 10, 22, 81, 56], ⟨57, true, (94059/500000)⟩⟩, ⟨.polynomial 93, [70, 44, 1, 82, 69, 7, 37], ⟨489, true, (3461/20000)⟩⟩, ⟨.polynomial 94, [25, 34, 72, 20, 24, 29, 58], ⟨58, true, (60377/125000)⟩⟩, ⟨.polynomial 95, [0, 23, 3, 87, 29, 32, 60], ⟨125, true, (497343/1000000)⟩⟩, ⟨.polynomial 96, [4, 14, 35, 79, 30, 8, 63], ⟨279, true, (201001/1000000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (201001/1000000)⟩, ⟨125, true, (497343/1000000)⟩, ⟨58, true, (60377/125000)⟩, ⟨489, true, (3461/20000)⟩, ⟨57, true, (94059/500000)⟩, ⟨589, true, (35237/250000)⟩, ⟨46, true, (138959/1000000)⟩, ⟨268, true, (77019/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [71, 81, 19, 80, 73, 42, 39], ⟨145, true, (70467/500000)⟩⟩, ⟨.polynomial 34, [51, 83, 77, 35, 21, 10, 58], ⟨137, true, (39441/250000)⟩⟩, ⟨.polynomial 98, [81, 76, 26, 30, 9, 1, 60], ⟨456, true, (176689/1000000)⟩⟩, ⟨.polynomial 36, [82, 16, 27, 84, 37, 55, 47], ⟨147, true, (1681/6250)⟩⟩, ⟨.polynomial 99, [0, 89, 34, 1, 90, 22, 71], ⟨567, true, (8559/62500)⟩⟩, ⟨.polynomial 100, [7, 21, 10, 26, 36, 29, 67], ⟨156, true, (224997/1000000)⟩⟩, ⟨.polynomial 39, [91, 23, 89, 78, 37, 30, 69], ⟨569, true, (211307/1000000)⟩⟩, ⟨.polynomial 41, [35, 23, 6, 85, 42, 0, 67], ⟨469, true, (127439/500000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (127439/500000)⟩, ⟨569, true, (211307/1000000)⟩, ⟨156, true, (224997/1000000)⟩, ⟨567, true, (8559/62500)⟩, ⟨147, true, (1681/6250)⟩, ⟨456, true, (176689/1000000)⟩, ⟨137, true, (39441/250000)⟩, ⟨145, true, (70467/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [36, 78, 7, 17, 9, 21, 69], ⟨578, true, (154913/1000000)⟩⟩, ⟨.polynomial 42, [44, 78, 88, 22, 62, 79, 35], ⟨146, true, (300039/1000000)⟩⟩, ⟨.polynomial 42, [45, 79, 89, 23, 63, 80, 61], ⟨278, true, (64339/250000)⟩⟩, ⟨.polynomial 102, [101, 21, 93, 59, 34, 87, 50], ⟨38, true, (72447/500000)⟩⟩, ⟨.polynomial 103, [66, 18, 57], ⟨24, false, (69251/125000)⟩⟩, ⟨.polynomial 43, [28, 99, 94], ⟨24, true, (168703/500000)⟩⟩, ⟨.polynomial 44, [20, 97, 6], ⟨49, true, (486837/1000000)⟩⟩, ⟨.polynomial 45, [101, 26, 28], ⟨48, true, (44869/100000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (44869/100000)⟩, ⟨49, true, (486837/1000000)⟩, ⟨24, true, (168703/500000)⟩, ⟨24, false, (69251/125000)⟩, ⟨38, true, (72447/500000)⟩, ⟨278, true, (64339/250000)⟩, ⟨146, true, (300039/1000000)⟩, ⟨578, true, (154913/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [101, 37, 10], ⟨15, true, (430959/1000000)⟩⟩, ⟨.polynomial 47, [102, 100, 10], ⟨59, true, (397307/1000000)⟩⟩, ⟨.polynomial 104, [81, 29, 88], ⟨17, false, (452279/1000000)⟩⟩, ⟨.polynomial 105, [99, 8, 10], ⟨258, true, (505269/1000000)⟩⟩, ⟨.polynomial 57, [99, 98, 36], ⟨129, true, (160453/500000)⟩⟩, ⟨.polynomial 58, [19, 29, 91], ⟨138, true, (36903/100000)⟩⟩, ⟨.polynomial 106, [18, 35, 60], ⟨148, true, (229119/1000000)⟩⟩, ⟨.polynomial 107, [75, 36, 92], ⟨468, true, (351241/1000000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (351241/1000000)⟩, ⟨148, true, (229119/1000000)⟩, ⟨138, true, (36903/100000)⟩, ⟨129, true, (160453/500000)⟩, ⟨258, true, (505269/1000000)⟩, ⟨17, false, (452279/1000000)⟩, ⟨59, true, (397307/1000000)⟩, ⟨15, true, (430959/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨468, true, (351241/1000000)⟩, ⟨148, true, (229119/1000000)⟩, ⟨138, true, (36903/100000)⟩, ⟨129, true, (160453/500000)⟩, ⟨258, true, (505269/1000000)⟩, ⟨17, false, (452279/1000000)⟩, ⟨59, true, (397307/1000000)⟩, ⟨15, true, (430959/1000000)⟩, ⟨48, true, (44869/100000)⟩, ⟨49, true, (486837/1000000)⟩, ⟨24, true, (168703/500000)⟩, ⟨24, false, (69251/125000)⟩, ⟨38, true, (72447/500000)⟩, ⟨278, true, (64339/250000)⟩, ⟨146, true, (300039/1000000)⟩, ⟨578, true, (154913/1000000)⟩, ⟨156, true, (224997/1000000)⟩, ⟨567, true, (8559/62500)⟩, ⟨147, true, (1681/6250)⟩, ⟨456, true, (176689/1000000)⟩, ⟨145, true, (70467/500000)⟩, ⟨279, true, (201001/1000000)⟩, ⟨489, true, (3461/20000)⟩, ⟨57, true, (94059/500000)⟩, ⟨589, true, (35237/250000)⟩, ⟨46, true, (138959/1000000)⟩, ⟨789, true, (17201/125000)⟩, ⟨78, true, (20771/100000)⟩, ⟨478, true, (7399/50000)⟩, ⟨167, true, (124057/1000000)⟩, ⟨27, true, (75703/500000)⟩, ⟨169, true, (67453/500000)⟩, ⟨189, true, (18483/100000)⟩, ⟨149, true, (64419/500000)⟩, ⟨16, true, (56481/500000)⟩, ⟨245, true, (153497/500000)⟩, ⟨123, true, (345081/1000000)⟩, ⟨128, true, (146493/200000)⟩, ⟨124, true, (740379/1000000)⟩, ⟨18, true, (8767/12500)⟩, ⟨79, false, (515247/1000000)⟩, ⟨127, true, (17919/50000)⟩, ⟨457, true, (60497/500000)⟩, ⟨246, false, (4681/10000)⟩, ⟨679, true, (70097/500000)⟩, ⟨67, true, (10151/100000)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 34, 35, 37, 38, 39, 40, 41, 43, 45, 52, 53, 58, 59, 61, 64, 66, 67, 69, 71, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [17, 15, 59], ⟨568, true, (384857/1000000)⟩⟩, ⟨.polynomial 60, [30, 61, 60], ⟨168, true, (310057/1000000)⟩⟩, ⟨.polynomial 61, [61, 46, 28], ⟨689, true, (185401/500000)⟩⟩, ⟨.polynomial 108, [11, 14], ⟨248, true, (2057/10000)⟩⟩, ⟨.polynomial 109, [10, 44], ⟨579, true, (98599/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [61, 33, 32, 80, 79, 24, 4], ⟨567, true, (38033/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 22, 40, 80, 16, 41, 44], ⟨246, true, (37843/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 23, 41, 81, 37, 76, 48], ⟨267, true, (75153/500000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (75153/500000)⟩, ⟨246, true, (37843/100000)⟩, ⟨567, true, (38033/250000)⟩, ⟨579, true, (98599/500000)⟩, ⟨248, true, (2057/10000)⟩, ⟨689, true, (185401/500000)⟩, ⟨168, true, (310057/1000000)⟩, ⟨568, true, (384857/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [63, 24, 42, 82, 83, 50, 26], ⟨467, true, (61293/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,1, false⟩, [14, 38, 54, 43, 14], ⟨16, false, (28339/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [15, 39, 55, 44, 49, 37], ⟨68, true, (52323/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,9, false⟩, [16, 40, 56, 45, 84, 51], ⟨69, false, (237403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [65, 10, 1, 46, 65], ⟨68, false, (32997/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [66, 11, 2, 47, 22, 46, 35], ⟨469, true, (282883/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [67, 12, 3, 48, 20, 75, 38], ⟨569, true, (225497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [67, 12, 87, 4, 67], ⟨689, false, (574203/1000000)⟩⟩]
def state23 : List Endpoint := [⟨689, false, (574203/1000000)⟩, ⟨569, true, (225497/1000000)⟩, ⟨469, true, (282883/1000000)⟩, ⟨68, false, (32997/100000)⟩, ⟨69, false, (237403/1000000)⟩, ⟨68, true, (52323/250000)⟩, ⟨16, false, (28339/125000)⟩, ⟨467, true, (61293/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [67, 30, 84, 9, 12, 53], ⟨268, true, (33807/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [68, 31, 85, 10, 68], ⟨146, false, (81013/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [69, 32, 86, 11, 66, 19], ⟨168, false, (180103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [62, 10, 11, 89, 22, 52, 50], ⟨179, true, (90171/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [69, 35, 33, 89, 97, 94, 9], ⟨67, true, (13261/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [70, 36, 34, 90, 88, 6, 18], ⟨679, true, (16553/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,4, true⟩, [70, 20, 5, 90, 32, 79, 30], ⟨46, false, (42467/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [71, 21, 6, 91, 101, 62], ⟨16, true, (2261/20000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (2261/20000)⟩, ⟨46, false, (42467/200000)⟩, ⟨679, true, (16553/100000)⟩, ⟨67, true, (13261/125000)⟩, ⟨179, true, (90171/500000)⟩, ⟨168, false, (180103/500000)⟩, ⟨146, false, (81013/200000)⟩, ⟨268, true, (33807/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [72, 22, 7, 92, 75, 20], ⟨246, false, (428907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,5, true⟩, [73, 23, 8, 93, 75, 29], ⟨256, false, (185139/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [74, 24, 9, 94, 74], ⟨268, false, (17159/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [75, 25, 10, 95, 62, 47, 91], ⟨456, true, (192221/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,1, false⟩, [76, 26, 11, 96, 66, 29], ⟨146, true, (37689/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [77, 27, 12, 97, 32, 61], ⟨169, true, (28049/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [78, 90, 43, 71, 101, 32], ⟨378, true, (124539/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [79, 91, 44, 72, 66, 51, 95], ⟨457, true, (26349/200000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (26349/200000)⟩, ⟨378, true, (124539/1000000)⟩, ⟨169, true, (28049/200000)⟩, ⟨146, true, (37689/125000)⟩, ⟨456, true, (192221/1000000)⟩, ⟨268, false, (17159/40000)⟩, ⟨256, false, (185139/500000)⟩, ⟨246, false, (428907/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨457, true, (26349/200000)⟩, ⟨378, true, (124539/1000000)⟩, ⟨169, true, (28049/200000)⟩, ⟨146, true, (37689/125000)⟩, ⟨456, true, (192221/1000000)⟩, ⟨268, false, (17159/40000)⟩, ⟨256, false, (185139/500000)⟩, ⟨246, false, (428907/1000000)⟩, ⟨16, true, (2261/20000)⟩, ⟨46, false, (42467/200000)⟩, ⟨679, true, (16553/100000)⟩, ⟨67, true, (13261/125000)⟩, ⟨179, true, (90171/500000)⟩, ⟨168, false, (180103/500000)⟩, ⟨146, false, (81013/200000)⟩, ⟨268, true, (33807/100000)⟩, ⟨689, false, (574203/1000000)⟩, ⟨569, true, (225497/1000000)⟩, ⟨469, true, (282883/1000000)⟩, ⟨68, false, (32997/100000)⟩, ⟨69, false, (237403/1000000)⟩, ⟨68, true, (52323/250000)⟩, ⟨16, false, (28339/125000)⟩, ⟨467, true, (61293/500000)⟩, ⟨267, true, (75153/500000)⟩, ⟨246, true, (37843/100000)⟩, ⟨567, true, (38033/250000)⟩, ⟨579, true, (98599/500000)⟩, ⟨689, true, (185401/500000)⟩, ⟨168, true, (310057/1000000)⟩, ⟨568, true, (384857/1000000)⟩, ⟨468, true, (351241/1000000)⟩, ⟨148, true, (229119/1000000)⟩, ⟨129, true, (160453/500000)⟩, ⟨15, true, (430959/1000000)⟩, ⟨24, true, (168703/500000)⟩, ⟨38, true, (72447/500000)⟩, ⟨145, true, (70467/500000)⟩, ⟨279, true, (201001/1000000)⟩, ⟨57, true, (94059/500000)⟩, ⟨46, true, (138959/1000000)⟩, ⟨789, true, (17201/125000)⟩, ⟨27, true, (75703/500000)⟩, ⟨189, true, (18483/100000)⟩, ⟨123, true, (345081/1000000)⟩, ⟨128, true, (146493/200000)⟩, ⟨18, true, (8767/12500)⟩, ⟨389, false, (21338399822181/31375000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (8703173927819/31375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 39, 42, 44, 52, 53, 55, 57, 58, 62, 64, 68, 69, 71, 78, 79, 80, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [47, 41, 63, 1, 44, 45, 33], ⟨127, true, (15283/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [48, 42, 64, 2, 65, 30, 3], ⟨167, true, (32833/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,5, false⟩, [15, 59, 60, 0, 36, 73, 56], ⟨57, false, (14431/50000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,1, false⟩, [16, 60, 61, 1, 25, 56], ⟨17, false, (422701/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,6, false⟩, [17, 61, 62, 2, 12, 23], ⟨67, false, (32599/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [18, 62, 63, 3, 51, 26], ⟨78, true, (235117/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,9, false⟩, [19, 63, 64, 4, 76, 26, 58], ⟨79, false, (461181/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [20, 64, 65, 5, 73, 12], ⟨267, false, (91727/500000)⟩⟩]
def state26 : List Endpoint := [⟨267, false, (91727/500000)⟩, ⟨79, false, (461181/1000000)⟩, ⟨78, true, (235117/1000000)⟩, ⟨67, false, (32599/250000)⟩, ⟨17, false, (422701/1000000)⟩, ⟨57, false, (14431/50000)⟩, ⟨167, true, (32833/250000)⟩, ⟨127, true, (15283/40000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [21, 65, 66, 6, 53, 23], ⟨278, true, (69099/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [22, 66, 67, 7, 42, 74, 57], ⟨279, false, (158517/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,8, true⟩, [23, 67, 68, 8, 42, 41], ⟨478, true, (1873/12500)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [24, 68, 69, 9, 71, 41], ⟨578, true, (170983/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,6, true⟩, [25, 69, 70, 10, 25], ⟨167, false, (87103/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 1,8, false⟩, [26, 70, 71, 11, 26], ⟨178, false, (67937/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 6,9, false⟩, [27, 71, 72, 12, 16, 30], ⟨679, false, (60373/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 8,9, false⟩, [28, 72, 73, 13, 58, 43], ⟨789, true, (4483/31250)⟩⟩]
def state27 : List Endpoint := [⟨789, true, (4483/31250)⟩, ⟨679, false, (60373/250000)⟩, ⟨178, false, (67937/500000)⟩, ⟨167, false, (87103/500000)⟩, ⟨578, true, (170983/1000000)⟩, ⟨478, true, (1873/12500)⟩, ⟨279, false, (158517/500000)⟩, ⟨278, true, (69099/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [27, 73], ⟨18, true, (352969/500000)⟩⟩, ⟨.polynomial 70, [89, 11, 6], ⟨48, true, (477957/1000000)⟩⟩, ⟨.polynomial 110, [58, 87, 36], ⟨49, true, (257421/500000)⟩⟩, ⟨.polynomial 71, [58, 13, 7], ⟨58, true, (297109/500000)⟩⟩, ⟨.polynomial 72, [91, 89, 37], ⟨59, true, (411497/1000000)⟩⟩, ⟨.polynomial 73, [29, 32, 19], ⟨17, true, (35047/100000)⟩⟩, ⟨.polynomial 3, [75, 30, 51], ⟨68, false, (164941/500000)⟩⟩, ⟨.polynomial 74, [76, 1, 81], ⟨78, false, (309519/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, false, (309519/1000000)⟩, ⟨68, false, (164941/500000)⟩, ⟨17, true, (35047/100000)⟩, ⟨59, true, (411497/1000000)⟩, ⟨58, true, (297109/500000)⟩, ⟨49, true, (257421/500000)⟩, ⟨48, true, (477957/1000000)⟩, ⟨18, true, (352969/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 111, [35, 93, 34], ⟨79, true, (182309/500000)⟩⟩, ⟨.polynomial 112, [19, 0, 9], ⟨89, true, (743191/1000000)⟩⟩, ⟨.polynomial 76, [94, 93, 26], ⟨245, true, (63549/200000)⟩⟩, ⟨.polynomial 4, [52, 93, 30], ⟨124, true, (386471/500000)⟩⟩, ⟨.polynomial 5, [79, 96, 27], ⟨147, false, (20071/50000)⟩⟩, ⟨.polynomial 78, [28, 20, 87], ⟨128, true, (751471/1000000)⟩⟩, ⟨.polynomial 78, [79, 29, 88], ⟨278, false, (356957/1000000)⟩⟩, ⟨.polynomial 79, [97, 96, 33], ⟨129, true, (65249/200000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (65249/200000)⟩, ⟨278, false, (356957/1000000)⟩, ⟨128, true, (751471/1000000)⟩, ⟨147, false, (20071/50000)⟩, ⟨124, true, (386471/500000)⟩, ⟨245, true, (63549/200000)⟩, ⟨89, true, (743191/1000000)⟩, ⟨79, true, (182309/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨129, true, (65249/200000)⟩, ⟨278, false, (356957/1000000)⟩, ⟨128, true, (751471/1000000)⟩, ⟨147, false, (20071/50000)⟩, ⟨124, true, (386471/500000)⟩, ⟨245, true, (63549/200000)⟩, ⟨89, true, (743191/1000000)⟩, ⟨79, true, (182309/500000)⟩, ⟨78, false, (309519/1000000)⟩, ⟨68, false, (164941/500000)⟩, ⟨17, true, (35047/100000)⟩, ⟨59, true, (411497/1000000)⟩, ⟨58, true, (297109/500000)⟩, ⟨49, true, (257421/500000)⟩, ⟨48, true, (477957/1000000)⟩, ⟨18, true, (352969/500000)⟩, ⟨789, true, (4483/31250)⟩, ⟨679, false, (60373/250000)⟩, ⟨178, false, (67937/500000)⟩, ⟨167, false, (87103/500000)⟩, ⟨578, true, (170983/1000000)⟩, ⟨478, true, (1873/12500)⟩, ⟨279, false, (158517/500000)⟩, ⟨278, true, (69099/250000)⟩, ⟨267, false, (91727/500000)⟩, ⟨79, false, (461181/1000000)⟩, ⟨78, true, (235117/1000000)⟩, ⟨67, false, (32599/250000)⟩, ⟨17, false, (422701/1000000)⟩, ⟨57, false, (14431/50000)⟩, ⟨167, true, (32833/250000)⟩, ⟨127, true, (15283/40000)⟩, ⟨456, true, (192221/1000000)⟩, ⟨268, false, (17159/40000)⟩, ⟨256, false, (185139/500000)⟩, ⟨246, false, (428907/1000000)⟩, ⟨16, true, (2261/20000)⟩, ⟨46, false, (42467/200000)⟩, ⟨679, true, (16553/100000)⟩, ⟨67, true, (13261/125000)⟩, ⟨179, true, (90171/500000)⟩, ⟨146, false, (81013/200000)⟩, ⟨467, true, (61293/500000)⟩, ⟨267, true, (75153/500000)⟩, ⟨246, true, (37843/100000)⟩, ⟨567, true, (38033/250000)⟩, ⟨579, true, (98599/500000)⟩, ⟨24, true, (168703/500000)⟩, ⟨38, true, (72447/500000)⟩, ⟨145, true, (70467/500000)⟩, ⟨279, true, (201001/1000000)⟩, ⟨27, true, (75703/500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 55, 56, 57, 58, 59, 67, 68, 69, 70, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 113, [23, 50, 16], ⟨289, true, (620853/1000000)⟩⟩, ⟨.polynomial 81, [43, 22, 62], ⟨468, true, (182713/500000)⟩⟩, ⟨.polynomial 114, [47, 22, 63], ⟨568, true, (83223/200000)⟩⟩, ⟨.polynomial 82, [33, 65, 64], ⟨168, true, (79333/250000)⟩⟩, ⟨.polynomial 83, [65, 42, 20], ⟨689, true, (200993/500000)⟩⟩, ⟨.polynomial 84, [80, 11, 78, 53, 65], ⟨28, true, (132423/1000000)⟩⟩, ⟨.polynomial 115, [0, 17, 79, 18, 62], ⟨25, true, (251317/1000000)⟩⟩, ⟨.polynomial 116, [58, 77, 80, 46, 32], ⟨26, true, (94711/1000000)⟩⟩]
def state30 : List Endpoint := [⟨26, true, (94711/1000000)⟩, ⟨25, true, (251317/1000000)⟩, ⟨28, true, (132423/1000000)⟩, ⟨689, true, (200993/500000)⟩, ⟨168, true, (79333/250000)⟩, ⟨568, true, (83223/200000)⟩, ⟨468, true, (182713/500000)⟩, ⟨289, true, (620853/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 117, [45, 37, 80, 79, 47], ⟨45, false, (248073/500000)⟩⟩, ⟨.polynomial 85, [45, 35, 24, 48, 37], ⟨68, true, (48011/200000)⟩⟩, ⟨.polynomial 118, [65, 11, 79, 12, 41], ⟨248, false, (635959/1000000)⟩⟩, ⟨.polynomial 119, [25, 75, 24, 76, 2], ⟨489, true, (37219/200000)⟩⟩, ⟨.polynomial 86, [24, 76, 23, 77, 3], ⟨589, true, (47129/250000)⟩⟩, ⟨.polynomial 120, [5, 45, 84, 57, 47], ⟨46, true, (72107/500000)⟩⟩, ⟨.polynomial 120, [6, 46, 85, 58, 51], ⟨256, true, (125743/500000)⟩⟩, ⟨.polynomial 121, [7, 11, 5, 82, 48], ⟨16, true, (15263/125000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (15263/125000)⟩, ⟨256, true, (125743/500000)⟩, ⟨46, true, (72107/500000)⟩, ⟨589, true, (47129/250000)⟩, ⟨489, true, (37219/200000)⟩, ⟨248, false, (635959/1000000)⟩, ⟨68, true, (48011/200000)⟩, ⟨45, false, (248073/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 122, [55, 82, 86, 59, 33], ⟨26, true, (49369/500000)⟩⟩, ⟨.polynomial 18, [1, 78, 56, 13, 36], ⟨68, true, (129217/500000)⟩⟩, ⟨.polynomial 18, [2, 79, 57, 14, 27], ⟨167, true, (5459/40000)⟩⟩, ⟨.polynomial 123, [63, 0, 86, 61, 60], ⟨267, true, (31129/200000)⟩⟩, ⟨.polynomial 123, [44, 61, 87, 62, 64], ⟨167, false, (166241/1000000)⟩⟩, ⟨.polynomial 87, [65, 17, 88, 19, 62], ⟨268, true, (76073/200000)⟩⟩, ⟨.polynomial 124, [66, 83, 0, 64, 46], ⟨468, true, (89201/200000)⟩⟩, ⟨.polynomial 125, [8, 19, 90, 20, 56], ⟨156, true, (276247/1000000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (276247/1000000)⟩, ⟨468, true, (89201/200000)⟩, ⟨268, true, (76073/200000)⟩, ⟨167, false, (166241/1000000)⟩, ⟨267, true, (31129/200000)⟩, ⟨167, true, (5459/40000)⟩, ⟨68, true, (129217/500000)⟩, ⟨26, true, (49369/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 19, [91, 19, 90, 20, 57], ⟨169, true, (31189/200000)⟩⟩, ⟨.polynomial 20, [97, 56, 35, 94, 28], ⟨27, true, (84857/500000)⟩⟩, ⟨.polynomial 126, [0, 72, 33, 94, 48], ⟨57, true, (106261/500000)⟩⟩, ⟨.polynomial 88, [37, 88, 66, 89, 6], ⟨78, true, (255411/1000000)⟩⟩, ⟨.polynomial 88, [38, 89, 67, 90, 36], ⟨167, true, (6859/50000)⟩⟩, ⟨.polynomial 127, [1, 69, 36, 91, 57], ⟨789, true, (18919/100000)⟩⟩, ⟨.polynomial 128, [69, 0, 37, 91, 38], ⟨679, true, (109/625)⟩⟩, ⟨.polynomial 129, [100, 2, 62, 73, 55], ⟨147, true, (20303/62500)⟩⟩]
def state33 : List Endpoint := [⟨147, true, (20303/62500)⟩, ⟨679, true, (109/625)⟩, ⟨789, true, (18919/100000)⟩, ⟨167, true, (6859/50000)⟩, ⟨78, true, (255411/1000000)⟩, ⟨57, true, (106261/500000)⟩, ⟨27, true, (84857/500000)⟩, ⟨169, true, (31189/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨147, true, (20303/62500)⟩, ⟨679, true, (109/625)⟩, ⟨167, true, (6859/50000)⟩, ⟨78, true, (255411/1000000)⟩, ⟨57, true, (106261/500000)⟩, ⟨27, true, (84857/500000)⟩, ⟨169, true, (31189/200000)⟩, ⟨156, true, (276247/1000000)⟩, ⟨468, true, (89201/200000)⟩, ⟨268, true, (76073/200000)⟩, ⟨167, false, (166241/1000000)⟩, ⟨267, true, (31129/200000)⟩, ⟨68, true, (129217/500000)⟩, ⟨26, true, (49369/500000)⟩, ⟨16, true, (15263/125000)⟩, ⟨46, true, (72107/500000)⟩, ⟨589, true, (47129/250000)⟩, ⟨489, true, (37219/200000)⟩, ⟨248, false, (635959/1000000)⟩, ⟨25, true, (251317/1000000)⟩, ⟨168, true, (79333/250000)⟩, ⟨289, true, (620853/1000000)⟩, ⟨129, true, (65249/200000)⟩, ⟨278, false, (356957/1000000)⟩, ⟨128, true, (751471/1000000)⟩, ⟨147, false, (20071/50000)⟩, ⟨124, true, (386471/500000)⟩, ⟨245, true, (63549/200000)⟩, ⟨89, true, (743191/1000000)⟩, ⟨79, true, (182309/500000)⟩, ⟨78, false, (309519/1000000)⟩, ⟨68, false, (164941/500000)⟩, ⟨59, true, (411497/1000000)⟩, ⟨49, true, (257421/500000)⟩, ⟨178, false, (67937/500000)⟩, ⟨279, false, (158517/500000)⟩, ⟨267, false, (91727/500000)⟩, ⟨67, false, (32599/250000)⟩, ⟨17, false, (422701/1000000)⟩, ⟨127, true, (15283/40000)⟩, ⟨268, false, (17159/40000)⟩, ⟨256, false, (185139/500000)⟩, ⟨246, false, (428907/1000000)⟩, ⟨46, false, (42467/200000)⟩, ⟨67, true, (13261/125000)⟩, ⟨179, true, (90171/500000)⟩, ⟨146, false, (81013/200000)⟩, ⟨467, true, (61293/500000)⟩, ⟨246, true, (37843/100000)⟩, ⟨567, true, (38033/250000)⟩, ⟨579, true, (98599/500000)⟩, ⟨24, true, (168703/500000)⟩, ⟨145, true, (70467/500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 25, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 50, 54, 56, 59, 60, 63, 65, 66, 67, 69, 71, 72, 73, 74, 76, 77, 78, 79, 81, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 129, [36, 25, 69, 2, 39], ⟨467, false, (19919/125000)⟩⟩, ⟨.polynomial 130, [69, 46, 40, 51, 36], ⟨157, true, (72639/250000)⟩⟩, ⟨.polynomial 131, [41, 63, 13, 64, 12], ⟨278, true, (18801/62500)⟩⟩, ⟨.polynomial 131, [42, 64, 14, 65, 26], ⟨167, true, (28019/200000)⟩⟩, ⟨.polynomial 132, [4, 65, 51, 66, 14], ⟨478, true, (250307/1000000)⟩⟩, ⟨.polynomial 133, [3, 66, 54, 67, 15], ⟨578, true, (61913/250000)⟩⟩, ⟨.polynomial 134, [68, 7, 51, 67, 16], ⟨789, true, (49613/250000)⟩⟩, ⟨.polynomial 135, [31, 2, 25, 41, 30], ⟨148, true, (2279/8000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (2279/8000)⟩, ⟨789, true, (49613/250000)⟩, ⟨578, true, (61913/250000)⟩, ⟨478, true, (250307/1000000)⟩, ⟨167, true, (28019/200000)⟩, ⟨278, true, (18801/62500)⟩, ⟨157, true, (72639/250000)⟩, ⟨467, false, (19919/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 136, [69, 59, 5, 23, 17, 80, 44], ⟨48, true, (300169/500000)⟩⟩, ⟨.polynomial 137, [76, 13, 5, 28, 48, 80, 45], ⟨15, true, (493343/1000000)⟩⟩, ⟨.polynomial 138, [71, 0, 72, 81, 30, 14, 20], ⟨58, true, (733693/1000000)⟩⟩, ⟨.polynomial 138, [21, 70, 72, 1, 73, 82, 31], ⟨57, false, (71833/250000)⟩⟩, ⟨.polynomial 30, [39, 26, 64, 25, 38, 83, 67], ⟨46, true, (150529/1000000)⟩⟩, ⟨.polynomial 139, [81, 25, 7, 26, 10, 84, 50], ⟨258, true, (58639/100000)⟩⟩, ⟨.polynomial 140, [0, 84, 30, 27, 35, 85, 45], ⟨259, true, (39677/100000)⟩⟩, ⟨.polynomial 141, [67, 27, 7, 86, 80, 29, 58], ⟨158, true, (349783/1000000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (349783/1000000)⟩, ⟨259, true, (39677/100000)⟩, ⟨258, true, (58639/100000)⟩, ⟨46, true, (150529/1000000)⟩, ⟨57, false, (71833/250000)⟩, ⟨58, true, (733693/1000000)⟩, ⟨15, true, (493343/1000000)⟩, ⟨48, true, (300169/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [81, 86, 33, 87, 80, 28, 59], ⟨589, true, (23543/100000)⟩⟩, ⟨.polynomial 142, [44, 46, 81, 22, 2, 89, 5], ⟨249, true, (586563/1000000)⟩⟩, ⟨.polynomial 143, [85, 21, 38, 23, 42, 62, 58], ⟨17, true, (9169/25000)⟩⟩, ⟨.polynomial 144, [71, 22, 3, 91, 84, 0, 7], ⟨148, true, (178599/500000)⟩⟩, ⟨.polynomial 93, [85, 49, 3, 92, 84, 23, 8], ⟨489, true, (69221/250000)⟩⟩, ⟨.polynomial 145, [78, 77, 12, 43, 0, 94, 45], ⟨49, false, (36371/50000)⟩⟩, ⟨.polynomial 95, [11, 44, 5, 95, 54, 46, 79], ⟨125, true, (650873/1000000)⟩⟩, ⟨.polynomial 146, [12, 89, 6, 36, 55, 32, 80], ⟨256, true, (282943/1000000)⟩⟩]
def state36 : List Endpoint := [⟨256, true, (282943/1000000)⟩, ⟨125, true, (650873/1000000)⟩, ⟨49, false, (36371/50000)⟩, ⟨489, true, (69221/250000)⟩, ⟨148, true, (178599/500000)⟩, ⟨17, true, (9169/25000)⟩, ⟨249, true, (586563/1000000)⟩, ⟨589, true, (23543/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 147, [76, 90, 87, 72, 88, 91, 65], ⟨149, true, (76901/500000)⟩⟩, ⟨.polynomial 148, [5, 91, 4, 92, 0, 34, 67], ⟨189, true, (273883/1000000)⟩⟩, ⟨.polynomial 149, [90, 31, 58, 95, 59, 94, 61], ⟨45, true, (4019/12500)⟩⟩, ⟨.polynomial 150, [34, 32, 41, 95, 98, 66, 63], ⟨15, true, (102229/200000)⟩⟩, ⟨.polynomial 151, [87, 64, 99, 25, 40, 96, 33], ⟨568, false, (640997/1000000)⟩⟩, ⟨.polynomial 96, [12, 34, 57, 97, 61, 26, 88], ⟨279, true, (265669/1000000)⟩⟩, ⟨.polynomial 97, [93, 99, 5, 98, 94, 69, 65], ⟨145, true, (184477/1000000)⟩⟩, ⟨.polynomial 152, [92, 53, 93, 97, 51, 1, 84], ⟨167, true, (35167/250000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (35167/250000)⟩, ⟨145, true, (184477/1000000)⟩, ⟨279, true, (265669/1000000)⟩, ⟨568, false, (640997/1000000)⟩, ⟨15, true, (102229/200000)⟩, ⟨45, true, (4019/12500)⟩, ⟨189, true, (273883/1000000)⟩, ⟨149, true, (76901/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨167, true, (35167/250000)⟩, ⟨145, true, (184477/1000000)⟩, ⟨568, false, (640997/1000000)⟩, ⟨15, true, (102229/200000)⟩, ⟨45, true, (4019/12500)⟩, ⟨189, true, (273883/1000000)⟩, ⟨149, true, (76901/500000)⟩, ⟨256, true, (282943/1000000)⟩, ⟨125, true, (650873/1000000)⟩, ⟨49, false, (36371/50000)⟩, ⟨489, true, (69221/250000)⟩, ⟨17, true, (9169/25000)⟩, ⟨249, true, (586563/1000000)⟩, ⟨259, true, (39677/100000)⟩, ⟨46, true, (150529/1000000)⟩, ⟨48, true, (300169/500000)⟩, ⟨789, true, (49613/250000)⟩, ⟨478, true, (250307/1000000)⟩, ⟨278, true, (18801/62500)⟩, ⟨467, false, (19919/125000)⟩, ⟨78, true, (255411/1000000)⟩, ⟨169, true, (31189/200000)⟩, ⟨156, true, (276247/1000000)⟩, ⟨468, true, (89201/200000)⟩, ⟨268, true, (76073/200000)⟩, ⟨26, true, (49369/500000)⟩, ⟨16, true, (15263/125000)⟩, ⟨168, true, (79333/250000)⟩, ⟨129, true, (65249/200000)⟩, ⟨278, false, (356957/1000000)⟩, ⟨128, true, (751471/1000000)⟩, ⟨147, false, (20071/50000)⟩, ⟨124, true, (386471/500000)⟩, ⟨245, true, (63549/200000)⟩, ⟨89, true, (743191/1000000)⟩, ⟨78, false, (309519/1000000)⟩, ⟨59, true, (411497/1000000)⟩, ⟨279, false, (158517/500000)⟩, ⟨17, false, (422701/1000000)⟩, ⟨127, true, (15283/40000)⟩, ⟨268, false, (17159/40000)⟩, ⟨67, true, (13261/125000)⟩, ⟨179, true, (90171/500000)⟩, ⟨146, false, (81013/200000)⟩, ⟨467, true, (61293/500000)⟩, ⟨246, true, (37843/100000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 23, 25, 27, 29, 31, 35, 38, 39, 40, 41, 45, 46, 52, 54, 55, 56, 57, 58, 59, 60, 62, 64, 67, 70, 71, 72, 76, 77, 78, 79, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 153, [11, 57, 54, 4, 20, 1, 50], ⟨457, true, (73791/500000)⟩⟩, ⟨.polynomial 98, [60, 58, 28, 34, 25, 2, 47], ⟨456, true, (43183/200000)⟩⟩, ⟨.polynomial 154, [9, 66, 65, 63, 27, 1, 21], ⟨25, true, (6217/20000)⟩⟩, ⟨.polynomial 36, [62, 20, 30, 64, 33, 47, 43], ⟨147, true, (67561/200000)⟩⟩, ⟨.polynomial 155, [19, 59, 14, 7, 38, 5, 13], ⟨158, true, (45979/100000)⟩⟩, ⟨.polynomial 156, [9, 5, 4, 31, 69, 27, 48], ⟨57, true, (109783/500000)⟩⟩, ⟨.polynomial 157, [55, 49, 21, 27, 16, 32, 33], ⟨49, false, (358629/500000)⟩⟩, ⟨.polynomial 158, [11, 49, 63, 18, 43, 3, 0], ⟨157, true, (80549/250000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (80549/250000)⟩, ⟨49, false, (358629/500000)⟩, ⟨57, true, (109783/500000)⟩, ⟨158, true, (45979/100000)⟩, ⟨147, true, (67561/200000)⟩, ⟨25, true, (6217/20000)⟩, ⟨456, true, (43183/200000)⟩, ⟨457, true, (73791/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [5, 35, 71, 38, 33, 3, 58], ⟨256, true, (56821/200000)⟩⟩, ⟨.polynomial 39, [72, 14, 71, 4, 45, 36, 59], ⟨569, true, (264031/1000000)⟩⟩, ⟨.polynomial 159, [16, 34, 38, 33, 22, 37, 58], ⟨689, true, (445117/1000000)⟩⟩, ⟨.polynomial 160, [48, 13, 71, 0, 24, 64, 35], ⟨579, false, (82107/250000)⟩⟩, ⟨.polynomial 161, [16, 1, 69, 74, 27, 2, 63], ⟨469, true, (35399/100000)⟩⟩, ⟨.polynomial 162, [5, 71, 52, 3, 73, 34, 60], ⟨679, true, (175597/1000000)⟩⟩, ⟨.polynomial 163, [18, 68, 15, 34, 17, 31, 66], ⟨578, true, (136099/500000)⟩⟩, ⟨.polynomial 164, [78, 31, 77, 0, 51, 68, 50], ⟨569, true, (53011/200000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (53011/200000)⟩, ⟨578, true, (136099/500000)⟩, ⟨679, true, (175597/1000000)⟩, ⟨469, true, (35399/100000)⟩, ⟨579, false, (82107/250000)⟩, ⟨689, true, (445117/1000000)⟩, ⟨569, true, (264031/1000000)⟩, ⟨256, true, (56821/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨569, true, (53011/200000)⟩, ⟨679, true, (175597/1000000)⟩, ⟨469, true, (35399/100000)⟩, ⟨579, false, (82107/250000)⟩, ⟨256, true, (56821/200000)⟩, ⟨57, true, (109783/500000)⟩, ⟨456, true, (43183/200000)⟩, ⟨167, true, (35167/250000)⟩, ⟨145, true, (184477/1000000)⟩, ⟨149, true, (76901/500000)⟩, ⟨125, true, (650873/1000000)⟩, ⟨249, true, (586563/1000000)⟩, ⟨46, true, (150529/1000000)⟩, ⟨478, true, (250307/1000000)⟩, ⟨278, true, (18801/62500)⟩, ⟨78, true, (255411/1000000)⟩, ⟨16, true, (15263/125000)⟩, ⟨129, true, (65249/200000)⟩, ⟨278, false, (356957/1000000)⟩, ⟨147, false, (20071/50000)⟩, ⟨124, true, (386471/500000)⟩, ⟨245, true, (63549/200000)⟩, ⟨17, false, (422701/1000000)⟩, ⟨67, true, (13261/125000)⟩, ⟨146, false, (81013/200000)⟩, ⟨246, true, (37843/100000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 2, 3, 4, 7, 10, 14, 16, 17, 22, 24, 28, 30, 33, 34, 36, 42, 44, 45, 47, 48, 49, 54, 57, 59, 61, 62, 64, 65, 66, 69, 70, 71, 72, 74, 75, 78, 79, 80] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 101, [21, 31, 8, 14, 10, 13, 27], ⟨578, true, (141451/500000)⟩⟩, ⟨.polynomial 42, [21, 31, 36, 14, 26, 32, 19], ⟨146, true, (365187/1000000)⟩⟩, ⟨.polynomial 42, [22, 32, 37, 15, 27, 33, 26], ⟨278, true, (64363/200000)⟩⟩, ⟨.polynomial 165, [12, 0, 20, 16, 14, 34, 30], ⟨789, true, (339/1600)⟩⟩, ⟨.polynomial 166, [14, 34, 39, 3, 8, 35, 22], ⟨156, true, (317301/1000000)⟩⟩, ⟨.polynomial 167, [40, 1, 39, 36, 22, 35, 23], ⟨169, true, (164429/1000000)⟩⟩, ⟨.polynomial 168, [14, 36, 1, 19, 12, 37, 30], ⟨578, true, (36/125)⟩⟩, ⟨.polynomial 169, [1, 20, 9, 38, 16, 37, 31], ⟨789, true, (218193/1000000)⟩⟩]
def state40 : List Endpoint := [⟨789, true, (218193/1000000)⟩, ⟨578, true, (36/125)⟩, ⟨169, true, (164429/1000000)⟩, ⟨156, true, (317301/1000000)⟩, ⟨789, true, (339/1600)⟩, ⟨278, true, (64363/200000)⟩, ⟨146, true, (365187/1000000)⟩, ⟨578, true, (141451/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 170, [46, 30, 27], ⟨14, false, (731121/1000000)⟩⟩, ⟨.polynomial 47, [46, 45, 9], ⟨59, true, (90211/200000)⟩⟩, ⟨.polynomial 48, [15, 25, 3], ⟨58, true, (762977/1000000)⟩⟩, ⟨.polynomial 171, [34, 47, 12], ⟨79, true, (74937/200000)⟩⟩, ⟨.polynomial 51, [27, 0, 4], ⟨89, true, (848289/1000000)⟩⟩, ⟨.polynomial 51, [28, 41, 5], ⟨79, false, (402891/1000000)⟩⟩, ⟨.polynomial 51, [29, 2, 42], ⟨789, false, (246399/1000000)⟩⟩, ⟨.polynomial 57, [50, 49, 9], ⟨129, true, (350429/1000000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (350429/1000000)⟩, ⟨789, false, (246399/1000000)⟩, ⟨79, false, (402891/1000000)⟩, ⟨89, true, (848289/1000000)⟩, ⟨79, true, (74937/200000)⟩, ⟨58, true, (762977/1000000)⟩, ⟨59, true, (90211/200000)⟩, ⟨14, false, (731121/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 172, [42, 13, 47], ⟨127, false, (417217/1000000)⟩⟩, ⟨.polynomial 60, [24, 48, 47], ⟨168, true, (81667/250000)⟩⟩, ⟨.polynomial 109, [21, 4], ⟨59, false, (541811/1000000)⟩⟩, ⟨.polynomial 173, [3, 2], ⟨179, true, (207511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [11, 18, 36, 32, 10, 53, 52], ⟨569, true, (67961/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [2, 0, 57, 58, 10, 8], ⟨68, true, (34571/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,1, false⟩, [51, 4, 0, 38, 51], ⟨16, false, (149753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [52, 5, 1, 39, 11, 3, 8], ⟨679, true, (189763/1000000)⟩⟩]
def state42 : List Endpoint := [⟨679, true, (189763/1000000)⟩, ⟨16, false, (149753/1000000)⟩, ⟨68, true, (34571/125000)⟩, ⟨569, true, (67961/250000)⟩, ⟨179, true, (207511/1000000)⟩, ⟨59, false, (541811/1000000)⟩, ⟨168, true, (81667/250000)⟩, ⟨127, false, (417217/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨79, false, (402891/1000000)⟩, ⟨679, true, (189763/1000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (13261/125000)⟩, ⟨16, false, (149753/1000000)⟩, ⟨167, true, (35167/250000)⟩, ⟨169, true, (164429/1000000)⟩]
def zeroTest : BaryTest := ⟨(0,7,9),6,1,6,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-5957093/402891000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate42 (⟨79, false, (402891/1000000)⟩) (by decide +kernel), hstate42 (⟨679, true, (189763/1000000)⟩) (by decide +kernel), hstate42 (⟨69, true, (93/1000)⟩) (by decide +kernel), hstate42 (⟨67, true, (13261/125000)⟩) (by decide +kernel), hstate42 (⟨16, false, (149753/1000000)⟩) (by decide +kernel), hstate42 (⟨167, true, (35167/250000)⟩) (by decide +kernel), hstate42 (⟨169, true, (164429/1000000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmppmmmpp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppp
