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

/-! The scalar contradiction of the HA/RE route BoundsRpmppmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmmppm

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

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,4,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (29616111/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2071288247/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,1) true (52147477439/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52147477439/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((29616111/50200000))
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
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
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
    cap_seed hs (0,2,4) true (83259305228999/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((83259305228999/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 59, 66, 65, 16], ⟨25, true, (52503/250000)⟩⟩, ⟨.polynomial 1, [53, 38, 51, 40, 14], ⟨138, true, (101571/1000000)⟩⟩, ⟨.polynomial 2, [64, 49, 63, 50, 23], ⟨147, true, (136397/1000000)⟩⟩, ⟨.polynomial 3, [51, 36, 47, 42, 14], ⟨146, true, (3201/20000)⟩⟩, ⟨.polynomial 4, [50, 37, 48, 40, 15], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 5, [57, 30, 47, 41, 12], ⟨139, true, (104941/500000)⟩⟩, ⟨.polynomial 6, [54, 31, 48, 37, 13], ⟨149, true, (23921/200000)⟩⟩, ⟨.polynomial 7, [59, 67, 40, 6, 51, 72, 22], ⟨236, true, (143543/1000000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (143543/1000000)⟩, ⟨149, true, (23921/200000)⟩, ⟨139, true, (104941/500000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (3201/20000)⟩, ⟨147, true, (136397/1000000)⟩, ⟨138, true, (101571/1000000)⟩, ⟨25, true, (52503/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 66, 44, 75, 60, 68, 15], ⟨36, true, (61103/500000)⟩⟩, ⟨.polynomial 9, [58, 67, 40, 76, 57, 69, 16], ⟨46, true, (123199/1000000)⟩⟩, ⟨.polynomial 10, [59, 66, 41, 76, 58, 69, 17], ⟨49, true, (306903/1000000)⟩⟩, ⟨.polynomial 11, [72, 45, 65, 51, 0, 46, 29], ⟨479, true, (2537/25000)⟩⟩, ⟨.polynomial 12, [72, 6, 67, 48, 71, 45, 29], ⟨569, true, (5741/40000)⟩⟩, ⟨.polynomial 13, [61, 45, 6, 64, 55, 51, 21], ⟨137, true, (11593/100000)⟩⟩, ⟨.polynomial 14, [83, 36, 61, 71, 75, 57, 15], ⟨27, true, (6461/62500)⟩⟩, ⟨.polynomial 15, [64, 38, 46, 56, 63, 2, 22], ⟨469, true, (165561/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (165561/1000000)⟩, ⟨27, true, (6461/62500)⟩, ⟨137, true, (11593/100000)⟩, ⟨569, true, (5741/40000)⟩, ⟨479, true, (2537/25000)⟩, ⟨49, true, (306903/1000000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨36, true, (61103/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 77, 63], ⟨24, true, (9043/31250)⟩⟩, ⟨.polynomial 17, [8, 75, 50], ⟨13, true, (154103/500000)⟩⟩, ⟨.polynomial 18, [8, 76, 14], ⟨14, true, (376249/1000000)⟩⟩, ⟨.polynomial 19, [9, 74, 3], ⟨49, true, (1193/3125)⟩⟩, ⟨.polynomial 20, [80, 78, 15], ⟨15, true, (62079/200000)⟩⟩, ⟨.polynomial 21, [81, 76, 8], ⟨59, true, (13181/40000)⟩⟩, ⟨.polynomial 22, [14, 66, 55], ⟨123, true, (329543/1000000)⟩⟩, ⟨.polynomial 23, [32, 67, 19], ⟨246, false, (124689/200000)⟩⟩]
def state2 : List Endpoint := [⟨246, false, (124689/200000)⟩, ⟨123, true, (329543/1000000)⟩, ⟨59, true, (13181/40000)⟩, ⟨15, true, (62079/200000)⟩, ⟨49, true, (1193/3125)⟩, ⟨14, true, (376249/1000000)⟩, ⟨13, true, (154103/500000)⟩, ⟨24, true, (9043/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [33, 71, 21], ⟨127, false, (323549/500000)⟩⟩, ⟨.polynomial 25, [63, 57, 13], ⟨349, true, (7187/25000)⟩⟩, ⟨.polynomial 26, [23, 52, 48], ⟨148, true, (322397/1000000)⟩⟩, ⟨.polynomial 27, [9, 41], ⟨37, true, (4077/31250)⟩⟩, ⟨.polynomial 28, [55, 4], ⟨248, true, (108969/1000000)⟩⟩, ⟨.polynomial 29, [6, 4], ⟨237, true, (12109/100000)⟩⟩, ⟨.polynomial 30, [78, 35], ⟨249, true, (368857/1000000)⟩⟩, ⟨.polynomial 31, [10], ⟨13, true, (62079/200000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (62079/200000)⟩, ⟨249, true, (368857/1000000)⟩, ⟨237, true, (12109/100000)⟩, ⟨248, true, (108969/1000000)⟩, ⟨37, true, (4077/31250)⟩, ⟨148, true, (322397/1000000)⟩, ⟨349, true, (7187/25000)⟩, ⟨127, false, (323549/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [53, 79, 93, 17, 13, 80], ⟨147, true, (15003/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [54, 80, 94, 18, 13, 2], ⟨479, true, (105223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [55, 81, 95, 19, 90, 76, 27], ⟨179, true, (123219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 76, 90, 102, 100, 88, 69], ⟨356, true, (65491/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [56, 77, 91, 103, 99, 85, 64], ⟨456, true, (18083/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [56, 75, 98, 9, 16, 73, 68], ⟨157, true, (1903/10000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [57, 76, 99, 10, 98, 2, 1], ⟨567, true, (7973/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [58, 77, 100, 11, 17, 73, 67], ⟨579, true, (35147/250000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (35147/250000)⟩, ⟨567, true, (7973/62500)⟩, ⟨157, true, (1903/10000)⟩, ⟨456, true, (18083/125000)⟩, ⟨356, true, (65491/200000)⟩, ⟨179, true, (123219/1000000)⟩, ⟨479, true, (105223/1000000)⟩, ⟨147, true, (15003/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 73, 98, 31, 20, 14, 33], ⟨469, true, (180201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [58, 74, 99, 32, 19, 75, 66], ⟨569, true, (76269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [59, 75, 100, 33, 96, 74, 7], ⟨679, true, (31201/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [58, 38, 101, 103, 113, 96, 20], ⟨236, true, (152541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 39, 102, 104, 27, 93, 92], ⟨246, true, (339433/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [60, 40, 103, 105, 106, 75, 12], ⟨467, true, (25259/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [58, 81, 91, 16, 88, 40, 71], ⟨179, true, (16301/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [57, 77, 92, 94, 114, 37, 107], ⟨67, true, (9707/100000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (9707/100000)⟩, ⟨179, true, (16301/125000)⟩, ⟨467, true, (25259/250000)⟩, ⟨246, true, (339433/1000000)⟩, ⟨236, true, (152541/1000000)⟩, ⟨679, true, (31201/250000)⟩, ⟨569, true, (76269/500000)⟩, ⟨469, true, (180201/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨67, true, (9707/100000)⟩, ⟨179, true, (16301/125000)⟩, ⟨467, true, (25259/250000)⟩, ⟨246, true, (339433/1000000)⟩, ⟨236, true, (152541/1000000)⟩, ⟨679, true, (31201/250000)⟩, ⟨569, true, (76269/500000)⟩, ⟨469, true, (180201/1000000)⟩, ⟨579, true, (35147/250000)⟩, ⟨567, true, (7973/62500)⟩, ⟨157, true, (1903/10000)⟩, ⟨479, true, (105223/1000000)⟩, ⟨147, true, (15003/100000)⟩, ⟨13, true, (62079/200000)⟩, ⟨248, true, (108969/1000000)⟩, ⟨148, true, (322397/1000000)⟩, ⟨123, true, (329543/1000000)⟩, ⟨59, true, (13181/40000)⟩, ⟨14, true, (376249/1000000)⟩, ⟨24, true, (9043/31250)⟩, ⟨137, true, (11593/100000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨146, true, (3201/20000)⟩, ⟨138, true, (101571/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 21, 25, 26, 29, 31, 34, 38, 44, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 101, 103, 104, 106, 108, 109, 112, 113, 114, 115, 116, 118] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [32, 22, 62, 3, 67, 56, 23], ⟨368, true, (96319/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [29, 45, 61, 63, 69, 56, 54], ⟨356, true, (8191/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [28, 13, 53, 59, 81, 21, 78], ⟨27, true, (68017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 14, 54, 60, 55, 25, 47], ⟨167, true, (50273/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 14, 24, 58, 60, 52, 19], ⟨478, true, (5867/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 48, 50, 15, 80, 18, 79], ⟨37, true, (83503/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [30, 49, 51, 16, 74, 22, 73], ⟨237, true, (14081/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 50, 52, 17, 5, 59, 6], ⟨367, true, (120317/1000000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (120317/1000000)⟩, ⟨237, true, (14081/100000)⟩, ⟨37, true, (83503/500000)⟩, ⟨478, true, (5867/50000)⟩, ⟨167, true, (50273/500000)⟩, ⟨27, true, (68017/500000)⟩, ⟨356, true, (8191/25000)⟩, ⟨368, true, (96319/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [25, 49], ⟨259, true, (24381/100000)⟩⟩, ⟨.polynomial 33, [74, 37], ⟨249, true, (436253/1000000)⟩⟩, ⟨.polynomial 34, [12, 6], ⟨124, true, (44277/62500)⟩⟩, ⟨.polynomial 35, [8, 84, 75], ⟨24, true, (161017/500000)⟩⟩, ⟨.polynomial 36, [33, 81, 19], ⟨49, true, (991/2500)⟩⟩, ⟨.polynomial 37, [85, 82, 19], ⟨59, true, (169269/500000)⟩⟩, ⟨.polynomial 38, [14, 83, 19], ⟨79, true, (157437/500000)⟩⟩, ⟨.polynomial 39, [8, 78, 69], ⟨235, true, (32681/100000)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (32681/100000)⟩, ⟨79, true, (157437/500000)⟩, ⟨59, true, (169269/500000)⟩, ⟨49, true, (991/2500)⟩, ⟨24, true, (161017/500000)⟩, ⟨124, true, (44277/62500)⟩, ⟨249, true, (436253/1000000)⟩, ⟨259, true, (24381/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [20, 78, 68], ⟨123, true, (338541/1000000)⟩⟩, ⟨.polynomial 41, [71, 9, 26], ⟨356, true, (68177/200000)⟩⟩, ⟨.polynomial 42, [72, 69, 26], ⟨359, true, (81647/250000)⟩⟩, ⟨.polynomial 43, [31, 14, 62], ⟨148, true, (36037/100000)⟩⟩, ⟨.polynomial 0, [99, 6, 96, 95, 57], ⟨25, true, (108353/500000)⟩⟩, ⟨.polynomial 44, [4, 35, 88, 10, 50], ⟨234, true, (61761/500000)⟩⟩, ⟨.polynomial 2, [40, 86, 95, 11, 64], ⟨147, true, (152053/1000000)⟩⟩, ⟨.polynomial 45, [1, 3, 12, 79, 50], ⟨248, true, (125953/1000000)⟩⟩]
def state8 : List Endpoint := [⟨248, true, (125953/1000000)⟩, ⟨147, true, (152053/1000000)⟩, ⟨234, true, (61761/500000)⟩, ⟨25, true, (108353/500000)⟩, ⟨148, true, (36037/100000)⟩, ⟨359, true, (81647/250000)⟩, ⟨356, true, (68177/200000)⟩, ⟨123, true, (338541/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨248, true, (125953/1000000)⟩, ⟨147, true, (152053/1000000)⟩, ⟨25, true, (108353/500000)⟩, ⟨359, true, (81647/250000)⟩, ⟨356, true, (68177/200000)⟩, ⟨123, true, (338541/1000000)⟩, ⟨235, true, (32681/100000)⟩, ⟨79, true, (157437/500000)⟩, ⟨59, true, (169269/500000)⟩, ⟨49, true, (991/2500)⟩, ⟨24, true, (161017/500000)⟩, ⟨124, true, (44277/62500)⟩, ⟨249, true, (436253/1000000)⟩, ⟨259, true, (24381/100000)⟩, ⟨237, true, (14081/100000)⟩, ⟨37, true, (83503/500000)⟩, ⟨478, true, (5867/50000)⟩, ⟨27, true, (68017/500000)⟩, ⟨179, true, (16301/125000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 25, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [11, 47, 56, 52, 28], ⟨146, true, (162083/1000000)⟩⟩, ⟨.polynomial 5, [6, 42, 56, 50, 26], ⟨139, true, (54143/250000)⟩⟩, ⟨.polynomial 6, [13, 43, 57, 47, 27], ⟨149, true, (60613/500000)⟩⟩, ⟨.polynomial 7, [8, 67, 50, 5, 59, 70, 34], ⟨236, true, (152877/1000000)⟩⟩, ⟨.polynomial 9, [63, 67, 49, 73, 15, 68, 29], ⟨46, true, (6241/50000)⟩⟩, ⟨.polynomial 46, [54, 66, 52, 13, 9, 67, 37], ⟨156, true, (135933/1000000)⟩⟩, ⟨.polynomial 47, [73, 62, 10, 76, 70, 11, 31], ⟨36, true, (135849/1000000)⟩⟩, ⟨.polynomial 11, [72, 10, 14, 60, 16, 55, 41], ⟨479, true, (3027/25000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (3027/25000)⟩, ⟨36, true, (135849/1000000)⟩, ⟨156, true, (135933/1000000)⟩, ⟨46, true, (6241/50000)⟩, ⟨236, true, (152877/1000000)⟩, ⟨149, true, (60613/500000)⟩, ⟨139, true, (54143/250000)⟩, ⟨146, true, (162083/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 12, [72, 6, 69, 57, 16, 55, 41], ⟨569, true, (152857/1000000)⟩⟩, ⟨.polynomial 13, [20, 55, 6, 23, 64, 60, 35], ⟨137, true, (62123/500000)⟩⟩, ⟨.polynomial 18, [5, 73, 9], ⟨14, true, (379903/1000000)⟩⟩, ⟨.polynomial 20, [75, 74, 5], ⟨15, true, (321933/1000000)⟩⟩, ⟨.polynomial 21, [76, 73, 3], ⟨59, true, (338857/1000000)⟩⟩, ⟨.polynomial 22, [9, 69, 60], ⟨123, true, (338877/1000000)⟩⟩, ⟨.polynomial 25, [65, 60, 6], ⟨349, true, (7677/25000)⟩⟩, ⟨.polynomial 26, [16, 31, 53], ⟨148, true, (362393/1000000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (362393/1000000)⟩, ⟨349, true, (7677/25000)⟩, ⟨123, true, (338877/1000000)⟩, ⟨59, true, (338857/1000000)⟩, ⟨15, true, (321933/1000000)⟩, ⟨14, true, (379903/1000000)⟩, ⟨137, true, (62123/500000)⟩, ⟨569, true, (152857/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [4], ⟨13, true, (321933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [54, 75, 82, 34, 6, 28], ⟨147, true, (30513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [55, 76, 83, 35, 5, 31, 60], ⟨579, true, (29721/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [54, 70, 84, 34, 7, 68, 64], ⟨157, true, (191599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [53, 67, 83, 13, 7, 23, 61], ⟨569, true, (160559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 68, 84, 14, 28, 67, 39], ⟨679, true, (32991/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [53, 16, 85, 86, 93, 28, 8], ⟨236, true, (160593/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [54, 17, 86, 87, 88, 67, 5], ⟨467, true, (101393/1000000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (101393/1000000)⟩, ⟨236, true, (160593/1000000)⟩, ⟨679, true, (32991/250000)⟩, ⟨569, true, (160559/1000000)⟩, ⟨157, true, (191599/1000000)⟩, ⟨579, true, (29721/200000)⟩, ⟨147, true, (30513/200000)⟩, ⟨13, true, (321933/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 72, 81, 38, 93, 17, 88], ⟨67, true, (24573/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [54, 73, 82, 39, 80, 23, 66], ⟨179, true, (65617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [54, 73, 82, 3, 38, 11, 23], ⟨469, true, (38361/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [50, 66, 81, 83, 33, 76, 30], ⟨356, true, (366037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [49, 20, 74, 79, 99, 38, 96], ⟨27, true, (13971/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 21, 75, 80, 76, 28, 68], ⟨167, true, (4031/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 10, 20, 78, 80, 73, 14], ⟨478, true, (121583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 69, 71, 11, 98, 14, 97], ⟨37, true, (21039/125000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (21039/125000)⟩, ⟨478, true, (121583/1000000)⟩, ⟨167, true, (4031/40000)⟩, ⟨27, true, (13971/100000)⟩, ⟨356, true, (366037/1000000)⟩, ⟨469, true, (38361/200000)⟩, ⟨179, true, (65617/500000)⟩, ⟨67, true, (24573/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [51, 70, 72, 12, 38, 18, 92], ⟨237, true, (5891/40000)⟩⟩, ⟨.polynomial 32, [20, 69], ⟨259, true, (50143/200000)⟩⟩, ⟨.polynomial 33, [45, 57], ⟨249, true, (17813/40000)⟩⟩, ⟨.polynomial 34, [11, 5], ⟨124, true, (354509/500000)⟩⟩, ⟨.polynomial 35, [7, 101, 94], ⟨24, true, (32571/100000)⟩⟩, ⟨.polynomial 36, [32, 98, 10], ⟨49, true, (3277/8000)⟩⟩, ⟨.polynomial 37, [102, 99, 17], ⟨59, true, (346559/1000000)⟩⟩, ⟨.polynomial 38, [14, 100, 17], ⟨79, true, (40407/125000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (40407/125000)⟩, ⟨59, true, (346559/1000000)⟩, ⟨49, true, (3277/8000)⟩, ⟨24, true, (32571/100000)⟩, ⟨124, true, (354509/500000)⟩, ⟨249, true, (17813/40000)⟩, ⟨259, true, (50143/200000)⟩, ⟨237, true, (5891/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨79, true, (40407/125000)⟩, ⟨59, true, (346559/1000000)⟩, ⟨49, true, (3277/8000)⟩, ⟨24, true, (32571/100000)⟩, ⟨124, true, (354509/500000)⟩, ⟨249, true, (17813/40000)⟩, ⟨259, true, (50143/200000)⟩, ⟨237, true, (5891/40000)⟩, ⟨37, true, (21039/125000)⟩, ⟨478, true, (121583/1000000)⟩, ⟨27, true, (13971/100000)⟩, ⟨356, true, (366037/1000000)⟩, ⟨179, true, (65617/500000)⟩, ⟨236, true, (160593/1000000)⟩, ⟨579, true, (29721/200000)⟩, ⟨147, true, (30513/200000)⟩, ⟨14, true, (379903/1000000)⟩, ⟨248, true, (125953/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 21, 22, 29, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [7, 56, 47], ⟨235, true, (13331/40000)⟩⟩, ⟨.polynomial 40, [14, 56, 47], ⟨123, true, (346593/1000000)⟩⟩, ⟨.polynomial 42, [49, 47, 16], ⟨359, true, (66921/200000)⟩⟩, ⟨.polynomial 43, [18, 12, 40], ⟨148, true, (91787/250000)⟩⟩, ⟨.polynomial 44, [2, 21, 63, 8, 27], ⟨234, true, (131717/1000000)⟩⟩, ⟨.polynomial 2, [21, 62, 69, 9, 41], ⟨147, true, (152647/1000000)⟩⟩, ⟨.polynomial 45, [1, 2, 10, 55, 27], ⟨248, true, (130403/1000000)⟩⟩, ⟨.polynomial 3, [11, 53, 62, 58, 34], ⟨146, true, (81083/500000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (81083/500000)⟩, ⟨248, true, (130403/1000000)⟩, ⟨147, true, (152647/1000000)⟩, ⟨234, true, (131717/1000000)⟩, ⟨148, true, (91787/250000)⟩, ⟨359, true, (66921/200000)⟩, ⟨123, true, (346593/1000000)⟩, ⟨235, true, (13331/40000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [6, 48, 62, 56, 32], ⟨139, true, (217477/1000000)⟩⟩, ⟨.polynomial 6, [13, 49, 63, 53, 33], ⟨149, true, (30323/250000)⟩⟩, ⟨.polynomial 9, [68, 72, 54, 78, 14, 73, 34], ⟨46, true, (62443/500000)⟩⟩, ⟨.polynomial 46, [59, 71, 57, 12, 22, 72, 42], ⟨156, true, (69831/500000)⟩⟩, ⟨.polynomial 47, [78, 67, 23, 81, 75, 10, 36], ⟨36, true, (6979/50000)⟩⟩, ⟨.polynomial 11, [77, 10, 13, 65, 15, 60, 46], ⟨479, true, (24903/200000)⟩⟩, ⟨.polynomial 13, [18, 59, 4, 21, 68, 64, 39], ⟨137, true, (125213/1000000)⟩⟩, ⟨.polynomial 18, [4, 77, 7], ⟨14, true, (95013/250000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (95013/250000)⟩, ⟨137, true, (125213/1000000)⟩, ⟨479, true, (24903/200000)⟩, ⟨36, true, (6979/50000)⟩, ⟨156, true, (69831/500000)⟩, ⟨46, true, (62443/500000)⟩, ⟨149, true, (30323/250000)⟩, ⟨139, true, (217477/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [79, 78, 4], ⟨15, true, (162831/500000)⟩⟩, ⟨.polynomial 25, [67, 62, 3], ⟨349, true, (62103/200000)⟩⟩, ⟨.polynomial 26, [12, 27, 55], ⟨148, true, (36723/100000)⟩⟩, ⟨.polynomial 31, [2], ⟨13, true, (162831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [56, 77, 84, 30, 4, 24], ⟨147, true, (38167/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [57, 78, 85, 31, 22, 27, 62], ⟨579, true, (150653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [56, 72, 86, 30, 5, 70, 66], ⟨157, true, (192019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [55, 69, 85, 10, 24, 20, 63], ⟨569, true, (81387/500000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (81387/500000)⟩, ⟨157, true, (192019/1000000)⟩, ⟨579, true, (150653/1000000)⟩, ⟨147, true, (38167/250000)⟩, ⟨13, true, (162831/500000)⟩, ⟨148, true, (36723/100000)⟩, ⟨349, true, (62103/200000)⟩, ⟨15, true, (162831/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 70, 86, 11, 24, 69, 36], ⟨679, true, (133531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 13, 87, 88, 95, 24, 23], ⟨236, true, (162591/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [56, 14, 88, 89, 90, 69, 5], ⟨467, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [55, 74, 83, 34, 95, 14, 90], ⟨67, true, (1543/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 75, 84, 35, 82, 19, 68], ⟨179, true, (65673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 75, 84, 3, 34, 11, 19], ⟨469, true, (38723/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [52, 68, 83, 85, 29, 78, 27], ⟨356, true, (371641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [51, 17, 76, 81, 101, 34, 98], ⟨27, true, (35031/250000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (35031/250000)⟩, ⟨356, true, (371641/1000000)⟩, ⟨469, true, (38723/200000)⟩, ⟨179, true, (65673/500000)⟩, ⟨67, true, (1543/15625)⟩, ⟨467, true, (101407/1000000)⟩, ⟨236, true, (162591/1000000)⟩, ⟨679, true, (133531/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 18, 77, 82, 78, 24, 70], ⟨167, true, (6299/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 10, 18, 80, 82, 75, 14], ⟨478, true, (122097/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 71, 73, 11, 100, 14, 99], ⟨37, true, (84367/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [53, 72, 74, 12, 34, 33, 94], ⟨237, true, (1861/12500)⟩⟩, ⟨.polynomial 32, [37, 71], ⟨259, true, (256413/1000000)⟩⟩, ⟨.polynomial 33, [41, 59], ⟨249, true, (445693/1000000)⟩⟩, ⟨.polynomial 34, [11, 5], ⟨124, true, (709041/1000000)⟩⟩, ⟨.polynomial 35, [7, 103, 96], ⟨24, true, (81531/250000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (81531/250000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨249, true, (445693/1000000)⟩, ⟨259, true, (256413/1000000)⟩, ⟨237, true, (1861/12500)⟩, ⟨37, true, (84367/500000)⟩, ⟨478, true, (122097/1000000)⟩, ⟨167, true, (6299/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨24, true, (81531/250000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨249, true, (445693/1000000)⟩, ⟨259, true, (256413/1000000)⟩, ⟨237, true, (1861/12500)⟩, ⟨37, true, (84367/500000)⟩, ⟨478, true, (122097/1000000)⟩, ⟨167, true, (6299/62500)⟩, ⟨27, true, (35031/250000)⟩, ⟨356, true, (371641/1000000)⟩, ⟨469, true, (38723/200000)⟩, ⟨179, true, (65673/500000)⟩, ⟨67, true, (1543/15625)⟩, ⟨236, true, (162591/1000000)⟩, ⟨679, true, (133531/1000000)⟩, ⟨569, true, (81387/500000)⟩, ⟨579, true, (150653/1000000)⟩, ⟨147, true, (38167/250000)⟩, ⟨14, true, (95013/250000)⟩, ⟨46, true, (62443/500000)⟩, ⟨248, true, (130403/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 24, 29, 33, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [19, 63, 10], ⟨49, true, (411501/1000000)⟩⟩, ⟨.polynomial 37, [67, 64, 16], ⟨59, true, (174387/500000)⟩⟩, ⟨.polynomial 38, [14, 65, 16], ⟨79, true, (325283/1000000)⟩⟩, ⟨.polynomial 39, [7, 62, 53], ⟨235, true, (2093/6250)⟩⟩, ⟨.polynomial 40, [17, 62, 53], ⟨123, true, (348591/1000000)⟩⟩, ⟨.polynomial 42, [55, 53, 21], ⟨359, true, (336653/1000000)⟩⟩, ⟨.polynomial 43, [23, 12, 46], ⟨148, true, (73553/200000)⟩⟩, ⟨.polynomial 44, [2, 27, 69, 8, 33], ⟨234, true, (66943/500000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (66943/500000)⟩, ⟨148, true, (73553/200000)⟩, ⟨359, true, (336653/1000000)⟩, ⟨123, true, (348591/1000000)⟩, ⟨235, true, (2093/6250)⟩, ⟨79, true, (325283/1000000)⟩, ⟨59, true, (174387/500000)⟩, ⟨49, true, (411501/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [26, 68, 75, 9, 47], ⟨147, true, (152671/1000000)⟩⟩, ⟨.polynomial 45, [1, 2, 10, 61, 33], ⟨248, true, (131409/1000000)⟩⟩, ⟨.polynomial 3, [11, 59, 68, 64, 40], ⟨146, true, (162169/1000000)⟩⟩, ⟨.polynomial 5, [6, 54, 68, 62, 38], ⟨139, true, (217701/1000000)⟩⟩, ⟨.polynomial 6, [13, 55, 69, 59, 39], ⟨149, true, (24259/200000)⟩⟩, ⟨.polynomial 9, [74, 78, 60, 84, 14, 79, 40], ⟨46, true, (124889/1000000)⟩⟩, ⟨.polynomial 46, [65, 77, 63, 12, 23, 78, 48], ⟨156, true, (140541/1000000)⟩⟩, ⟨.polynomial 47, [84, 73, 24, 87, 81, 10, 42], ⟨36, true, (70217/500000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (70217/500000)⟩, ⟨156, true, (140541/1000000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨139, true, (217701/1000000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨248, true, (131409/1000000)⟩, ⟨147, true, (152671/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [83, 10, 13, 71, 15, 66, 52], ⟨479, true, (125217/1000000)⟩⟩, ⟨.polynomial 13, [18, 65, 4, 21, 74, 70, 45], ⟨137, true, (62719/500000)⟩⟩, ⟨.polynomial 18, [4, 83, 7], ⟨14, true, (190029/500000)⟩⟩, ⟨.polynomial 20, [85, 84, 4], ⟨15, true, (326541/1000000)⟩⟩, ⟨.polynomial 25, [73, 68, 3], ⟨349, true, (311217/1000000)⟩⟩, ⟨.polynomial 26, [12, 27, 61], ⟨148, true, (45971/125000)⟩⟩, ⟨.polynomial 31, [2], ⟨13, true, (326541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [62, 83, 90, 31, 4, 24], ⟨147, true, (4771/31250)⟩⟩]
def state21 : List Endpoint := [⟨147, true, (4771/31250)⟩, ⟨13, true, (326541/1000000)⟩, ⟨148, true, (45971/125000)⟩, ⟨349, true, (311217/1000000)⟩, ⟨15, true, (326541/1000000)⟩, ⟨14, true, (190029/500000)⟩, ⟨137, true, (62719/500000)⟩, ⟨479, true, (125217/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [63, 84, 91, 32, 22, 27, 68], ⟨579, true, (75881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [62, 78, 92, 30, 5, 76, 72], ⟨157, true, (96059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 75, 91, 10, 24, 20, 69], ⟨569, true, (81687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 76, 92, 11, 24, 75, 38], ⟨679, true, (13389/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 13, 93, 94, 101, 24, 23], ⟨236, true, (163099/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [62, 14, 94, 95, 96, 75, 5], ⟨467, true, (3169/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [61, 80, 89, 34, 101, 14, 96], ⟨67, true, (49429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [62, 81, 90, 35, 88, 19, 74], ⟨179, true, (65687/500000)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (65687/500000)⟩, ⟨67, true, (49429/500000)⟩, ⟨467, true, (3169/31250)⟩, ⟨236, true, (163099/1000000)⟩, ⟨679, true, (13389/100000)⟩, ⟨569, true, (81687/500000)⟩, ⟨157, true, (96059/500000)⟩, ⟨579, true, (75881/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 81, 90, 3, 34, 11, 19], ⟨469, true, (24221/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [58, 74, 89, 91, 29, 84, 27], ⟨356, true, (373021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [57, 17, 82, 87, 107, 34, 104], ⟨27, true, (14017/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 9, 17, 85, 87, 80, 13], ⟨478, true, (61077/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 76, 78, 10, 105, 13, 104], ⟨37, true, (168833/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [58, 77, 79, 11, 33, 32, 99], ⟨237, true, (18661/125000)⟩⟩, ⟨.polynomial 32, [36, 76], ⟨259, true, (64513/250000)⟩⟩, ⟨.polynomial 33, [40, 64], ⟨249, true, (111427/250000)⟩⟩]
def state23 : List Endpoint := [⟨249, true, (111427/250000)⟩, ⟨259, true, (64513/250000)⟩, ⟨237, true, (18661/125000)⟩, ⟨37, true, (168833/1000000)⟩, ⟨478, true, (61077/500000)⟩, ⟨27, true, (14017/100000)⟩, ⟨356, true, (373021/1000000)⟩, ⟨469, true, (24221/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨249, true, (111427/250000)⟩, ⟨259, true, (64513/250000)⟩, ⟨237, true, (18661/125000)⟩, ⟨37, true, (168833/1000000)⟩, ⟨478, true, (61077/500000)⟩, ⟨27, true, (14017/100000)⟩, ⟨356, true, (373021/1000000)⟩, ⟨469, true, (24221/125000)⟩, ⟨179, true, (65687/500000)⟩, ⟨67, true, (49429/500000)⟩, ⟨467, true, (3169/31250)⟩, ⟨236, true, (163099/1000000)⟩, ⟨679, true, (13389/100000)⟩, ⟨569, true, (81687/500000)⟩, ⟨579, true, (75881/500000)⟩, ⟨147, true, (4771/31250)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨248, true, (131409/1000000)⟩, ⟨167, true, (6299/62500)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 26, 27, 30, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [10, 19], ⟨124, true, (354521/500000)⟩⟩, ⟨.polynomial 35, [6, 65, 59], ⟨24, true, (32617/100000)⟩⟩, ⟨.polynomial 36, [18, 62, 9], ⟨49, true, (411657/1000000)⟩⟩, ⟨.polynomial 37, [66, 63, 16], ⟨59, true, (174687/500000)⟩⟩, ⟨.polynomial 38, [13, 64, 16], ⟨79, true, (81437/250000)⟩⟩, ⟨.polynomial 39, [7, 62, 53], ⟨235, true, (41911/125000)⟩⟩, ⟨.polynomial 40, [17, 62, 53], ⟨123, true, (349099/1000000)⟩⟩, ⟨.polynomial 42, [55, 53, 21], ⟨359, true, (168881/500000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (168881/500000)⟩, ⟨123, true, (349099/1000000)⟩, ⟨235, true, (41911/125000)⟩, ⟨79, true, (81437/250000)⟩, ⟨59, true, (174687/500000)⟩, ⟨49, true, (411657/1000000)⟩, ⟨24, true, (32617/100000)⟩, ⟨124, true, (354521/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [23, 12, 47], ⟨148, true, (183913/500000)⟩⟩, ⟨.polynomial 44, [2, 27, 68, 8, 34], ⟨234, true, (33597/250000)⟩⟩, ⟨.polynomial 45, [0, 1, 9, 60, 33], ⟨248, true, (131629/1000000)⟩⟩, ⟨.polynomial 5, [4, 53, 66, 60, 37], ⟨139, true, (108879/500000)⟩⟩, ⟨.polynomial 46, [61, 72, 59, 8, 18, 73, 45], ⟨156, true, (35191/250000)⟩⟩, ⟨.polynomial 47, [79, 69, 19, 82, 76, 6, 39], ⟨36, true, (70323/500000)⟩⟩, ⟨.polynomial 11, [78, 6, 9, 67, 11, 62, 49], ⟨479, true, (125417/1000000)⟩⟩, ⟨.polynomial 13, [14, 61, 32, 17, 70, 66, 42], ⟨137, true, (25099/200000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (25099/200000)⟩, ⟨479, true, (125417/1000000)⟩, ⟨36, true, (70323/500000)⟩, ⟨156, true, (35191/250000)⟩, ⟨139, true, (108879/500000)⟩, ⟨248, true, (131629/1000000)⟩, ⟨234, true, (33597/250000)⟩, ⟨148, true, (183913/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 20, [79, 78, 3], ⟨15, true, (81691/250000)⟩⟩, ⟨.polynomial 25, [68, 63, 2], ⟨349, true, (311417/1000000)⟩⟩, ⟨.polynomial 31, [1], ⟨13, true, (81691/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [57, 77, 83, 24, 15, 20, 62], ⟨579, true, (38019/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [56, 71, 84, 23, 3, 69, 65], ⟨157, true, (192143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [55, 68, 83, 7, 17, 13, 63], ⟨569, true, (32723/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 69, 84, 8, 17, 68, 30], ⟨679, true, (66987/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 10, 85, 86, 93, 17, 16], ⟨236, true, (40807/250000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (40807/250000)⟩, ⟨679, true, (66987/500000)⟩, ⟨569, true, (32723/200000)⟩, ⟨157, true, (192143/1000000)⟩, ⟨579, true, (38019/250000)⟩, ⟨13, true, (81691/250000)⟩, ⟨349, true, (311417/1000000)⟩, ⟨15, true, (81691/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [54, 72, 81, 26, 92, 10, 87], ⟨67, true, (24721/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [55, 73, 82, 27, 80, 13, 67], ⟨179, true, (131381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 73, 82, 2, 26, 8, 43], ⟨469, true, (96899/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [51, 67, 81, 83, 21, 76, 19], ⟨356, true, (186743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [50, 13, 74, 79, 98, 26, 95], ⟨27, true, (5607/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 14, 75, 80, 22, 28, 84], ⟨127, true, (169019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 9, 14, 78, 80, 74, 21], ⟨478, true, (1527/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 70, 72, 10, 97, 12, 96], ⟨37, true, (84429/500000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (84429/500000)⟩, ⟨478, true, (1527/12500)⟩, ⟨127, true, (169019/500000)⟩, ⟨27, true, (5607/40000)⟩, ⟨356, true, (186743/500000)⟩, ⟨469, true, (96899/500000)⟩, ⟨179, true, (131381/1000000)⟩, ⟨67, true, (24721/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [52, 71, 73, 11, 26, 25, 91], ⟨237, true, (149391/1000000)⟩⟩, ⟨.polynomial 32, [29, 70], ⟨259, true, (4039/15625)⟩⟩, ⟨.polynomial 35, [5, 98, 92], ⟨24, true, (13047/40000)⟩⟩, ⟨.polynomial 36, [51, 95, 8], ⟨49, true, (411687/1000000)⟩⟩, ⟨.polynomial 37, [99, 96, 14], ⟨59, true, (69923/200000)⟩⟩, ⟨.polynomial 38, [12, 97, 14], ⟨79, true, (162929/500000)⟩⟩, ⟨.polynomial 39, [5, 95, 86], ⟨235, true, (335391/1000000)⟩⟩, ⟨.polynomial 40, [15, 95, 86], ⟨123, true, (87307/250000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (87307/250000)⟩, ⟨235, true, (335391/1000000)⟩, ⟨79, true, (162929/500000)⟩, ⟨59, true, (69923/200000)⟩, ⟨49, true, (411687/1000000)⟩, ⟨24, true, (13047/40000)⟩, ⟨259, true, (4039/15625)⟩, ⟨237, true, (149391/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨123, true, (87307/250000)⟩, ⟨235, true, (335391/1000000)⟩, ⟨79, true, (162929/500000)⟩, ⟨59, true, (69923/200000)⟩, ⟨49, true, (411687/1000000)⟩, ⟨24, true, (13047/40000)⟩, ⟨259, true, (4039/15625)⟩, ⟨237, true, (149391/1000000)⟩, ⟨37, true, (84429/500000)⟩, ⟨478, true, (1527/12500)⟩, ⟨127, true, (169019/500000)⟩, ⟨27, true, (5607/40000)⟩, ⟨356, true, (186743/500000)⟩, ⟨179, true, (131381/1000000)⟩, ⟨579, true, (38019/250000)⟩, ⟨248, true, (131629/1000000)⟩, ⟨124, true, (354521/500000)⟩, ⟨249, true, (111427/250000)⟩, ⟨467, true, (3169/31250)⟩, ⟨147, true, (4771/31250)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20, 29, 39, 40, 50, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [48, 46, 14], ⟨359, true, (84519/250000)⟩⟩, ⟨.polynomial 43, [20, 10, 41], ⟨148, true, (45979/125000)⟩⟩, ⟨.polynomial 44, [2, 17, 61, 18, 29], ⟨234, true, (134501/1000000)⟩⟩, ⟨.polynomial 1, [3, 53, 62, 55, 35], ⟨138, true, (111467/1000000)⟩⟩, ⟨.polynomial 45, [1, 2, 20, 54, 29], ⟨248, true, (131677/1000000)⟩⟩, ⟨.polynomial 5, [5, 48, 60, 54, 33], ⟨139, true, (217773/1000000)⟩⟩, ⟨.polynomial 46, [55, 66, 53, 9, 18, 67, 40], ⟨156, true, (140843/1000000)⟩⟩, ⟨.polynomial 47, [73, 63, 19, 76, 70, 7, 35], ⟨36, true, (140713/1000000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (140713/1000000)⟩, ⟨156, true, (140843/1000000)⟩, ⟨139, true, (217773/1000000)⟩, ⟨248, true, (131677/1000000)⟩, ⟨138, true, (111467/1000000)⟩, ⟨234, true, (134501/1000000)⟩, ⟨148, true, (45979/125000)⟩, ⟨359, true, (84519/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 11, [72, 7, 10, 61, 12, 56, 44], ⟨479, true, (125469/1000000)⟩⟩, ⟨.polynomial 20, [72, 71, 2], ⟨15, true, (326843/1000000)⟩⟩, ⟨.polynomial 25, [61, 56, 1], ⟨349, true, (311469/1000000)⟩⟩, ⟨.polynomial 31, [1], ⟨13, true, (326843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [51, 70, 76, 23, 15, 18, 56], ⟨579, true, (38043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [50, 64, 77, 21, 3, 62, 58], ⟨157, true, (24019/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [49, 61, 76, 6, 17, 13, 57], ⟨569, true, (163693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [50, 62, 77, 7, 17, 61, 28], ⟨679, true, (26799/200000)⟩⟩]
def state30 : List Endpoint := [⟨679, true, (26799/200000)⟩, ⟨569, true, (163693/1000000)⟩, ⟨157, true, (24019/125000)⟩, ⟨579, true, (38043/250000)⟩, ⟨13, true, (326843/1000000)⟩, ⟨349, true, (311469/1000000)⟩, ⟨15, true, (326843/1000000)⟩, ⟨479, true, (125469/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [49, 9, 78, 79, 86, 17, 16], ⟨236, true, (163261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [48, 65, 74, 24, 85, 9, 80], ⟨67, true, (24723/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [49, 66, 75, 25, 73, 12, 61], ⟨179, true, (65691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 66, 75, 2, 36, 8, 40], ⟨469, true, (96903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 39, 30, 78, 79, 70, 16], ⟨378, true, (94959/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [47, 62, 75, 77, 22, 70, 20], ⟨356, true, (37361/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [46, 13, 68, 73, 92, 27, 89], ⟨27, true, (8761/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [45, 63, 65, 9, 89, 11, 88], ⟨37, true, (168867/1000000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (168867/1000000)⟩, ⟨27, true, (8761/62500)⟩, ⟨356, true, (37361/100000)⟩, ⟨378, true, (94959/1000000)⟩, ⟨469, true, (96903/500000)⟩, ⟨179, true, (65691/500000)⟩, ⟨67, true, (24723/250000)⟩, ⟨236, true, (163261/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [46, 64, 66, 10, 25, 24, 83], ⟨237, true, (74709/500000)⟩⟩, ⟨.polynomial 32, [28, 63], ⟨259, true, (129337/500000)⟩⟩, ⟨.polynomial 36, [46, 86, 6], ⟨49, true, (82339/200000)⟩⟩, ⟨.polynomial 37, [90, 87, 12], ⟨59, true, (349693/1000000)⟩⟩, ⟨.polynomial 38, [10, 88, 12], ⟨79, true, (325887/1000000)⟩⟩, ⟨.polynomial 39, [4, 86, 77], ⟨235, true, (167709/500000)⟩⟩, ⟨.polynomial 40, [13, 86, 77], ⟨123, true, (349261/1000000)⟩⟩, ⟨.polynomial 42, [79, 77, 18], ⟨359, true, (84543/250000)⟩⟩]
def state32 : List Endpoint := [⟨359, true, (84543/250000)⟩, ⟨123, true, (349261/1000000)⟩, ⟨235, true, (167709/500000)⟩, ⟨79, true, (325887/1000000)⟩, ⟨59, true, (349693/1000000)⟩, ⟨49, true, (82339/200000)⟩, ⟨259, true, (129337/500000)⟩, ⟨237, true, (74709/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨359, true, (84543/250000)⟩, ⟨123, true, (349261/1000000)⟩, ⟨235, true, (167709/500000)⟩, ⟨79, true, (325887/1000000)⟩, ⟨59, true, (349693/1000000)⟩, ⟨49, true, (82339/200000)⟩, ⟨259, true, (129337/500000)⟩, ⟨237, true, (74709/500000)⟩, ⟨37, true, (168867/1000000)⟩, ⟨27, true, (8761/62500)⟩, ⟨356, true, (37361/100000)⟩, ⟨378, true, (94959/1000000)⟩, ⟨179, true, (65691/500000)⟩, ⟨248, true, (131677/1000000)⟩, ⟨148, true, (45979/125000)⟩, ⟨478, true, (1527/12500)⟩, ⟨124, true, (354521/500000)⟩, ⟨249, true, (111427/250000)⟩, ⟨467, true, (3169/31250)⟩, ⟨147, true, (4771/31250)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨128, false, (6552349141/7875125000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15094773/31375000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 27, 30, 41, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [1, 13, 59, 16, 27], ⟨234, true, (67263/500000)⟩⟩, ⟨.polynomial 5, [2, 44, 56, 50, 29], ⟨139, true, (217777/1000000)⟩⟩, ⟨.polynomial 46, [51, 62, 49, 6, 12, 63, 36], ⟨156, true, (70433/500000)⟩⟩, ⟨.polynomial 47, [69, 59, 13, 71, 66, 4, 31], ⟨36, true, (14073/100000)⟩⟩, ⟨.polynomial 11, [68, 4, 7, 57, 9, 52, 40], ⟨479, true, (31371/250000)⟩⟩, ⟨.polynomial 48, [4, 45, 21, 16, 6, 20, 30], ⟨278, true, (17471/125000)⟩⟩, ⟨.polynomial 20, [69, 68, 3], ⟨15, true, (163433/500000)⟩⟩, ⟨.polynomial 25, [58, 53, 2], ⟨349, true, (77871/250000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (77871/250000)⟩, ⟨15, true, (163433/500000)⟩, ⟨278, true, (17471/125000)⟩, ⟨479, true, (31371/250000)⟩, ⟨36, true, (14073/100000)⟩, ⟨156, true, (70433/500000)⟩, ⟨139, true, (217777/1000000)⟩, ⟨234, true, (67263/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [1], ⟨13, true, (163433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [48, 67, 73, 18, 13, 15, 53], ⟨579, true, (9513/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [47, 61, 74, 18, 3, 59, 55], ⟨157, true, (38431/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [46, 58, 73, 7, 15, 11, 54], ⟨569, true, (81859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [47, 59, 74, 8, 15, 58, 24], ⟨679, true, (67/500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [46, 10, 75, 76, 82, 15, 14], ⟨236, true, (163269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [45, 62, 71, 21, 81, 10, 77], ⟨67, true, (19779/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [46, 63, 72, 22, 70, 13, 58], ⟨179, true, (131383/1000000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (131383/1000000)⟩, ⟨67, true, (19779/200000)⟩, ⟨236, true, (163269/1000000)⟩, ⟨679, true, (67/500)⟩, ⟨569, true, (81859/500000)⟩, ⟨157, true, (38431/200000)⟩, ⟨579, true, (9513/62500)⟩, ⟨13, true, (163433/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 63, 72, 2, 33, 8, 37], ⟨469, true, (12113/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [47, 64, 73, 3, 11, 28, 57], ⟨678, true, (49933/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [44, 59, 72, 74, 20, 67, 18], ⟨356, true, (74729/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 14, 65, 70, 20, 35, 74], ⟨127, true, (338069/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [42, 60, 62, 9, 86, 11, 85], ⟨37, true, (16887/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [43, 61, 63, 10, 23, 22, 80], ⟨237, true, (9339/62500)⟩⟩, ⟨.polynomial 32, [26, 60], ⟨259, true, (64683/250000)⟩⟩, ⟨.polynomial 36, [43, 83, 6], ⟨49, true, (411697/1000000)⟩⟩]
def state35 : List Endpoint := [⟨49, true, (411697/1000000)⟩, ⟨259, true, (64683/250000)⟩, ⟨237, true, (9339/62500)⟩, ⟨37, true, (16887/100000)⟩, ⟨127, true, (338069/1000000)⟩, ⟨356, true, (74729/200000)⟩, ⟨678, true, (49933/500000)⟩, ⟨469, true, (12113/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨49, true, (411697/1000000)⟩, ⟨259, true, (64683/250000)⟩, ⟨237, true, (9339/62500)⟩, ⟨37, true, (16887/100000)⟩, ⟨127, true, (338069/1000000)⟩, ⟨356, true, (74729/200000)⟩, ⟨678, true, (49933/500000)⟩, ⟨179, true, (131383/1000000)⟩, ⟨67, true, (19779/200000)⟩, ⟨236, true, (163269/1000000)⟩, ⟨679, true, (67/500)⟩, ⟨569, true, (81859/500000)⟩, ⟨579, true, (9513/62500)⟩, ⟨27, true, (8761/62500)⟩, ⟨148, true, (45979/125000)⟩, ⟨478, true, (1527/12500)⟩, ⟨124, true, (354521/500000)⟩, ⟨467, true, (3169/31250)⟩, ⟨147, true, (4771/31250)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (3834251049/8000000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13028825751/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 33, 38, 39, 40, 42, 43, 46, 47, 48, 50, 52, 53, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [55, 52, 11], ⟨59, true, (174859/500000)⟩⟩, ⟨.polynomial 38, [9, 53, 11], ⟨79, true, (65179/200000)⟩⟩, ⟨.polynomial 39, [4, 51, 42], ⟨235, true, (5241/15625)⟩⟩, ⟨.polynomial 40, [12, 51, 42], ⟨123, true, (349269/1000000)⟩⟩, ⟨.polynomial 42, [44, 42, 16], ⟨359, true, (10569/31250)⟩⟩, ⟨.polynomial 49, [22, 20, 11], ⟨468, true, (161717/500000)⟩⟩, ⟨.polynomial 1, [2, 48, 57, 50, 31], ⟨138, true, (111473/1000000)⟩⟩, ⟨.polynomial 46, [48, 59, 46, 6, 12, 60, 34], ⟨156, true, (140873/1000000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (140873/1000000)⟩, ⟨138, true, (111473/1000000)⟩, ⟨468, true, (161717/500000)⟩, ⟨359, true, (10569/31250)⟩, ⟨123, true, (349269/1000000)⟩, ⟨235, true, (5241/15625)⟩, ⟨79, true, (65179/200000)⟩, ⟨59, true, (174859/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [65, 56, 13, 66, 63, 4, 31], ⟨36, true, (28147/200000)⟩⟩, ⟨.polynomial 20, [64, 63, 1], ⟨15, true, (326873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [41, 60, 66, 23, 9, 11, 46], ⟨579, true, (7611/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [41, 54, 67, 14, 1, 52, 48], ⟨157, true, (48039/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [40, 51, 66, 3, 11, 7, 47], ⟨569, true, (163727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [41, 52, 67, 4, 11, 51, 20], ⟨679, true, (67001/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 6, 68, 69, 73, 11, 10], ⟨236, true, (163271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [39, 33, 19, 65, 66, 57, 8], ⟨378, true, (1187/12500)⟩⟩]
def state37 : List Endpoint := [⟨378, true, (1187/12500)⟩, ⟨236, true, (163271/1000000)⟩, ⟨679, true, (67001/500000)⟩, ⟨569, true, (163727/1000000)⟩, ⟨157, true, (48039/250000)⟩, ⟨579, true, (7611/50000)⟩, ⟨15, true, (326873/1000000)⟩, ⟨36, true, (28147/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [38, 49, 62, 64, 13, 57, 11], ⟨356, true, (74731/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [36, 49, 51, 5, 14, 13, 68], ⟨237, true, (74713/500000)⟩⟩, ⟨.polynomial 37, [73, 70, 5], ⟨59, true, (349727/1000000)⟩⟩, ⟨.polynomial 38, [27, 71, 5], ⟨79, true, (325897/1000000)⟩⟩, ⟨.polynomial 39, [2, 69, 60], ⟨235, true, (167713/500000)⟩⟩, ⟨.polynomial 40, [6, 69, 60], ⟨123, true, (349271/1000000)⟩⟩, ⟨.polynomial 42, [62, 60, 11], ⟨359, true, (16911/50000)⟩⟩, ⟨.polynomial 46, [64, 75, 62, 4, 6, 76, 50], ⟨156, true, (1127/8000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (1127/8000)⟩, ⟨359, true, (16911/50000)⟩, ⟨123, true, (349271/1000000)⟩, ⟨235, true, (167713/500000)⟩, ⟨79, true, (325897/1000000)⟩, ⟨59, true, (349727/1000000)⟩, ⟨237, true, (74713/500000)⟩, ⟨356, true, (74731/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨156, true, (1127/8000)⟩, ⟨359, true, (16911/50000)⟩, ⟨123, true, (349271/1000000)⟩, ⟨235, true, (167713/500000)⟩, ⟨79, true, (325897/1000000)⟩, ⟨59, true, (349727/1000000)⟩, ⟨356, true, (74731/200000)⟩, ⟨378, true, (1187/12500)⟩, ⟨468, true, (161717/500000)⟩, ⟨49, true, (411697/1000000)⟩, ⟨678, true, (49933/500000)⟩, ⟨148, true, (45979/125000)⟩, ⟨478, true, (1527/12500)⟩, ⟨124, true, (354521/500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 18, 24, 30, 38, 39, 40, 44, 45, 47, 50, 52, 53, 56, 58, 59, 62, 63, 64, 66, 67, 69, 70, 71, 72, 75, 76, 78, 79, 80, 81, 82, 83] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 47, [37, 31, 6, 38, 35, 2, 16], ⟨36, true, (140737/1000000)⟩⟩, ⟨.polynomial 11, [37, 2, 5, 29, 10, 26, 20], ⟨479, true, (125491/1000000)⟩⟩, ⟨.polynomial 20, [37, 36, 2], ⟨15, true, (523/1600)⟩⟩, ⟨.polynomial 31, [0], ⟨13, true, (523/1600)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [22, 28, 38, 3, 9, 5, 26], ⟨569, true, (16373/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [22, 5, 39, 40, 44, 8, 7], ⟨236, true, (20409/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [21, 4, 29, 33, 8, 19, 36], ⟨127, true, (338071/1000000)⟩⟩, ⟨.polynomial 37, [42, 40, 2], ⟨59, true, (34973/100000)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (34973/100000)⟩, ⟨127, true, (338071/1000000)⟩, ⟨236, true, (20409/125000)⟩, ⟨569, true, (16373/100000)⟩, ⟨13, true, (523/1600)⟩, ⟨15, true, (523/1600)⟩, ⟨479, true, (125491/1000000)⟩, ⟨36, true, (140737/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [2, 39, 32], ⟨123, true, (43659/125000)⟩⟩, ⟨.polynomial 50, [46, 29, 6, 16, 5, 30, 23], ⟨78, true, (126297/1000000)⟩⟩, ⟨.polynomial 51, [46, 0, 22], ⟨48, true, (341457/1000000)⟩⟩]
def state40 : List Endpoint := [⟨48, true, (341457/1000000)⟩, ⟨78, true, (126297/1000000)⟩, ⟨123, true, (43659/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-341457/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-43659/125000),[])]
def factor2 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-45979/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-161717/500000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-126297/1000000),[])]
def factor9 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-338071/1000000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-34973/100000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-49933/500000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [((42540907/55220000),[]), (-1,[6]), (-1,[7])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (341457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((341457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (43659/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((43659/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (45979/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((45979/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (161717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((161717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (126297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((126297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (338071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((338071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (34973/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((34973/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨678, true, (49933/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((49933/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hh : h ≤ ((220/251) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,BoundsRpmppmmmpp.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((220/251) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,BoundsRpmppmmmpp.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((123841/1000000),(440867/1000000)), ((124599/1000000),(47441/100000)), ((622827/1000000),(175081/200000)), ((464987/1000000),(108779/125000)), ((138881/250000),(175081/200000)), ((309573/500000),(108779/125000)), ((17543/125000),(382669/1000000)), ((72603/200000),(315023/500000)), ((103759/250000),(195633/250000)), ((277109/1000000),(684599/1000000)), ((783001/1000000),1), ((123841/1000000),(497689/1000000)), ((158743/1000000),(238201/500000)), ((99291/125000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(478007/1000000)), ((529671/1000000),(220/251)), ((29047/62500),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(175217/200000)), ((4943/40000),(387167/1000000)), ((88279/250000),(161721/250000)), ((410799/1000000),(156699/200000)), ((220043/1000000),(694503/1000000)), ((702049/1000000),1), ((31/251),(253743/500000)), ((3937/31250),(119371/250000)), ((183477/250000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(29047/62500)⟩, ⟨1,1,false,(478007/1000000)⟩, ⟨2,12,true,(3937/31250)⟩, ⟨3,11,false,(508663/1000000)⟩, ⟨4,5,false,(175217/200000)⟩, ⟨4,13,true,(183477/250000)⟩, ⟨5,11,false,(253743/500000)⟩, ⟨6,6,true,(4943/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(11623/25000)), ((31/251),(478007/1000000)), ((529671/1000000),(220/251)), ((29047/62500),(175217/200000)), ((529671/1000000),(220/251)), ((22613/40000),(175217/200000)), ((4943/40000),(384823/1000000)), ((70637/200000),(10101/15625)), ((411503/1000000),(156699/200000)), ((124901/500000),(694387/1000000)), ((702049/1000000),1), ((31/251),(253743/500000)), ((3937/31250),(119371/250000)), ((183477/250000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(10101/15625)⟩, ⟨8,9,true,(124901/500000)⟩, ⟨9,0,false,(11623/25000)⟩, ⟨9,7,true,(70637/200000)⟩, ⟨10,9,false,(694387/1000000)⟩, ⟨11,6,false,(384823/1000000)⟩, ⟨12,8,true,(411503/1000000)⟩, ⟨13,3,false,(175217/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(11623/25000)), ((123577/1000000),(478007/1000000)), ((309337/500000),(35057/40000)), ((29047/62500),(876073/1000000)), ((3313/6250),(35057/40000)), ((24737/40000),(876073/1000000)), ((4943/40000),(384823/1000000)), ((70637/200000),(10101/15625)), ((411503/1000000),(156699/200000)), ((124901/500000),(694387/1000000)), ((702049/1000000),1), ((31/251),(253743/500000)), ((3937/31250),(119371/250000)), ((183477/250000),1)]
def cutGroup2 : List Cut := [⟨14,2,false,(35057/40000)⟩, ⟨15,4,false,(35057/40000)⟩, ⟨16,3,false,(876073/1000000)⟩, ⟨17,5,false,(876073/1000000)⟩, ⟨18,1,true,(123577/1000000)⟩, ⟨19,2,true,(309337/500000)⟩, ⟨19,5,true,(24737/40000)⟩, ⟨20,4,true,(3313/6250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12353/100000),(11623/25000)), ((123577/1000000),(238873/500000)), ((309337/500000),(35057/40000)), ((232481/500000),(876073/1000000)), ((3313/6250),(35057/40000)), ((24737/40000),(217711/250000)), ((4943/40000),(384823/1000000)), ((70637/200000),(10101/15625)), ((411503/1000000),(156699/200000)), ((124901/500000),(694387/1000000)), ((389299/500000),1), ((12353/100000),(253743/500000)), ((156371/1000000),(119351/250000)), ((183477/250000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(12353/100000)⟩, ⟨0,3,true,(232481/500000)⟩, ⟨22,12,false,(119351/250000)⟩, ⟨23,11,true,(12353/100000)⟩, ⟨1,1,false,(238873/500000)⟩, ⟨2,12,true,(156371/1000000)⟩, ⟨24,10,true,(389299/500000)⟩, ⟨4,5,false,(217711/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12353/100000),(57251/125000)), ((123577/1000000),(238873/500000)), ((309337/500000),(35057/40000)), ((232481/500000),(876073/1000000)), ((3313/6250),(35057/40000)), ((24737/40000),(217711/250000)), ((24889/200000),(384823/1000000)), ((177047/500000),(641079/1000000)), ((411503/1000000),(156699/200000)), ((851/3125),(694387/1000000)), ((389299/500000),1), ((12353/100000),(126759/250000)), ((156371/1000000),(119351/250000)), ((396309/500000),1)]
def cutGroup4 : List Cut := [⟨4,13,true,(396309/500000)⟩, ⟨5,11,false,(126759/250000)⟩, ⟨6,6,true,(24889/200000)⟩, ⟨7,7,false,(641079/1000000)⟩, ⟨8,9,true,(249827/1000000)⟩, ⟨25,9,true,(851/3125)⟩, ⟨9,0,false,(57251/125000)⟩, ⟨9,7,true,(177047/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12353/100000),(57251/125000)), ((123577/1000000),(238873/500000)), ((309337/500000),(175111/200000)), ((232481/500000),(217711/250000)), ((3313/6250),(175111/200000)), ((24737/40000),(217711/250000)), ((132881/1000000),(3077/8000)), ((177047/500000),(641079/1000000)), ((41351/100000),(31337/40000)), ((851/3125),(8657/12500)), ((389299/500000),1), ((12353/100000),(126759/250000)), ((156371/1000000),(119351/250000)), ((396309/500000),1)]
def cutGroup5 : List Cut := [⟨10,9,false,(8657/12500)⟩, ⟨26,6,true,(132881/1000000)⟩, ⟨11,6,false,(3077/8000)⟩, ⟨27,8,false,(31337/40000)⟩, ⟨12,8,true,(41351/100000)⟩, ⟨13,3,false,(217711/250000)⟩, ⟨14,2,false,(175111/200000)⟩, ⟨15,4,false,(175111/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123821/1000000),(57251/125000)), ((124471/1000000),(238873/500000)), ((622501/1000000),(175111/200000)), ((232481/500000),(870687/1000000)), ((66919/125000),(175111/200000)), ((3869/6250),(870687/1000000)), ((132881/1000000),(3077/8000)), ((177047/500000),(637509/1000000)), ((41351/100000),(31337/40000)), ((851/3125),(8657/12500)), ((389299/500000),1), ((12353/100000),(126759/250000)), ((156371/1000000),(119351/250000)), ((396309/500000),1)]
def cutGroup6 : List Cut := [⟨16,3,false,(870687/1000000)⟩, ⟨17,5,false,(870687/1000000)⟩, ⟨18,1,true,(124471/1000000)⟩, ⟨19,2,true,(622501/1000000)⟩, ⟨19,5,true,(3869/6250)⟩, ⟨28,7,false,(637509/1000000)⟩, ⟨20,4,true,(66919/125000)⟩, ⟨21,0,true,(123821/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123821/1000000),(57251/125000)), ((3113/25000),(47441/100000)), ((622501/1000000),(875479/1000000)), ((464987/1000000),(870687/1000000)), ((138881/250000),(175111/200000)), ((3869/6250),(870687/1000000)), ((132881/1000000),(3077/8000)), ((177047/500000),(637509/1000000)), ((41351/100000),(31337/40000)), ((851/3125),(8657/12500)), ((389299/500000),1), ((123829/1000000),(126759/250000)), ((158743/1000000),(238201/500000)), ((396309/500000),1)]
def cutGroup7 : List Cut := [⟨29,1,true,(3113/25000)⟩, ⟨0,3,true,(464987/1000000)⟩, ⟨22,4,true,(138881/250000)⟩, ⟨22,12,false,(238201/500000)⟩, ⟨23,11,true,(123829/1000000)⟩, ⟨1,1,false,(47441/100000)⟩, ⟨2,12,true,(158743/1000000)⟩, ⟨24,2,false,(875479/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123821/1000000),(440867/1000000)), ((3113/25000),(47441/100000)), ((622501/1000000),(875479/1000000)), ((464987/1000000),(870687/1000000)), ((138881/250000),(175111/200000)), ((3869/6250),(870259/1000000)), ((132881/1000000),(3077/8000)), ((177047/500000),(631943/1000000)), ((41351/100000),(31337/40000)), ((277109/1000000),(8657/12500)), ((783001/1000000),1), ((123829/1000000),(497689/1000000)), ((158743/1000000),(238201/500000)), ((99291/125000),1)]
def cutGroup8 : List Cut := [⟨24,10,true,(783001/1000000)⟩, ⟨3,11,false,(100571/200000)⟩, ⟨4,5,false,(870259/1000000)⟩, ⟨4,13,true,(99291/125000)⟩, ⟨5,11,false,(497689/1000000)⟩, ⟨7,7,false,(631943/1000000)⟩, ⟨25,9,true,(277109/1000000)⟩, ⟨9,0,false,(440867/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123821/1000000),(440867/1000000)), ((3113/25000),(47441/100000)), ((622501/1000000),(875479/1000000)), ((464987/1000000),(870259/1000000)), ((138881/250000),(875479/1000000)), ((3869/6250),(870259/1000000)), ((17543/125000),(382669/1000000)), ((72603/200000),(631943/1000000)), ((103759/250000),(195633/250000)), ((277109/1000000),(684599/1000000)), ((783001/1000000),1), ((123829/1000000),(497689/1000000)), ((158743/1000000),(238201/500000)), ((99291/125000),1)]
def cutGroup9 : List Cut := [⟨9,7,true,(72603/200000)⟩, ⟨10,9,false,(684599/1000000)⟩, ⟨26,6,true,(17543/125000)⟩, ⟨11,6,false,(382669/1000000)⟩, ⟨27,8,false,(195633/250000)⟩, ⟨12,8,true,(103759/250000)⟩, ⟨13,3,false,(870259/1000000)⟩, ⟨30,4,false,(875479/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((123841/1000000),(440867/1000000)), ((124599/1000000),(47441/100000)), ((622827/1000000),(175081/200000)), ((464987/1000000),(108779/125000)), ((138881/250000),(175081/200000)), ((3869/6250),(108779/125000)), ((17543/125000),(382669/1000000)), ((72603/200000),(631943/1000000)), ((103759/250000),(195633/250000)), ((277109/1000000),(684599/1000000)), ((783001/1000000),1), ((123841/1000000),(497689/1000000)), ((158743/1000000),(238201/500000)), ((99291/125000),1)]
def cutGroup10 : List Cut := [⟨31,0,true,(123841/1000000)⟩, ⟨32,11,true,(123841/1000000)⟩, ⟨14,2,false,(175081/200000)⟩, ⟨15,4,false,(175081/200000)⟩, ⟨16,3,false,(108779/125000)⟩, ⟨17,5,false,(108779/125000)⟩, ⟨18,1,true,(124599/1000000)⟩, ⟨19,2,true,(622827/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,5,true,(309573/500000)⟩, ⟨28,7,false,(315023/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  exact coordinate_bounds p hbox hs hstate40


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-19810552111/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1391251227/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-3728116871/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39897062961/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-552856009/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((7592215151/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-98877007031/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15127395051/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-170982993963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((23792559603/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (32577858941/40000000000)⟩, ⟨148, false, (746391/1000000)⟩, ⟨359, false, (358331/500000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨249, false, (26860140121/31250000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨17, false, (146018710503/250000000000)⟩, ⟨59, false, (313954930629/500000000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨25, false, (130239092533/200000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (552856009/5000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (7828089801/20000000000)⟩, ⟨249, true, (24325331077/62500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (32577858941/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((32577858941/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (746391/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((746391/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (358331/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((358331/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (175081/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((175081/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (24407304609/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((24407304609/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (108779/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((108779/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (7439742221/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((7439742221/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (823813514743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((823813514743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20584217021/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20584217021/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (26860140121/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((26860140121/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108779/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108779/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (40835962937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((40835962937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (375403/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375403/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (40835962937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((40835962937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (146018710503/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((146018710503/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (313954930629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((313954930629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (130678882671/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((130678882671/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (825992069477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((825992069477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (130678882671/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((130678882671/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (175081/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((175081/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32669410713/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32669410713/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (59411025883/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((59411025883/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (130239092533/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((130239092533/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (12891240993/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((12891240993/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16221/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16221/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (70532221963/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-70532221963/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (96838888121/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-96838888121/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (24919/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-24919/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (552856009/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-552856009/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (7828089801/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-7828089801/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (24325331077/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-24325331077/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (593155328299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-593155328299/1000000000000))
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
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(1,[25, 479]), (-1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 45, 26], ⟨128, true, (296571/1000000)⟩⟩, ⟨.polynomial 1, [75, 65, 71, 70, 18], ⟨25, true, (115883/500000)⟩⟩, ⟨.polynomial 1, [76, 66, 72, 71, 24], ⟨39, true, (146989/500000)⟩⟩, ⟨.polynomial 2, [72, 62, 0, 68, 18], ⟨36, true, (131393/1000000)⟩⟩, ⟨.polynomial 3, [60, 44, 58, 46, 17], ⟨138, true, (108631/1000000)⟩⟩, ⟨.polynomial 4, [72, 56, 71, 57, 28], ⟨147, true, (35097/250000)⟩⟩, ⟨.polynomial 5, [58, 41, 53, 48, 17], ⟨146, true, (167701/1000000)⟩⟩, ⟨.polynomial 6, [56, 42, 54, 46, 18], ⟨156, true, (68013/500000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (68013/500000)⟩, ⟨146, true, (167701/1000000)⟩, ⟨147, true, (35097/250000)⟩, ⟨138, true, (108631/1000000)⟩, ⟨36, true, (131393/1000000)⟩, ⟨39, true, (146989/500000)⟩, ⟨25, true, (115883/500000)⟩, ⟨128, true, (296571/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [64, 36, 54, 47, 16], ⟨139, true, (222713/1000000)⟩⟩, ⟨.polynomial 8, [61, 37, 55, 42, 17], ⟨149, true, (122359/1000000)⟩⟩, ⟨.polynomial 9, [66, 75, 45, 8, 57, 79, 26], ⟨236, true, (1257/8000)⟩⟩, ⟨.polynomial 10, [46, 75, 36, 80, 2, 76, 27], ⟨369, true, (38959/250000)⟩⟩, ⟨.polynomial 11, [65, 75, 45, 83, 64, 77, 20], ⟨46, true, (62279/500000)⟩⟩, ⟨.polynomial 12, [75, 50, 37, 82, 74, 51, 16], ⟨78, true, (61147/500000)⟩⟩, ⟨.polynomial 13, [79, 5, 73, 53, 78, 49, 32], ⟨569, true, (151723/1000000)⟩⟩, ⟨.polynomial 14, [67, 49, 5, 70, 61, 56, 24], ⟨137, true, (118517/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (118517/1000000)⟩, ⟨569, true, (151723/1000000)⟩, ⟨78, true, (61147/500000)⟩, ⟨46, true, (62279/500000)⟩, ⟨369, true, (38959/250000)⟩, ⟨236, true, (1257/8000)⟩, ⟨149, true, (122359/1000000)⟩, ⟨139, true, (222713/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [89, 40, 67, 77, 82, 15, 17], ⟨27, true, (106479/1000000)⟩⟩, ⟨.polynomial 16, [70, 42, 50, 61, 69, 2, 25], ⟨469, true, (87027/500000)⟩⟩, ⟨.polynomial 17, [1, 84, 69], ⟨24, true, (292479/1000000)⟩⟩, ⟨.polynomial 18, [15, 82, 54], ⟨13, true, (317393/1000000)⟩⟩, ⟨.polynomial 19, [16, 79, 8], ⟨39, true, (380229/1000000)⟩⟩, ⟨.polynomial 20, [8, 84, 14], ⟨14, true, (385259/1000000)⟩⟩, ⟨.polynomial 21, [9, 81, 4], ⟨49, true, (97903/250000)⟩⟩, ⟨.polynomial 22, [89, 9, 52], ⟨48, true, (154147/500000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (154147/500000)⟩, ⟨49, true, (97903/250000)⟩, ⟨14, true, (385259/1000000)⟩, ⟨39, true, (380229/1000000)⟩, ⟨13, true, (317393/1000000)⟩, ⟨24, true, (292479/1000000)⟩, ⟨469, true, (87027/500000)⟩, ⟨27, true, (106479/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [89, 87, 16], ⟨15, true, (161013/500000)⟩⟩, ⟨.polynomial 24, [90, 84, 10], ⟨59, true, (337723/1000000)⟩⟩, ⟨.polynomial 25, [15, 73, 61], ⟨123, true, (549/1600)⟩⟩, ⟨.polynomial 26, [37, 78, 21], ⟨127, false, (159211/250000)⟩⟩, ⟨.polynomial 27, [22, 57, 52], ⟨148, true, (81597/250000)⟩⟩, ⟨.polynomial 28, [5, 52], ⟨248, true, (114047/1000000)⟩⟩, ⟨.polynomial 29, [10, 44], ⟨37, true, (136179/1000000)⟩⟩, ⟨.polynomial 30, [4, 3], ⟨237, true, (1619/12500)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (1619/12500)⟩, ⟨37, true, (136179/1000000)⟩, ⟨248, true, (114047/1000000)⟩, ⟨148, true, (81597/250000)⟩, ⟨127, false, (159211/250000)⟩, ⟨123, true, (549/1600)⟩, ⟨59, true, (337723/1000000)⟩, ⟨15, true, (161013/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [7], ⟨13, true, (161013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [56, 84, 99, 16, 105, 43], ⟨127, false, (605693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [57, 85, 100, 17, 12, 86], ⟨147, true, (155719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [58, 86, 101, 18, 12, 85], ⟨479, true, (112659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [59, 87, 102, 19, 96, 82, 26], ⟨179, true, (62343/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 81, 96, 108, 106, 94, 73], ⟨356, true, (340471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [58, 79, 104, 7, 13, 77, 71], ⟨157, true, (100567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [59, 80, 105, 8, 13, 75, 69], ⟨579, true, (28409/200000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (28409/200000)⟩, ⟨157, true, (100567/500000)⟩, ⟨356, true, (340471/1000000)⟩, ⟨179, true, (62343/500000)⟩, ⟨479, true, (112659/1000000)⟩, ⟨147, true, (155719/1000000)⟩, ⟨127, false, (605693/1000000)⟩, ⟨13, true, (161013/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (28409/200000)⟩, ⟨157, true, (100567/500000)⟩, ⟨356, true, (340471/1000000)⟩, ⟨179, true, (62343/500000)⟩, ⟨479, true, (112659/1000000)⟩, ⟨147, true, (155719/1000000)⟩, ⟨127, false, (605693/1000000)⟩, ⟨13, true, (161013/500000)⟩, ⟨237, true, (1619/12500)⟩, ⟨248, true, (114047/1000000)⟩, ⟨148, true, (81597/250000)⟩, ⟨123, true, (549/1600)⟩, ⟨59, true, (337723/1000000)⟩, ⟨14, true, (385259/1000000)⟩, ⟨39, true, (380229/1000000)⟩, ⟨24, true, (292479/1000000)⟩, ⟨137, true, (118517/1000000)⟩, ⟨369, true, (38959/250000)⟩, ⟨139, true, (222713/1000000)⟩, ⟨156, true, (68013/500000)⟩, ⟨146, true, (167701/1000000)⟩, ⟨138, true, (108631/1000000)⟩, ⟨36, true, (131393/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨359, false, (358331/500000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨249, false, (26860140121/31250000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨59, false, (313954930629/500000000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨25, false, (130239092533/200000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 18, 19, 21, 24, 28, 31, 32, 33, 35, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 91, 92, 93, 94, 97, 98, 99, 100, 103, 105, 106, 108, 109, 110, 111, 112, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [39, 54, 74, 22, 12, 55, 48], ⟨569, true, (77153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [40, 55, 75, 23, 72, 54, 4], ⟨679, true, (25169/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [39, 21, 76, 77, 17, 70, 69], ⟨246, true, (170437/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [40, 22, 77, 78, 79, 54, 8], ⟨467, true, (101927/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [40, 3, 76, 79, 82, 18], ⟨36, true, (18021/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [41, 4, 77, 80, 45, 29], ⟨356, false, (722237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [40, 62, 71, 14, 86, 1, 81], ⟨67, true, (49669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [41, 63, 72, 15, 70, 25, 55], ⟨179, true, (66053/500000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (66053/500000)⟩, ⟨67, true, (49669/500000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨36, true, (18021/125000)⟩, ⟨467, true, (101927/1000000)⟩, ⟨246, true, (170437/500000)⟩, ⟨679, true, (25169/200000)⟩, ⟨569, true, (77153/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 28, 72, 5, 77, 66, 29], ⟨368, true, (49561/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [35, 13, 62, 68, 91, 24, 88], ⟨27, true, (1389/10000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 14, 63, 69, 21, 77, 73], ⟨127, true, (5276/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 15, 64, 70, 65, 31, 57], ⟨167, true, (50947/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 13, 28, 68, 70, 62, 22], ⟨478, true, (58897/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 58, 60, 14, 91, 20, 90], ⟨37, true, (176263/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [37, 59, 61, 15, 84, 25, 83], ⟨237, true, (357/2500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 60, 62, 16, 17, 69, 6], ⟨367, true, (12277/100000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (12277/100000)⟩, ⟨237, true, (357/2500)⟩, ⟨37, true, (176263/1000000)⟩, ⟨478, true, (58897/500000)⟩, ⟨167, true, (50947/500000)⟩, ⟨127, true, (5276/15625)⟩, ⟨27, true, (1389/10000)⟩, ⟨368, true, (49561/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [28, 58], ⟨259, true, (125469/500000)⟩⟩, ⟨.polynomial 33, [84, 45], ⟨249, true, (21897/50000)⟩⟩, ⟨.polynomial 34, [14, 6], ⟨124, true, (710671/1000000)⟩⟩, ⟨.polynomial 35, [9, 95, 85], ⟨24, true, (3249/10000)⟩⟩, ⟨.polynomial 36, [15, 92, 37], ⟨39, true, (98251/250000)⟩⟩, ⟨.polynomial 37, [96, 93, 20], ⟨59, true, (170153/500000)⟩⟩, ⟨.polynomial 38, [15, 94, 20], ⟨79, true, (318183/1000000)⟩⟩, ⟨.polynomial 39, [8, 88, 79], ⟨235, true, (411/1250)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (411/1250)⟩, ⟨79, true, (318183/1000000)⟩, ⟨59, true, (170153/500000)⟩, ⟨39, true, (98251/250000)⟩, ⟨24, true, (3249/10000)⟩, ⟨124, true, (710671/1000000)⟩, ⟨249, true, (21897/50000)⟩, ⟨259, true, (125469/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [83, 8, 20], ⟨346, true, (317697/1000000)⟩⟩, ⟨.polynomial 41, [81, 78, 25], ⟨359, true, (65609/200000)⟩⟩, ⟨.polynomial 42, [31, 13, 71], ⟨148, true, (366513/1000000)⟩⟩, ⟨.polynomial 1, [109, 5, 106, 105, 65], ⟨25, true, (238669/1000000)⟩⟩, ⟨.polynomial 2, [106, 100, 7, 103, 64], ⟨36, true, (7303/50000)⟩⟩, ⟨.polynomial 43, [40, 38, 98, 10, 58], ⟨234, true, (7983/62500)⟩⟩, ⟨.polynomial 3, [41, 88, 99, 90, 65], ⟨138, true, (58879/500000)⟩⟩, ⟨.polynomial 4, [44, 97, 107, 12, 75], ⟨147, true, (253/1600)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (253/1600)⟩, ⟨138, true, (58879/500000)⟩, ⟨234, true, (7983/62500)⟩, ⟨36, true, (7303/50000)⟩, ⟨25, true, (238669/1000000)⟩, ⟨148, true, (366513/1000000)⟩, ⟨359, true, (65609/200000)⟩, ⟨346, true, (317697/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨147, true, (253/1600)⟩, ⟨138, true, (58879/500000)⟩, ⟨234, true, (7983/62500)⟩, ⟨36, true, (7303/50000)⟩, ⟨25, true, (238669/1000000)⟩, ⟨148, true, (366513/1000000)⟩, ⟨359, true, (65609/200000)⟩, ⟨346, true, (317697/1000000)⟩, ⟨235, true, (411/1250)⟩, ⟨79, true, (318183/1000000)⟩, ⟨59, true, (170153/500000)⟩, ⟨24, true, (3249/10000)⟩, ⟨124, true, (710671/1000000)⟩, ⟨249, true, (21897/50000)⟩, ⟨259, true, (125469/500000)⟩, ⟨237, true, (357/2500)⟩, ⟨37, true, (176263/1000000)⟩, ⟨478, true, (58897/500000)⟩, ⟨127, true, (5276/15625)⟩, ⟨27, true, (1389/10000)⟩, ⟨179, true, (66053/500000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨127, false, (605693/1000000)⟩, ⟨123, true, (549/1600)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨249, false, (26860140121/31250000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨59, false, (313954930629/500000000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨25, false, (130239092533/200000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 26, 38, 43, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [2, 5, 12, 57, 27], ⟨248, true, (64871/500000)⟩⟩, ⟨.polynomial 5, [13, 55, 64, 60, 34], ⟨146, true, (85037/500000)⟩⟩, ⟨.polynomial 7, [25, 50, 64, 58, 32], ⟨139, true, (45991/200000)⟩⟩, ⟨.polynomial 8, [15, 51, 65, 55, 33], ⟨149, true, (62121/500000)⟩⟩, ⟨.polynomial 9, [27, 75, 58, 8, 67, 78, 41], ⟨236, true, (83617/500000)⟩⟩, ⟨.polynomial 11, [71, 75, 57, 81, 17, 76, 35], ⟨46, true, (126441/1000000)⟩⟩, ⟨.polynomial 13, [77, 3, 74, 62, 16, 60, 45], ⟨569, true, (4037/25000)⟩⟩, ⟨.polynomial 45, [3, 2, 69, 14, 20, 61, 39], ⟨369, true, (43133/250000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (43133/250000)⟩, ⟨569, true, (4037/25000)⟩, ⟨46, true, (126441/1000000)⟩, ⟨236, true, (83617/500000)⟩, ⟨149, true, (62121/500000)⟩, ⟨139, true, (45991/200000)⟩, ⟨146, true, (85037/500000)⟩, ⟨248, true, (64871/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [20, 61, 4, 23, 70, 66, 39], ⟨137, true, (127723/1000000)⟩⟩, ⟨.polynomial 46, [23, 81, 19, 74, 84, 60, 52], ⟨479, true, (124283/1000000)⟩⟩, ⟨.polynomial 47, [84, 56, 16, 80, 20, 64, 48], ⟨156, true, (28407/200000)⟩⟩, ⟨.polynomial 18, [14, 81, 65], ⟨13, true, (16603/50000)⟩⟩, ⟨.polynomial 19, [15, 80, 4], ⟨39, true, (51449/125000)⟩⟩, ⟨.polynomial 20, [7, 83, 11], ⟨14, true, (77903/200000)⟩⟩, ⟨.polynomial 23, [85, 84, 3], ⟨15, true, (65607/200000)⟩⟩, ⟨.polynomial 24, [86, 83, 8], ⟨59, true, (8687/25000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (8687/25000)⟩, ⟨15, true, (65607/200000)⟩, ⟨14, true, (77903/200000)⟩, ⟨39, true, (51449/125000)⟩, ⟨13, true, (16603/50000)⟩, ⟨156, true, (28407/200000)⟩, ⟨479, true, (124283/1000000)⟩, ⟨137, true, (127723/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [11, 79, 70], ⟨123, true, (176617/500000)⟩⟩, ⟨.polynomial 48, [75, 70, 7], ⟨349, true, (310283/1000000)⟩⟩, ⟨.polynomial 27, [18, 35, 63], ⟨148, true, (368919/1000000)⟩⟩, ⟨.polynomial 30, [2, 41], ⟨237, true, (36023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 85, 92, 39, 6, 32], ⟨147, true, (158739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [65, 86, 93, 40, 5, 35, 70], ⟨579, true, (30501/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 83, 90, 98, 96, 30, 28], ⟨356, true, (380067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [64, 81, 95, 39, 8, 79, 75], ⟨157, true, (100909/500000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (100909/500000)⟩, ⟨356, true, (380067/1000000)⟩, ⟨579, true, (30501/200000)⟩, ⟨147, true, (158739/1000000)⟩, ⟨237, true, (36023/250000)⟩, ⟨148, true, (368919/1000000)⟩, ⟨349, true, (310283/1000000)⟩, ⟨123, true, (176617/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [63, 78, 94, 27, 8, 30, 72], ⟨569, true, (6507/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 79, 95, 28, 34, 78, 45], ⟨679, true, (4181/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [63, 15, 96, 97, 98, 77, 5], ⟨467, true, (25589/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [63, 2, 95, 98, 101, 14], ⟨36, true, (148813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 83, 92, 8, 104, 0, 99], ⟨67, true, (99913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 84, 93, 9, 91, 26, 77], ⟨179, true, (133003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 84, 93, 25, 43, 12, 26], ⟨469, true, (195373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 10, 49, 96, 98, 88, 32], ⟨378, true, (19129/200000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (19129/200000)⟩, ⟨469, true, (195373/1000000)⟩, ⟨179, true, (133003/1000000)⟩, ⟨67, true, (99913/1000000)⟩, ⟨36, true, (148813/1000000)⟩, ⟨467, true, (25589/250000)⟩, ⟨679, true, (4181/31250)⟩, ⟨569, true, (6507/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨378, true, (19129/200000)⟩, ⟨469, true, (195373/1000000)⟩, ⟨179, true, (133003/1000000)⟩, ⟨67, true, (99913/1000000)⟩, ⟨467, true, (25589/250000)⟩, ⟨679, true, (4181/31250)⟩, ⟨569, true, (6507/40000)⟩, ⟨157, true, (100909/500000)⟩, ⟨356, true, (380067/1000000)⟩, ⟨579, true, (30501/200000)⟩, ⟨147, true, (158739/1000000)⟩, ⟨148, true, (368919/1000000)⟩, ⟨123, true, (176617/500000)⟩, ⟨59, true, (8687/25000)⟩, ⟨14, true, (77903/200000)⟩, ⟨13, true, (16603/50000)⟩, ⟨479, true, (124283/1000000)⟩, ⟨137, true, (127723/1000000)⟩, ⟨46, true, (126441/1000000)⟩, ⟨146, true, (85037/500000)⟩, ⟨248, true, (64871/500000)⟩, ⟨235, true, (411/1250)⟩, ⟨24, true, (3249/10000)⟩, ⟨124, true, (710671/1000000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨249, false, (26860140121/31250000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨59, false, (313954930629/500000000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 22, 23, 26, 30, 31, 40, 43, 44, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [27, 16, 53, 58, 78, 22, 75], ⟨27, true, (3569/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [28, 17, 54, 59, 13, 24, 63], ⟨127, true, (85553/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 18, 55, 60, 56, 21, 48], ⟨167, true, (102177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 10, 20, 58, 60, 53, 14], ⟨478, true, (15289/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 49, 51, 11, 78, 19, 77], ⟨37, true, (177409/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [30, 50, 52, 12, 26, 17, 72], ⟨237, true, (149641/1000000)⟩⟩, ⟨.polynomial 32, [19, 49], ⟨259, true, (64547/250000)⟩⟩, ⟨.polynomial 33, [30, 36], ⟨249, true, (22423/50000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (22423/50000)⟩, ⟨259, true, (64547/250000)⟩, ⟨237, true, (149641/1000000)⟩, ⟨37, true, (177409/1000000)⟩, ⟨478, true, (15289/125000)⟩, ⟨167, true, (102177/1000000)⟩, ⟨127, true, (85553/250000)⟩, ⟨27, true, (3569/25000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [12, 5], ⟨124, true, (711383/1000000)⟩⟩, ⟨.polynomial 35, [8, 81, 74], ⟨24, true, (8219/25000)⟩⟩, ⟨.polynomial 49, [28, 78, 11], ⟨49, true, (207407/500000)⟩⟩, ⟨.polynomial 37, [82, 79, 17], ⟨59, true, (13947/40000)⟩⟩, ⟨.polynomial 38, [15, 80, 17], ⟨79, true, (65341/200000)⟩⟩, ⟨.polynomial 39, [7, 77, 68], ⟨235, true, (335641/1000000)⟩⟩, ⟨.polynomial 41, [69, 67, 23], ⟨359, true, (67701/200000)⟩⟩, ⟨.polynomial 42, [25, 11, 60], ⟨148, true, (374051/1000000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (374051/1000000)⟩, ⟨359, true, (67701/200000)⟩, ⟨235, true, (335641/1000000)⟩, ⟨79, true, (65341/200000)⟩, ⟨59, true, (13947/40000)⟩, ⟨49, true, (207407/500000)⟩, ⟨24, true, (8219/25000)⟩, ⟨124, true, (711383/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [94, 4, 91, 90, 55], ⟨25, true, (239611/1000000)⟩⟩, ⟨.polynomial 43, [29, 37, 84, 8, 47], ⟨234, true, (67969/500000)⟩⟩, ⟨.polynomial 3, [30, 75, 85, 77, 54], ⟨138, true, (119197/1000000)⟩⟩, ⟨.polynomial 4, [33, 84, 91, 10, 63], ⟨147, true, (158841/1000000)⟩⟩, ⟨.polynomial 44, [2, 4, 11, 77, 48], ⟨248, true, (67227/500000)⟩⟩, ⟨.polynomial 5, [12, 75, 84, 80, 55], ⟨146, true, (6807/40000)⟩⟩, ⟨.polynomial 7, [34, 70, 84, 78, 53], ⟨139, true, (231097/1000000)⟩⟩, ⟨.polynomial 8, [14, 71, 85, 75, 54], ⟨149, true, (124323/1000000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (124323/1000000)⟩, ⟨139, true, (231097/1000000)⟩, ⟨146, true, (6807/40000)⟩, ⟨248, true, (67227/500000)⟩, ⟨147, true, (158841/1000000)⟩, ⟨138, true, (119197/1000000)⟩, ⟨234, true, (67969/500000)⟩, ⟨25, true, (239611/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [36, 95, 78, 7, 87, 98, 62], ⟨236, true, (168807/1000000)⟩⟩, ⟨.polynomial 11, [91, 95, 77, 101, 16, 96, 56], ⟨46, true, (126521/1000000)⟩⟩, ⟨.polynomial 50, [82, 94, 80, 14, 34, 95, 65], ⟨156, true, (145581/1000000)⟩⟩, ⟨.polynomial 51, [101, 90, 35, 104, 98, 39, 58], ⟨36, true, (2341/15625)⟩⟩, ⟨.polynomial 52, [100, 13, 15, 88, 17, 83, 69], ⟨479, true, (126529/1000000)⟩⟩, ⟨.polynomial 13, [100, 6, 97, 85, 17, 83, 69], ⟨569, true, (162833/1000000)⟩⟩, ⟨.polynomial 53, [78, 5, 92, 38, 23, 84, 61], ⟨369, true, (35403/200000)⟩⟩, ⟨.polynomial 14, [22, 84, 7, 25, 93, 89, 63], ⟨137, true, (128803/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (128803/1000000)⟩, ⟨369, true, (35403/200000)⟩, ⟨569, true, (162833/1000000)⟩, ⟨479, true, (126529/1000000)⟩, ⟨36, true, (2341/15625)⟩, ⟨156, true, (145581/1000000)⟩, ⟨46, true, (126521/1000000)⟩, ⟨236, true, (168807/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [14, 77, 23, 32, 44, 28, 60], ⟨278, true, (142361/1000000)⟩⟩, ⟨.polynomial 18, [5, 103, 87], ⟨13, true, (20989/62500)⟩⟩, ⟨.polynomial 19, [6, 102, 3], ⟨39, true, (419839/1000000)⟩⟩, ⟨.polynomial 20, [9, 105, 13], ⟨14, true, (6089/15625)⟩⟩, ⟨.polynomial 23, [107, 106, 9], ⟨15, true, (331581/1000000)⟩⟩, ⟨.polynomial 24, [108, 105, 7], ⟨59, true, (348833/1000000)⟩⟩, ⟨.polynomial 25, [13, 101, 92], ⟨123, true, (354807/1000000)⟩⟩, ⟨.polynomial 48, [97, 92, 10], ⟨349, true, (312529/1000000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (312529/1000000)⟩, ⟨123, true, (354807/1000000)⟩, ⟨59, true, (348833/1000000)⟩, ⟨15, true, (331581/1000000)⟩, ⟨14, true, (6089/15625)⟩, ⟨39, true, (419839/1000000)⟩, ⟨13, true, (20989/62500)⟩, ⟨278, true, (142361/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [20, 36, 85], ⟨148, true, (374153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [85, 106, 113, 40, 5, 32], ⟨147, true, (39717/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [86, 107, 114, 41, 4, 35, 91], ⟨579, true, (76873/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [86, 104, 111, 119, 117, 29, 28], ⟨356, true, (386589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [86, 102, 116, 39, 7, 100, 96], ⟨157, true, (101111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [85, 99, 115, 17, 7, 30, 93], ⟨569, true, (164357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 100, 116, 18, 33, 99, 48], ⟨679, true, (33859/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [85, 20, 117, 118, 37, 113, 38], ⟨246, true, (351629/1000000)⟩⟩]
def state18 : List Endpoint := [⟨246, true, (351629/1000000)⟩, ⟨679, true, (33859/250000)⟩, ⟨569, true, (164357/1000000)⟩, ⟨157, true, (101111/500000)⟩, ⟨356, true, (386589/1000000)⟩, ⟨579, true, (76873/500000)⟩, ⟨147, true, (39717/250000)⟩, ⟨148, true, (374153/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨246, true, (351629/1000000)⟩, ⟨679, true, (33859/250000)⟩, ⟨569, true, (164357/1000000)⟩, ⟨157, true, (101111/500000)⟩, ⟨356, true, (386589/1000000)⟩, ⟨579, true, (76873/500000)⟩, ⟨147, true, (39717/250000)⟩, ⟨148, true, (374153/1000000)⟩, ⟨349, true, (312529/1000000)⟩, ⟨123, true, (354807/1000000)⟩, ⟨59, true, (348833/1000000)⟩, ⟨39, true, (419839/1000000)⟩, ⟨13, true, (20989/62500)⟩, ⟨278, true, (142361/1000000)⟩, ⟨137, true, (128803/1000000)⟩, ⟨479, true, (126529/1000000)⟩, ⟨156, true, (145581/1000000)⟩, ⟨46, true, (126521/1000000)⟩, ⟨236, true, (168807/1000000)⟩, ⟨149, true, (124323/1000000)⟩, ⟨139, true, (231097/1000000)⟩, ⟨146, true, (6807/40000)⟩, ⟨248, true, (67227/500000)⟩, ⟨138, true, (119197/1000000)⟩, ⟨235, true, (335641/1000000)⟩, ⟨24, true, (8219/25000)⟩, ⟨124, true, (711383/1000000)⟩, ⟨249, true, (22423/50000)⟩, ⟨237, true, (149641/1000000)⟩, ⟨127, true, (85553/250000)⟩, ⟨378, true, (19129/200000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨59, false, (313954930629/500000000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 29, 34, 38, 39, 40, 42, 46, 48, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [44, 16, 76, 77, 78, 57, 6], ⟨467, true, (819/8000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [44, 3, 75, 78, 81, 12], ⟨36, true, (30007/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [43, 63, 72, 30, 84, 0, 79], ⟨67, true, (3127/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [44, 64, 73, 31, 71, 23, 57], ⟨179, true, (16643/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 64, 73, 22, 76, 70, 62], ⟨456, true, (147909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 65, 74, 23, 32, 13, 24], ⟨469, true, (3082/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [46, 66, 75, 24, 19, 36, 57], ⟨678, true, (50201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 28, 76, 7, 80, 70, 30], ⟨368, true, (20717/200000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (20717/200000)⟩, ⟨678, true, (50201/500000)⟩, ⟨469, true, (3082/15625)⟩, ⟨456, true, (147909/1000000)⟩, ⟨179, true, (16643/125000)⟩, ⟨67, true, (3127/31250)⟩, ⟨36, true, (30007/200000)⟩, ⟨467, true, (819/8000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 14, 37, 79, 81, 71, 31], ⟨378, true, (95799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [43, 24, 68, 73, 93, 34, 90], ⟨27, true, (7161/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 25, 69, 74, 19, 36, 78], ⟨127, true, (171383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 26, 70, 75, 71, 32, 63], ⟨167, true, (102189/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 15, 26, 73, 75, 68, 19], ⟨478, true, (30717/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [45, 64, 66, 16, 93, 25, 92], ⟨37, true, (177839/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [46, 65, 67, 17, 38, 23, 87], ⟨237, true, (150601/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 66, 68, 18, 19, 75, 7], ⟨367, true, (2018/15625)⟩⟩]
def state20 : List Endpoint := [⟨367, true, (2018/15625)⟩, ⟨237, true, (150601/1000000)⟩, ⟨37, true, (177839/1000000)⟩, ⟨478, true, (30717/250000)⟩, ⟨167, true, (102189/1000000)⟩, ⟨127, true, (171383/500000)⟩, ⟨27, true, (7161/50000)⟩, ⟨378, true, (95799/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [26, 65], ⟨259, true, (129597/500000)⟩⟩, ⟨.polynomial 33, [43, 53], ⟨249, true, (448909/1000000)⟩⟩, ⟨.polynomial 34, [17, 6], ⟨124, true, (355707/500000)⟩⟩, ⟨.polynomial 35, [9, 97, 90], ⟨24, true, (16461/50000)⟩⟩, ⟨.polynomial 49, [37, 94, 14], ⟨49, true, (416769/1000000)⟩⟩, ⟨.polynomial 37, [98, 95, 23], ⟨59, true, (350357/1000000)⟩⟩, ⟨.polynomial 38, [19, 96, 23], ⟨79, true, (657/2000)⟩⟩, ⟨.polynomial 39, [8, 93, 84], ⟨235, true, (336601/1000000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (336601/1000000)⟩, ⟨79, true, (657/2000)⟩, ⟨59, true, (350357/1000000)⟩, ⟨49, true, (416769/1000000)⟩, ⟨24, true, (16461/50000)⟩, ⟨124, true, (355707/500000)⟩, ⟨249, true, (448909/1000000)⟩, ⟨259, true, (129597/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨235, true, (336601/1000000)⟩, ⟨79, true, (657/2000)⟩, ⟨59, true, (350357/1000000)⟩, ⟨49, true, (416769/1000000)⟩, ⟨24, true, (16461/50000)⟩, ⟨124, true, (355707/500000)⟩, ⟨249, true, (448909/1000000)⟩, ⟨259, true, (129597/500000)⟩, ⟨367, true, (2018/15625)⟩, ⟨237, true, (150601/1000000)⟩, ⟨37, true, (177839/1000000)⟩, ⟨478, true, (30717/250000)⟩, ⟨127, true, (171383/500000)⟩, ⟨27, true, (7161/50000)⟩, ⟨378, true, (95799/1000000)⟩, ⟨678, true, (50201/500000)⟩, ⟨456, true, (147909/1000000)⟩, ⟨179, true, (16643/125000)⟩, ⟨467, true, (819/8000)⟩, ⟨356, true, (386589/1000000)⟩, ⟨579, true, (76873/500000)⟩, ⟨147, true, (39717/250000)⟩, ⟨123, true, (354807/1000000)⟩, ⟨248, true, (67227/500000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 23, 28, 29, 30, 33, 46, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [53, 51, 20], ⟨359, true, (169873/500000)⟩⟩, ⟨.polynomial 42, [22, 12, 44], ⟨148, true, (23421/62500)⟩⟩, ⟨.polynomial 55, [20, 13, 17], ⟨468, true, (65129/200000)⟩⟩, ⟨.polynomial 1, [79, 5, 76, 75, 40], ⟨25, true, (1199/5000)⟩⟩, ⟨.polynomial 43, [26, 27, 69, 9, 34], ⟨234, true, (138219/1000000)⟩⟩, ⟨.polynomial 3, [27, 60, 70, 62, 40], ⟨138, true, (119421/1000000)⟩⟩, ⟨.polynomial 44, [1, 4, 11, 61, 34], ⟨248, true, (67773/500000)⟩⟩, ⟨.polynomial 5, [12, 59, 68, 64, 40], ⟨146, true, (8509/50000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (8509/50000)⟩, ⟨248, true, (67773/500000)⟩, ⟨138, true, (119421/1000000)⟩, ⟨234, true, (138219/1000000)⟩, ⟨25, true, (1199/5000)⟩, ⟨468, true, (65129/200000)⟩, ⟨148, true, (23421/62500)⟩, ⟨359, true, (169873/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [30, 54, 68, 62, 39], ⟨139, true, (9251/40000)⟩⟩, ⟨.polynomial 8, [14, 55, 69, 59, 40], ⟨149, true, (62163/500000)⟩⟩, ⟨.polynomial 9, [32, 79, 62, 6, 71, 82, 46], ⟨236, true, (84529/500000)⟩⟩, ⟨.polynomial 11, [75, 79, 61, 85, 16, 80, 42], ⟨46, true, (5061/40000)⟩⟩, ⟨.polynomial 50, [66, 78, 64, 14, 31, 79, 49], ⟨156, true, (18313/125000)⟩⟩, ⟨.polynomial 51, [85, 74, 32, 88, 82, 35, 44], ⟨36, true, (75369/500000)⟩⟩, ⟨.polynomial 52, [84, 13, 15, 72, 17, 67, 53], ⟨479, true, (31781/250000)⟩⟩, ⟨.polynomial 54, [10, 58, 20, 29, 37, 26, 43], ⟨278, true, (143181/1000000)⟩⟩]
def state23 : List Endpoint := [⟨278, true, (143181/1000000)⟩, ⟨479, true, (31781/250000)⟩, ⟨36, true, (75369/500000)⟩, ⟨156, true, (18313/125000)⟩, ⟨46, true, (5061/40000)⟩, ⟨236, true, (84529/500000)⟩, ⟨149, true, (62163/500000)⟩, ⟨139, true, (9251/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 18, [2, 84, 68], ⟨13, true, (168369/500000)⟩⟩, ⟨.polynomial 20, [5, 85, 9], ⟨14, true, (77941/200000)⟩⟩, ⟨.polynomial 23, [87, 86, 5], ⟨15, true, (41563/125000)⟩⟩, ⟨.polynomial 25, [8, 80, 71], ⟨123, true, (177529/500000)⟩⟩, ⟨.polynomial 48, [76, 71, 5], ⟨349, true, (78281/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [63, 84, 91, 34, 3, 26], ⟨147, true, (158873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [64, 85, 92, 35, 24, 29, 69], ⟨579, true, (154111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 82, 89, 97, 95, 23, 22], ⟨356, true, (48427/125000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (48427/125000)⟩, ⟨579, true, (154111/1000000)⟩, ⟨147, true, (158873/1000000)⟩, ⟨349, true, (78281/250000)⟩, ⟨123, true, (177529/500000)⟩, ⟨15, true, (41563/125000)⟩, ⟨14, true, (77941/200000)⟩, ⟨13, true, (168369/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [64, 80, 94, 34, 5, 78, 74], ⟨157, true, (202327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [65, 81, 95, 35, 94, 1, 41], ⟨567, true, (1731/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [64, 78, 94, 12, 28, 25, 72], ⟨569, true, (659/4000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 79, 95, 13, 28, 78, 44], ⟨679, true, (6789/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [64, 15, 96, 97, 32, 92, 33], ⟨246, true, (351807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [63, 82, 91, 38, 103, 15, 98], ⟨67, true, (100151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [64, 83, 92, 39, 90, 21, 76], ⟨179, true, (66583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [64, 83, 92, 20, 95, 89, 81], ⟨456, true, (147911/1000000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (147911/1000000)⟩, ⟨179, true, (66583/500000)⟩, ⟨67, true, (100151/1000000)⟩, ⟨246, true, (351807/1000000)⟩, ⟨679, true, (6789/50000)⟩, ⟨569, true, (659/4000)⟩, ⟨567, true, (1731/12500)⟩, ⟨157, true, (202327/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 84, 93, 21, 38, 11, 22], ⟨469, true, (197399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 85, 94, 22, 17, 47, 76], ⟨678, true, (100541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 26, 95, 5, 99, 89, 28], ⟨368, true, (103681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 13, 47, 98, 100, 90, 29], ⟨378, true, (95823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [63, 21, 87, 92, 112, 40, 109], ⟨27, true, (71637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 22, 88, 93, 17, 42, 97], ⟨127, true, (85717/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 23, 89, 94, 90, 30, 82], ⟨167, true, (10219/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [63, 13, 47, 92, 94, 87, 36], ⟨478, true, (30739/250000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (30739/250000)⟩, ⟨167, true, (10219/100000)⟩, ⟨127, true, (85717/250000)⟩, ⟨27, true, (71637/500000)⟩, ⟨378, true, (95823/1000000)⟩, ⟨368, true, (103681/1000000)⟩, ⟨678, true, (100541/1000000)⟩, ⟨469, true, (197399/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (30739/250000)⟩, ⟨167, true, (10219/100000)⟩, ⟨127, true, (85717/250000)⟩, ⟨27, true, (71637/500000)⟩, ⟨378, true, (95823/1000000)⟩, ⟨368, true, (103681/1000000)⟩, ⟨678, true, (100541/1000000)⟩, ⟨469, true, (197399/1000000)⟩, ⟨456, true, (147911/1000000)⟩, ⟨179, true, (66583/500000)⟩, ⟨67, true, (100151/1000000)⟩, ⟨679, true, (6789/50000)⟩, ⟨569, true, (659/4000)⟩, ⟨157, true, (202327/1000000)⟩, ⟨356, true, (48427/125000)⟩, ⟨579, true, (154111/1000000)⟩, ⟨147, true, (158873/1000000)⟩, ⟨123, true, (177529/500000)⟩, ⟨14, true, (77941/200000)⟩, ⟨13, true, (168369/500000)⟩, ⟨46, true, (5061/40000)⟩, ⟨149, true, (62163/500000)⟩, ⟨146, true, (8509/50000)⟩, ⟨248, true, (67773/500000)⟩, ⟨235, true, (336601/1000000)⟩, ⟨59, true, (350357/1000000)⟩, ⟨124, true, (355707/500000)⟩, ⟨467, true, (819/8000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 22, 23, 28, 30, 32, 33, 40, 42, 45, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 47, 48, 13, 75, 19, 74], ⟨37, true, (177943/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [30, 48, 49, 14, 25, 18, 69], ⟨237, true, (7537/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 49, 50, 15, 16, 57, 7], ⟨367, true, (16159/125000)⟩⟩, ⟨.polynomial 32, [28, 48], ⟨259, true, (130163/500000)⟩⟩, ⟨.polynomial 33, [30, 37], ⟨249, true, (448929/1000000)⟩⟩, ⟨.polynomial 34, [32, 6], ⟨124, true, (142283/200000)⟩⟩, ⟨.polynomial 35, [9, 79, 72], ⟨24, true, (164637/500000)⟩⟩, ⟨.polynomial 49, [27, 76, 14], ⟨49, true, (104231/250000)⟩⟩]
def state27 : List Endpoint := [⟨49, true, (104231/250000)⟩, ⟨24, true, (164637/500000)⟩, ⟨124, true, (142283/200000)⟩, ⟨249, true, (448929/1000000)⟩, ⟨259, true, (130163/500000)⟩, ⟨367, true, (16159/125000)⟩, ⟨237, true, (7537/50000)⟩, ⟨37, true, (177943/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [80, 77, 20], ⟨59, true, (1403/4000)⟩⟩, ⟨.polynomial 38, [19, 78, 20], ⟨79, true, (328931/1000000)⟩⟩, ⟨.polynomial 39, [8, 75, 66], ⟨235, true, (16837/50000)⟩⟩, ⟨.polynomial 41, [67, 65, 26], ⟨359, true, (340111/1000000)⟩⟩, ⟨.polynomial 42, [28, 12, 59], ⟨148, true, (374829/1000000)⟩⟩, ⟨.polynomial 55, [40, 13, 19], ⟨468, true, (20367/62500)⟩⟩, ⟨.polynomial 1, [93, 5, 90, 89, 55], ⟨25, true, (47969/200000)⟩⟩, ⟨.polynomial 43, [32, 38, 83, 9, 49], ⟨234, true, (13873/100000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (13873/100000)⟩, ⟨25, true, (47969/200000)⟩, ⟨468, true, (20367/62500)⟩, ⟨148, true, (374829/1000000)⟩, ⟨359, true, (340111/1000000)⟩, ⟨235, true, (16837/50000)⟩, ⟨79, true, (328931/1000000)⟩, ⟨59, true, (1403/4000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [33, 74, 84, 76, 55], ⟨138, true, (119457/1000000)⟩⟩, ⟨.polynomial 4, [35, 83, 90, 11, 63], ⟨147, true, (79437/500000)⟩⟩, ⟨.polynomial 44, [2, 5, 12, 76, 50], ⟨248, true, (135781/1000000)⟩⟩, ⟨.polynomial 7, [36, 68, 82, 76, 54], ⟨139, true, (231303/1000000)⟩⟩, ⟨.polynomial 9, [37, 92, 75, 5, 84, 95, 60], ⟨236, true, (1691/10000)⟩⟩, ⟨.polynomial 50, [78, 90, 76, 12, 35, 91, 62], ⟨156, true, (73321/500000)⟩⟩, ⟨.polynomial 51, [97, 86, 36, 100, 94, 39, 57], ⟨36, true, (7543/50000)⟩⟩, ⟨.polynomial 52, [96, 11, 13, 84, 15, 79, 66], ⟨479, true, (127241/1000000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (127241/1000000)⟩, ⟨36, true, (7543/50000)⟩, ⟨156, true, (73321/500000)⟩, ⟨236, true, (1691/10000)⟩, ⟨139, true, (231303/1000000)⟩, ⟨248, true, (135781/1000000)⟩, ⟨147, true, (79437/500000)⟩, ⟨138, true, (119457/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [8, 71, 18, 28, 41, 24, 56], ⟨278, true, (143327/1000000)⟩⟩, ⟨.polynomial 18, [2, 96, 80], ⟨13, true, (16843/50000)⟩⟩, ⟨.polynomial 23, [98, 97, 4], ⟨15, true, (166321/500000)⟩⟩, ⟨.polynomial 25, [6, 91, 82], ⟨123, true, (3551/10000)⟩⟩, ⟨.polynomial 48, [87, 82, 4], ⟨349, true, (313241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [75, 95, 102, 32, 20, 25, 79], ⟨579, true, (154331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 92, 99, 107, 105, 19, 18], ⟨356, true, (96893/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [75, 90, 104, 30, 4, 88, 84], ⟨157, true, (202343/1000000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (202343/1000000)⟩, ⟨356, true, (96893/250000)⟩, ⟨579, true, (154331/1000000)⟩, ⟨349, true, (313241/1000000)⟩, ⟨123, true, (3551/10000)⟩, ⟨15, true, (166321/500000)⟩, ⟨13, true, (16843/50000)⟩, ⟨278, true, (143327/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [76, 91, 105, 31, 104, 1, 40], ⟨567, true, (27701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 88, 104, 10, 24, 21, 82], ⟨569, true, (82429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 89, 105, 11, 24, 88, 43], ⟨679, true, (67927/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [75, 13, 106, 107, 28, 102, 29], ⟨246, true, (35183/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [76, 14, 107, 108, 109, 88, 18], ⟨467, true, (12797/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [75, 93, 102, 35, 114, 14, 109], ⟨67, true, (50083/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [76, 94, 103, 36, 101, 18, 87], ⟨179, true, (13317/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 94, 103, 18, 34, 10, 60], ⟨469, true, (197419/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (197419/1000000)⟩, ⟨179, true, (13317/100000)⟩, ⟨67, true, (50083/500000)⟩, ⟨467, true, (12797/125000)⟩, ⟨246, true, (35183/100000)⟩, ⟨679, true, (67927/500000)⟩, ⟨569, true, (82429/500000)⟩, ⟨567, true, (27701/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨469, true, (197419/1000000)⟩, ⟨179, true, (13317/100000)⟩, ⟨67, true, (50083/500000)⟩, ⟨467, true, (12797/125000)⟩, ⟨246, true, (35183/100000)⟩, ⟨679, true, (67927/500000)⟩, ⟨569, true, (82429/500000)⟩, ⟨567, true, (27701/200000)⟩, ⟨157, true, (202343/1000000)⟩, ⟨356, true, (96893/250000)⟩, ⟨579, true, (154331/1000000)⟩, ⟨123, true, (3551/10000)⟩, ⟨13, true, (16843/50000)⟩, ⟨278, true, (143327/1000000)⟩, ⟨479, true, (127241/1000000)⟩, ⟨236, true, (1691/10000)⟩, ⟨248, true, (135781/1000000)⟩, ⟨147, true, (79437/500000)⟩, ⟨138, true, (119457/1000000)⟩, ⟨468, true, (20367/62500)⟩, ⟨235, true, (16837/50000)⟩, ⟨59, true, (1403/4000)⟩, ⟨24, true, (164637/500000)⟩, ⟨124, true, (142283/200000)⟩, ⟨367, true, (16159/125000)⟩, ⟨167, true, (10219/100000)⟩, ⟨127, true, (85717/250000)⟩, ⟨378, true, (95823/1000000)⟩, ⟨456, true, (147911/1000000)⟩, ⟨46, true, (5061/40000)⟩, ⟨146, true, (8509/50000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨129, false, (7439742221/15625000000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 23, 26, 29, 31, 33, 34, 37, 41, 42, 44, 48, 60, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [40, 57, 66, 15, 13, 27, 50], ⟨678, true, (20113/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 31, 67, 5, 71, 61, 19], ⟨368, true, (6481/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [41, 19, 28, 70, 72, 62, 20], ⟨378, true, (95827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [37, 17, 59, 64, 84, 25, 81], ⟨27, true, (143281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [38, 18, 60, 65, 15, 27, 69], ⟨127, true, (171443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [36, 12, 29, 63, 65, 59, 24], ⟨478, true, (61493/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 56, 57, 14, 83, 18, 82], ⟨37, true, (177957/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [39, 57, 58, 15, 27, 18, 77], ⟨237, true, (3769/25000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (3769/25000)⟩, ⟨37, true, (177957/1000000)⟩, ⟨478, true, (61493/500000)⟩, ⟨127, true, (171443/500000)⟩, ⟨27, true, (143281/1000000)⟩, ⟨378, true, (95827/1000000)⟩, ⟨368, true, (6481/62500)⟩, ⟨678, true, (20113/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 58, 59, 16, 17, 65, 6], ⟨367, true, (129293/1000000)⟩⟩, ⟨.polynomial 32, [30, 57], ⟨259, true, (130309/500000)⟩⟩, ⟨.polynomial 33, [33, 46], ⟨249, true, (44893/100000)⟩⟩, ⟨.polynomial 34, [14, 36], ⟨124, true, (88927/125000)⟩⟩, ⟨.polynomial 35, [8, 87, 80], ⟨24, true, (329281/1000000)⟩⟩, ⟨.polynomial 49, [42, 84, 13], ⟨49, true, (26059/62500)⟩⟩, ⟨.polynomial 37, [88, 85, 20], ⟨59, true, (175429/500000)⟩⟩, ⟨.polynomial 38, [17, 86, 20], ⟨79, true, (16451/50000)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (16451/50000)⟩, ⟨59, true, (175429/500000)⟩, ⟨49, true, (26059/62500)⟩, ⟨24, true, (329281/1000000)⟩, ⟨124, true, (88927/125000)⟩, ⟨249, true, (44893/100000)⟩, ⟨259, true, (130309/500000)⟩, ⟨367, true, (129293/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [8, 83, 74], ⟨235, true, (8419/25000)⟩⟩, ⟨.polynomial 41, [75, 73, 27], ⟨359, true, (340331/1000000)⟩⟩, ⟨.polynomial 42, [35, 12, 68], ⟨148, true, (18743/50000)⟩⟩, ⟨.polynomial 55, [22, 13, 18], ⟨468, true, (325927/1000000)⟩⟩, ⟨.polynomial 1, [101, 5, 98, 97, 64], ⟨25, true, (239857/1000000)⟩⟩, ⟨.polynomial 43, [32, 37, 91, 9, 58], ⟨234, true, (138839/1000000)⟩⟩, ⟨.polynomial 3, [33, 82, 92, 84, 64], ⟨138, true, (119463/1000000)⟩⟩, ⟨.polynomial 44, [1, 4, 11, 83, 58], ⟨248, true, (135833/1000000)⟩⟩]
def state34 : List Endpoint := [⟨248, true, (135833/1000000)⟩, ⟨138, true, (119463/1000000)⟩, ⟨234, true, (138839/1000000)⟩, ⟨25, true, (239857/1000000)⟩, ⟨468, true, (325927/1000000)⟩, ⟨148, true, (18743/50000)⟩, ⟨359, true, (340331/1000000)⟩, ⟨235, true, (8419/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [35, 76, 89, 83, 62], ⟨139, true, (57827/250000)⟩⟩, ⟨.polynomial 8, [13, 77, 90, 80, 63], ⟨149, true, (124327/1000000)⟩⟩, ⟨.polynomial 9, [37, 100, 83, 5, 92, 103, 69], ⟨236, true, (42277/250000)⟩⟩, ⟨.polynomial 50, [86, 98, 84, 12, 36, 99, 71], ⟨156, true, (9167/62500)⟩⟩, ⟨.polynomial 51, [105, 94, 37, 108, 102, 39, 66], ⟨36, true, (75441/500000)⟩⟩, ⟨.polynomial 52, [104, 11, 13, 92, 15, 87, 75], ⟨479, true, (127279/1000000)⟩⟩, ⟨.polynomial 54, [8, 80, 18, 27, 41, 24, 65], ⟨278, true, (448/3125)⟩⟩, ⟨.polynomial 18, [2, 104, 88], ⟨13, true, (168441/500000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (168441/500000)⟩, ⟨278, true, (448/3125)⟩, ⟨479, true, (127279/1000000)⟩, ⟨36, true, (75441/500000)⟩, ⟨156, true, (9167/62500)⟩, ⟨236, true, (42277/250000)⟩, ⟨149, true, (124327/1000000)⟩, ⟨139, true, (57827/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨13, true, (168441/500000)⟩, ⟨278, true, (448/3125)⟩, ⟨479, true, (127279/1000000)⟩, ⟨36, true, (75441/500000)⟩, ⟨156, true, (9167/62500)⟩, ⟨236, true, (42277/250000)⟩, ⟨149, true, (124327/1000000)⟩, ⟨139, true, (57827/250000)⟩, ⟨248, true, (135833/1000000)⟩, ⟨138, true, (119463/1000000)⟩, ⟨468, true, (325927/1000000)⟩, ⟨359, true, (340331/1000000)⟩, ⟨235, true, (8419/25000)⟩, ⟨79, true, (16451/50000)⟩, ⟨59, true, (175429/500000)⟩, ⟨24, true, (329281/1000000)⟩, ⟨124, true, (88927/125000)⟩, ⟨249, true, (44893/100000)⟩, ⟨259, true, (130309/500000)⟩, ⟨367, true, (129293/1000000)⟩, ⟨237, true, (3769/25000)⟩, ⟨37, true, (177957/1000000)⟩, ⟨127, true, (171443/500000)⟩, ⟨27, true, (143281/1000000)⟩, ⟨378, true, (95827/1000000)⟩, ⟨179, true, (13317/100000)⟩, ⟨467, true, (12797/125000)⟩, ⟨147, true, (79437/500000)⟩, ⟨456, true, (147911/1000000)⟩, ⟨46, true, (5061/40000)⟩, ⟨146, true, (8509/50000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨128, false, (823813514743/1000000000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨234, false, (40835962937/62500000000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (96838888121/200000000000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 35, 49, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [73, 72, 4], ⟨15, true, (5198/15625)⟩⟩, ⟨.polynomial 25, [6, 66, 57], ⟨123, true, (88777/250000)⟩⟩, ⟨.polynomial 48, [62, 57, 4], ⟨349, true, (313279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [51, 70, 77, 26, 17, 21, 55], ⟨579, true, (154389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [51, 67, 74, 82, 80, 16, 15], ⟨356, true, (387627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [51, 65, 79, 26, 4, 63, 59], ⟨157, true, (101173/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [52, 66, 80, 27, 79, 1, 34], ⟨567, true, (138513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 63, 79, 10, 21, 18, 58], ⟨569, true, (32981/200000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (32981/200000)⟩, ⟨567, true, (138513/1000000)⟩, ⟨157, true, (101173/500000)⟩, ⟨356, true, (387627/1000000)⟩, ⟨579, true, (154389/1000000)⟩, ⟨349, true, (313279/1000000)⟩, ⟨123, true, (88777/250000)⟩, ⟨15, true, (5198/15625)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 64, 80, 11, 21, 63, 33], ⟨679, true, (135869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 13, 81, 82, 24, 77, 25], ⟨246, true, (175917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 67, 76, 30, 88, 13, 83], ⟨67, true, (100169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [51, 68, 77, 31, 75, 18, 62], ⟨179, true, (133171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 68, 77, 17, 29, 9, 18], ⟨469, true, (7897/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 69, 78, 18, 14, 37, 62], ⟨678, true, (10057/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 44, 79, 4, 83, 73, 23], ⟨368, true, (51849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 42, 37, 82, 84, 74, 24], ⟨378, true, (23957/250000)⟩⟩]
def state37 : List Endpoint := [⟨378, true, (23957/250000)⟩, ⟨368, true, (51849/500000)⟩, ⟨678, true, (10057/100000)⟩, ⟨469, true, (7897/40000)⟩, ⟨179, true, (133171/1000000)⟩, ⟨67, true, (100169/1000000)⟩, ⟨246, true, (175917/500000)⟩, ⟨679, true, (135869/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [50, 18, 71, 76, 96, 31, 93], ⟨27, true, (71641/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 10, 36, 74, 76, 70, 27], ⟨478, true, (122993/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 67, 68, 12, 94, 18, 93], ⟨37, true, (4449/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [51, 68, 69, 13, 31, 17, 88], ⟨237, true, (37691/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 69, 70, 14, 15, 76, 5], ⟨367, true, (1293/10000)⟩⟩, ⟨.polynomial 32, [35, 68], ⟨259, true, (130349/500000)⟩⟩, ⟨.polynomial 35, [5, 96, 89], ⟨24, true, (164641/500000)⟩⟩, ⟨.polynomial 49, [52, 93, 10], ⟨49, true, (8339/20000)⟩⟩]
def state38 : List Endpoint := [⟨49, true, (8339/20000)⟩, ⟨24, true, (164641/500000)⟩, ⟨259, true, (130349/500000)⟩, ⟨367, true, (1293/10000)⟩, ⟨237, true, (37691/250000)⟩, ⟨37, true, (4449/25000)⟩, ⟨478, true, (122993/1000000)⟩, ⟨27, true, (71641/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [97, 94, 16], ⟨59, true, (70181/200000)⟩⟩, ⟨.polynomial 38, [14, 95, 16], ⟨79, true, (164519/500000)⟩⟩, ⟨.polynomial 39, [6, 92, 83], ⟨235, true, (84191/250000)⟩⟩, ⟨.polynomial 41, [84, 82, 23], ⟨359, true, (340389/1000000)⟩⟩, ⟨.polynomial 55, [54, 10, 14], ⟨468, true, (325939/1000000)⟩⟩, ⟨.polynomial 1, [109, 4, 106, 105, 72], ⟨25, true, (119931/500000)⟩⟩, ⟨.polynomial 43, [28, 38, 99, 46, 66], ⟨234, true, (69431/500000)⟩⟩, ⟨.polynomial 3, [29, 90, 100, 92, 72], ⟨138, true, (14933/125000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (14933/125000)⟩, ⟨234, true, (69431/500000)⟩, ⟨25, true, (119931/500000)⟩, ⟨468, true, (325939/1000000)⟩, ⟨359, true, (340389/1000000)⟩, ⟨235, true, (84191/250000)⟩, ⟨79, true, (164519/500000)⟩, ⟨59, true, (70181/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨138, true, (14933/125000)⟩, ⟨234, true, (69431/500000)⟩, ⟨25, true, (119931/500000)⟩, ⟨468, true, (325939/1000000)⟩, ⟨359, true, (340389/1000000)⟩, ⟨235, true, (84191/250000)⟩, ⟨79, true, (164519/500000)⟩, ⟨59, true, (70181/200000)⟩, ⟨49, true, (8339/20000)⟩, ⟨24, true, (164641/500000)⟩, ⟨259, true, (130349/500000)⟩, ⟨367, true, (1293/10000)⟩, ⟨237, true, (37691/250000)⟩, ⟨37, true, (4449/25000)⟩, ⟨478, true, (122993/1000000)⟩, ⟨27, true, (71641/500000)⟩, ⟨378, true, (23957/250000)⟩, ⟨179, true, (133171/1000000)⟩, ⟨356, true, (387627/1000000)⟩, ⟨123, true, (88777/250000)⟩, ⟨149, true, (124327/1000000)⟩, ⟨124, true, (88927/125000)⟩, ⟨249, true, (44893/100000)⟩, ⟨467, true, (12797/125000)⟩, ⟨147, true, (79437/500000)⟩, ⟨456, true, (147911/1000000)⟩, ⟨46, true, (5061/40000)⟩, ⟨146, true, (8509/50000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨158, false, (32577858941/40000000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨134, false, (108779/125000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨124, false, (108779/125000)⟩, ⟨123, false, (40835962937/62500000000)⟩, ⟨235, false, (375403/500000)⟩, ⟨15, false, (130678882671/200000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16221/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 27, 30, 38, 48, 49, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 9, [19, 67, 51, 2, 59, 69, 37], ⟨236, true, (16911/100000)⟩⟩, ⟨.polynomial 50, [54, 65, 52, 8, 19, 66, 39], ⟨156, true, (146683/1000000)⟩⟩, ⟨.polynomial 51, [71, 61, 20, 74, 69, 21, 35], ⟨36, true, (150889/1000000)⟩⟩, ⟨.polynomial 52, [71, 7, 9, 59, 11, 55, 43], ⟨479, true, (15911/125000)⟩⟩, ⟨.polynomial 54, [5, 48, 25, 20, 23, 18, 36], ⟨278, true, (17921/125000)⟩⟩, ⟨.polynomial 23, [72, 71, 3], ⟨15, true, (332683/1000000)⟩⟩, ⟨.polynomial 25, [5, 65, 57], ⟨123, true, (35511/100000)⟩⟩, ⟨.polynomial 48, [62, 57, 3], ⟨349, true, (39161/125000)⟩⟩]
def state40 : List Endpoint := [⟨349, true, (39161/125000)⟩, ⟨123, true, (35511/100000)⟩, ⟨15, true, (332683/1000000)⟩, ⟨278, true, (17921/125000)⟩, ⟨479, true, (15911/125000)⟩, ⟨36, true, (150889/1000000)⟩, ⟨156, true, (146683/1000000)⟩, ⟨236, true, (16911/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [51, 69, 76, 23, 15, 18, 55], ⟨579, true, (154407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [51, 66, 73, 80, 78, 14, 13], ⟨356, true, (387641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [51, 65, 78, 23, 4, 63, 59], ⟨157, true, (202347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [52, 66, 79, 24, 78, 1, 36], ⟨567, true, (69257/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 63, 78, 9, 19, 16, 58], ⟨569, true, (4123/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 64, 79, 10, 19, 63, 30], ⟨679, true, (2123/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 12, 80, 81, 23, 76, 35], ⟨246, true, (70367/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [51, 67, 75, 27, 86, 12, 82], ⟨67, true, (10017/100000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (10017/100000)⟩, ⟨246, true, (70367/200000)⟩, ⟨679, true, (2123/15625)⟩, ⟨569, true, (4123/25000)⟩, ⟨567, true, (69257/500000)⟩, ⟨157, true, (202347/1000000)⟩, ⟨356, true, (387641/1000000)⟩, ⟨579, true, (154407/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 67, 75, 15, 38, 8, 36], ⟨469, true, (98713/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 68, 76, 16, 12, 33, 61], ⟨678, true, (100571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 45, 77, 3, 81, 72, 18], ⟨368, true, (103699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 7, 30, 71, 73, 67, 22], ⟨478, true, (61497/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 64, 65, 9, 10, 71, 1], ⟨367, true, (64651/500000)⟩⟩, ⟨.polynomial 32, [28, 63], ⟨259, true, (260733/1000000)⟩⟩, ⟨.polynomial 49, [48, 86, 5], ⟨49, true, (416951/1000000)⟩⟩, ⟨.polynomial 37, [90, 87, 10], ⟨59, true, (8773/25000)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (8773/25000)⟩, ⟨49, true, (416951/1000000)⟩, ⟨259, true, (260733/1000000)⟩, ⟨367, true, (64651/500000)⟩, ⟨478, true, (61497/500000)⟩, ⟨368, true, (103699/1000000)⟩, ⟨678, true, (100571/1000000)⟩, ⟨469, true, (98713/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨59, true, (8773/25000)⟩, ⟨49, true, (416951/1000000)⟩, ⟨259, true, (260733/1000000)⟩, ⟨367, true, (64651/500000)⟩, ⟨478, true, (61497/500000)⟩, ⟨678, true, (100571/1000000)⟩, ⟨67, true, (10017/100000)⟩, ⟨679, true, (2123/15625)⟩, ⟨356, true, (387641/1000000)⟩, ⟨579, true, (154407/1000000)⟩, ⟨123, true, (35511/100000)⟩, ⟨235, true, (84191/250000)⟩, ⟨37, true, (4449/25000)⟩, ⟨27, true, (71641/500000)⟩, ⟨378, true, (23957/250000)⟩, ⟨124, true, (88927/125000)⟩, ⟨467, true, (12797/125000)⟩, ⟨147, true, (79437/500000)⟩, ⟨456, true, (147911/1000000)⟩, ⟨356, false, (722237/1000000)⟩, ⟨135, false, (175081/200000)⟩, ⟨349, false, (24407304609/31250000000)⟩, ⟨125, false, (20584217021/25000000000)⟩, ⟨39, false, (825992069477/1000000000000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨35, false, (175081/200000)⟩, ⟨34, false, (32669410713/40000000000)⟩, ⟨29, false, (59411025883/125000000000)⟩, ⟨24, false, (12891240993/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70532221963/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (24919/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 6, 8, 10, 14, 15, 17, 29, 37, 39, 40, 45, 47, 48, 49, 52, 54, 55, 57, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 38, [6, 46, 7], ⟨79, true, (164521/500000)⟩⟩, ⟨.polynomial 41, [37, 35, 10], ⟨359, true, (340407/1000000)⟩⟩, ⟨.polynomial 55, [18, 6, 7], ⟨468, true, (325941/1000000)⟩⟩, ⟨.polynomial 50, [40, 49, 38, 3, 11, 50, 26], ⟨156, true, (73343/500000)⟩⟩, ⟨.polynomial 51, [55, 47, 12, 58, 53, 14, 26], ⟨36, true, (150891/1000000)⟩⟩, ⟨.polynomial 52, [55, 3, 4, 45, 6, 41, 30], ⟨479, true, (127291/1000000)⟩⟩, ⟨.polynomial 18, [1, 54, 41], ⟨13, true, (336891/1000000)⟩⟩, ⟨.polynomial 23, [56, 55, 3], ⟨15, true, (166343/500000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (166343/500000)⟩, ⟨13, true, (336891/1000000)⟩, ⟨479, true, (127291/1000000)⟩, ⟨36, true, (150891/1000000)⟩, ⟨156, true, (73343/500000)⟩, ⟨468, true, (325941/1000000)⟩, ⟨359, true, (340407/1000000)⟩, ⟨79, true, (164521/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [36, 52, 58, 21, 8, 10, 40], ⟨579, true, (77207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [36, 50, 55, 62, 60, 20, 7], ⟨356, true, (77529/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [36, 49, 60, 22, 59, 0, 28], ⟨567, true, (27703/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [35, 46, 59, 6, 11, 9, 42], ⟨569, true, (6597/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [33, 6, 46, 51, 22, 27, 54], ⟨127, true, (342893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 2, 16, 49, 51, 46, 10], ⟨478, true, (24599/200000)⟩⟩, ⟨.polynomial 37, [63, 60, 2], ⟨59, true, (14037/40000)⟩⟩, ⟨.polynomial 41, [51, 49, 6], ⟨359, true, (170207/500000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (170207/500000)⟩, ⟨59, true, (14037/40000)⟩, ⟨478, true, (24599/200000)⟩, ⟨127, true, (342893/1000000)⟩, ⟨569, true, (6597/40000)⟩, ⟨567, true, (27703/200000)⟩, ⟨356, true, (77529/200000)⟩, ⟨579, true, (77207/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨359, true, (170207/500000)⟩, ⟨59, true, (14037/40000)⟩, ⟨478, true, (24599/200000)⟩, ⟨127, true, (342893/1000000)⟩, ⟨15, true, (166343/500000)⟩, ⟨13, true, (336891/1000000)⟩, ⟨36, true, (150891/1000000)⟩, ⟨678, true, (100571/1000000)⟩, ⟨123, true, (35511/100000)⟩, ⟨378, true, (23957/250000)⟩, ⟨467, true, (12797/125000)⟩, ⟨147, true, (79437/500000)⟩, ⟨135, false, (175081/200000)⟩, ⟨13, false, (130678882671/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (593155328299/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 8, 9, 11, 21, 26, 30, 32, 33, 36, 40, 45, 46, 47, 51, 52, 54, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 71] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 42, [11, 2, 14], ⟨148, true, (374869/1000000)⟩⟩, ⟨.polynomial 55, [11, 3, 8], ⟨468, true, (162971/500000)⟩⟩, ⟨.polynomial 56, [30, 16, 6, 11, 7, 17, 14], ⟨78, true, (135223/1000000)⟩⟩, ⟨.polynomial 22, [30, 0, 5], ⟨48, true, (175609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [17, 21, 29, 10, 5, 4, 20], ⟨569, true, (82463/500000)⟩⟩, ⟨.polynomial 37, [31, 29, 0], ⟨59, true, (175463/500000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (175463/500000)⟩, ⟨569, true, (82463/500000)⟩, ⟨48, true, (175609/500000)⟩, ⟨78, true, (135223/1000000)⟩, ⟨468, true, (162971/500000)⟩, ⟨148, true, (374869/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-175609/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-175463/500000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-35511/100000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-374869/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-162971/500000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-100571/1000000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-342893/1000000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor25 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (175609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((175609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (175463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((175463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨123, true, (35511/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((35511/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨148, true, (374869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((374869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨468, true, (162971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((162971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨678, true, (100571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((100571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (342893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((342893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((125923/1000000),(207759/500000)), ((136351/1000000),(14577/31250)), ((15589/25000),(874883/1000000)), ((476717/1000000),(108651/125000)), ((70601/125000),(874883/1000000)), ((123903/200000),(108651/125000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(618747/1000000)), ((84913/200000),(195487/250000)), ((284173/1000000),(338721/500000)), ((12266/15625),1), ((125923/1000000),(48801/100000)), ((32767/200000),(236843/500000)), ((796997/1000000),1)]

def box0 : Box := [((61933/500000),(440867/1000000)), ((124599/1000000),(233671/500000)), ((622827/1000000),(175081/200000)), ((475059/1000000),(108779/125000)), ((279641/500000),(175081/200000)), ((309573/500000),(108779/125000)), ((17543/125000),(382669/1000000)), ((72603/200000),(315023/500000)), ((103759/250000),(195633/250000)), ((277109/1000000),(684599/1000000)), ((39169/50000),1), ((61933/500000),(497689/1000000)), ((32629/200000),(237433/500000)), ((99291/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(61933/500000)⟩, ⟨1,3,true,(475059/1000000)⟩, ⟨2,4,true,(279641/500000)⟩, ⟨2,12,false,(237433/500000)⟩, ⟨3,11,true,(61933/500000)⟩, ⟨4,1,false,(233671/500000)⟩, ⟨5,12,true,(32629/200000)⟩, ⟨6,10,true,(39169/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61933/500000),(425463/1000000)), ((124599/1000000),(233671/500000)), ((622827/1000000),(175081/200000)), ((475059/1000000),(108779/125000)), ((279641/500000),(175081/200000)), ((309573/500000),(86943/100000)), ((17543/125000),(382669/1000000)), ((370563/1000000),(9747/15625)), ((103759/250000),(195633/250000)), ((280581/1000000),(684599/1000000)), ((39169/50000),1), ((61933/500000),(491079/1000000)), ((32629/200000),(237433/500000)), ((19909/25000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(495363/1000000)⟩, ⟨8,5,false,(86943/100000)⟩, ⟨8,13,true,(19909/25000)⟩, ⟨9,11,false,(491079/1000000)⟩, ⟨10,7,false,(9747/15625)⟩, ⟨11,9,true,(280581/1000000)⟩, ⟨12,0,false,(425463/1000000)⟩, ⟨12,7,true,(370563/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61933/500000),(425463/1000000)), ((124599/1000000),(233671/500000)), ((622827/1000000),(875263/1000000)), ((475059/1000000),(86943/100000)), ((279641/500000),(875263/1000000)), ((309573/500000),(86943/100000)), ((142167/1000000),(94759/250000)), ((370563/1000000),(9747/15625)), ((210731/500000),(156481/200000)), ((280581/1000000),(680509/1000000)), ((39169/50000),1), ((61933/500000),(491079/1000000)), ((32629/200000),(237433/500000)), ((19909/25000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(680509/1000000)⟩, ⟨14,6,true,(142167/1000000)⟩, ⟨15,6,false,(94759/250000)⟩, ⟨16,8,false,(156481/200000)⟩, ⟨17,8,true,(210731/500000)⟩, ⟨18,3,false,(86943/100000)⟩, ⟨19,2,false,(875263/1000000)⟩, ⟨20,4,false,(875263/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123913/1000000),(425463/1000000)), ((66977/500000),(233671/500000)), ((31171/50000),(875263/1000000)), ((118771/250000),(217351/250000)), ((279641/500000),(875263/1000000)), ((619247/1000000),(217351/250000)), ((142167/1000000),(94759/250000)), ((370563/1000000),(9747/15625)), ((210731/500000),(156481/200000)), ((280581/1000000),(680509/1000000)), ((39169/50000),1), ((61933/500000),(491079/1000000)), ((32629/200000),(237433/500000)), ((19909/25000),1)]
def cutGroup3 : List Cut := [⟨21,3,false,(217351/250000)⟩, ⟨22,5,false,(217351/250000)⟩, ⟨23,1,true,(62371/500000)⟩, ⟨24,2,true,(31171/50000)⟩, ⟨24,5,true,(619247/1000000)⟩, ⟨0,0,true,(123913/1000000)⟩, ⟨25,1,true,(66977/500000)⟩, ⟨1,3,true,(118771/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123913/1000000),(425463/1000000)), ((66977/500000),(466811/1000000)), ((31171/50000),(54687/62500)), ((118771/250000),(217351/250000)), ((112741/200000),(875263/1000000)), ((619247/1000000),(173867/200000)), ((142167/1000000),(94759/250000)), ((370563/1000000),(9747/15625)), ((210731/500000),(156481/200000)), ((280581/1000000),(680509/1000000)), ((784729/1000000),1), ((125453/1000000),(491079/1000000)), ((163521/1000000),(474703/1000000)), ((19909/25000),1)]
def cutGroup4 : List Cut := [⟨2,4,true,(112741/200000)⟩, ⟨2,12,false,(474703/1000000)⟩, ⟨3,11,true,(125453/1000000)⟩, ⟨4,1,false,(466811/1000000)⟩, ⟨5,12,true,(163521/1000000)⟩, ⟨6,2,false,(54687/62500)⟩, ⟨6,10,true,(784729/1000000)⟩, ⟨8,5,false,(173867/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123913/1000000),(421599/1000000)), ((66977/500000),(466811/1000000)), ((31171/50000),(54687/62500)), ((118771/250000),(217351/250000)), ((112741/200000),(875263/1000000)), ((619247/1000000),(173867/200000)), ((907/6250),(94759/250000)), ((372467/1000000),(621801/1000000)), ((210731/500000),(156481/200000)), ((56571/200000),(169741/250000)), ((784729/1000000),1), ((125453/1000000),(97889/200000)), ((163521/1000000),(474703/1000000)), ((398317/500000),1)]
def cutGroup5 : List Cut := [⟨8,13,true,(398317/500000)⟩, ⟨9,11,false,(97889/200000)⟩, ⟨10,7,false,(621801/1000000)⟩, ⟨11,9,true,(56571/200000)⟩, ⟨12,0,false,(421599/1000000)⟩, ⟨12,7,true,(372467/1000000)⟩, ⟨13,9,false,(169741/250000)⟩, ⟨14,6,true,(907/6250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125499/1000000),(421599/1000000)), ((66977/500000),(466811/1000000)), ((31171/50000),(874973/1000000)), ((118771/250000),(173867/200000)), ((112741/200000),(54687/62500)), ((619247/1000000),(173867/200000)), ((907/6250),(378719/1000000)), ((372467/1000000),(621801/1000000)), ((84753/200000),(24443/31250)), ((56571/200000),(169741/250000)), ((784729/1000000),1), ((125499/1000000),(97889/200000)), ((163521/1000000),(474703/1000000)), ((398317/500000),1)]
def cutGroup6 : List Cut := [⟨15,6,false,(378719/1000000)⟩, ⟨16,8,false,(24443/31250)⟩, ⟨17,8,true,(84753/200000)⟩, ⟨18,3,false,(173867/200000)⟩, ⟨26,4,false,(54687/62500)⟩, ⟨27,0,true,(125499/1000000)⟩, ⟨28,11,true,(125499/1000000)⟩, ⟨19,2,false,(874973/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125499/1000000),(421599/1000000)), ((136351/1000000),(466811/1000000)), ((623507/1000000),(874973/1000000)), ((476717/1000000),(434641/500000)), ((70601/125000),(874973/1000000)), ((154863/250000),(434641/500000)), ((907/6250),(378719/1000000)), ((372467/1000000),(621801/1000000)), ((84753/200000),(24443/31250)), ((56571/200000),(169741/250000)), ((784729/1000000),1), ((125499/1000000),(97889/200000)), ((163521/1000000),(474703/1000000)), ((398317/500000),1)]
def cutGroup7 : List Cut := [⟨20,4,false,(874973/1000000)⟩, ⟨21,3,false,(434641/500000)⟩, ⟨22,5,false,(434641/500000)⟩, ⟨24,2,true,(623507/1000000)⟩, ⟨24,5,true,(154863/250000)⟩, ⟨25,1,true,(136351/1000000)⟩, ⟨1,3,true,(476717/1000000)⟩, ⟨2,4,true,(70601/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((125499/1000000),(421599/1000000)), ((136351/1000000),(14577/31250)), ((623507/1000000),(174979/200000)), ((476717/1000000),(434641/500000)), ((70601/125000),(874973/1000000)), ((154863/250000),(108653/125000)), ((907/6250),(378719/1000000)), ((372467/1000000),(621801/1000000)), ((84753/200000),(24443/31250)), ((56571/200000),(169741/250000)), ((12266/15625),1), ((12591/100000),(97889/200000)), ((32767/200000),(236843/500000)), ((796997/1000000),1)]
def cutGroup8 : List Cut := [⟨2,12,false,(236843/500000)⟩, ⟨3,11,true,(12591/100000)⟩, ⟨4,1,false,(14577/31250)⟩, ⟨5,12,true,(32767/200000)⟩, ⟨6,2,false,(174979/200000)⟩, ⟨6,10,true,(12266/15625)⟩, ⟨8,5,false,(108653/125000)⟩, ⟨8,13,true,(796997/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((125499/1000000),(207759/500000)), ((136351/1000000),(14577/31250)), ((623507/1000000),(174979/200000)), ((476717/1000000),(434641/500000)), ((70601/125000),(874973/1000000)), ((154863/250000),(108653/125000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(618747/1000000)), ((84753/200000),(24443/31250)), ((284173/1000000),(338721/500000)), ((12266/15625),1), ((12591/100000),(48801/100000)), ((32767/200000),(236843/500000)), ((796997/1000000),1)]
def cutGroup9 : List Cut := [⟨9,11,false,(48801/100000)⟩, ⟨10,7,false,(618747/1000000)⟩, ⟨11,9,true,(284173/1000000)⟩, ⟨12,0,false,(207759/500000)⟩, ⟨12,7,true,(376829/1000000)⟩, ⟨13,9,false,(338721/500000)⟩, ⟨14,6,true,(146283/1000000)⟩, ⟨15,6,false,(377933/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((125923/1000000),(207759/500000)), ((136351/1000000),(14577/31250)), ((623507/1000000),(874883/1000000)), ((476717/1000000),(108653/125000)), ((70601/125000),(874883/1000000)), ((154863/250000),(108653/125000)), ((146283/1000000),(377933/1000000)), ((376829/1000000),(618747/1000000)), ((84913/200000),(195487/250000)), ((284173/1000000),(338721/500000)), ((12266/15625),1), ((125923/1000000),(48801/100000)), ((32767/200000),(236843/500000)), ((796997/1000000),1)]
def cutGroup10 : List Cut := [⟨16,8,false,(195487/250000)⟩, ⟨17,8,true,(84913/200000)⟩, ⟨18,3,false,(108653/125000)⟩, ⟨26,4,false,(174979/200000)⟩, ⟨27,0,true,(125923/1000000)⟩, ⟨28,11,true,(125923/1000000)⟩, ⟨19,2,false,(874883/1000000)⟩, ⟨20,4,false,(874883/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,3,false,(108651/125000)⟩, ⟨22,5,false,(108651/125000)⟩, ⟨24,2,true,(15589/25000)⟩, ⟨24,5,true,(123903/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact coordinate_bounds p hbox hs hstate45


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmmpp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmmppm
