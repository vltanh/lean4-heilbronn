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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppm

/-! The scalar contradiction of the HA/RE route BoundsRpmppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmpp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((5345332535351/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20706750450057/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1111044081651/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2615226809109/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((21202225123803/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5783803440891/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨568, false, (11653351101/15750250000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (189/251)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3160393301/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (5604117/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((5604117/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (3294199257/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((3294199257/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3160393301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3160393301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 5 6 8
def clause : Clause := [[(-1,[56, 289]), (-1,[568, 29]), (1,[68, 259]), (-1,[58, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (-1,[124, 56]), (1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (-1,[247, 16]), (-1,[47, 126]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(-1,[234, 269]), (1,[236, 249]), (-1,[239, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 75, 72], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [13, 62, 57], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [86, 57, 84, 62, 14], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [66, 56, 65, 58, 13], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [86, 38, 74, 67, 24], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 5, [51, 31, 48, 35, 4], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 6, [82, 62, 77, 67, 4], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 7, [67, 37, 2, 42, 14], ⟨149, true, (97719/1000000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (30543/250000)⟩, ⟨129, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 83, 51, 91, 4, 87, 26], ⟨236, true, (1833/12500)⟩⟩, ⟨.polynomial 9, [52, 82, 35, 88, 3, 84, 27], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 10, [74, 79, 45, 91, 70, 85, 17], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 11, [75, 82, 50, 4, 70, 87, 23], ⟨57, true, (140771/1000000)⟩⟩, ⟨.polynomial 12, [91, 65, 57, 9, 87, 77, 19], ⟨36, true, (138129/1000000)⟩⟩, ⟨.polynomial 13, [88, 65, 42, 10, 87, 66, 20], ⟨68, true, (107169/1000000)⟩⟩, ⟨.polynomial 14, [64, 67, 57, 74, 63, 9, 27], ⟨146, true, (176297/1000000)⟩⟩, ⟨.polynomial 15, [61, 68, 58, 72, 60, 10, 28], ⟨156, true, (33973/250000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (33973/250000)⟩, ⟨146, true, (176297/1000000)⟩, ⟨68, true, (107169/1000000)⟩, ⟨36, true, (138129/1000000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨236, true, (1833/12500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 59, 91, 83, 97, 62, 37], ⟨256, true, (69211/500000)⟩⟩, ⟨.polynomial 17, [79, 11, 70, 67, 77, 60, 31], ⟨469, true, (13231/62500)⟩⟩, ⟨.polynomial 18, [1, 12, 71, 64, 75, 61, 32], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 19, [103, 3, 82, 94, 101, 57, 39], ⟨256, true, (148457/1000000)⟩⟩, ⟨.polynomial 20, [12, 74, 15, 53, 80, 47, 32], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 21, [100, 46, 65, 7, 9, 62, 22], ⟨37, true, (48871/500000)⟩⟩, ⟨.polynomial 22, [101, 47, 97, 62, 9, 50, 27], ⟨78, true, (23491/250000)⟩⟩, ⟨.polynomial 23, [16, 99, 84], ⟨24, true, (288863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (288863/1000000)⟩, ⟨78, true, (23491/250000)⟩, ⟨37, true, (48871/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨256, true, (148457/1000000)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (13231/62500)⟩, ⟨256, true, (69211/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 96, 9], ⟨14, true, (100239/250000)⟩⟩, ⟨.polynomial 25, [14, 94, 7], ⟨49, true, (87271/200000)⟩⟩, ⟨.polynomial 26, [102, 3, 57], ⟨48, true, (69991/250000)⟩⟩, ⟨.polynomial 27, [102, 96, 8], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 28, [19, 81, 18], ⟨239, true, (185403/500000)⟩⟩, ⟨.polynomial 29, [39, 82, 11], ⟨246, false, (571799/1000000)⟩⟩, ⟨.polynomial 30, [10, 83, 11], ⟨259, true, (381031/1000000)⟩⟩, ⟨.polynomial 31, [27, 85, 58], ⟨127, true, (289239/1000000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (289239/1000000)⟩, ⟨259, true, (381031/1000000)⟩, ⟨246, false, (571799/1000000)⟩, ⟨239, true, (185403/500000)⟩, ⟨59, true, (162787/500000)⟩, ⟨48, true, (69991/250000)⟩, ⟨49, true, (87271/200000)⟩, ⟨14, true, (100239/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [56, 93, 108, 25, 6, 92], ⟨479, true, (4761/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [55, 77, 21, 11, 6, 80, 69], ⟨478, true, (112837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 77, 106, 21, 111, 85, 73], ⟨456, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [55, 20, 107, 24, 7, 70, 65], ⟨569, true, (36863/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [55, 2, 13, 112, 111, 1, 65], ⟨567, true, (120671/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [55, 21, 109, 112, 30, 95, 5], ⟨267, true, (122683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [55, 2, 107, 113, 123, 106, 9], ⟨236, true, (31671/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [56, 3, 108, 114, 15, 103, 99], ⟨246, true, (339681/1000000)⟩⟩]
def state4 : List Endpoint := [⟨246, true, (339681/1000000)⟩, ⟨236, true, (31671/200000)⟩, ⟨267, true, (122683/1000000)⟩, ⟨567, true, (120671/1000000)⟩, ⟨569, true, (36863/250000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨478, true, (112837/1000000)⟩, ⟨479, true, (4761/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨246, true, (339681/1000000)⟩, ⟨236, true, (31671/200000)⟩, ⟨267, true, (122683/1000000)⟩, ⟨567, true, (120671/1000000)⟩, ⟨569, true, (36863/250000)⟩, ⟨479, true, (4761/31250)⟩, ⟨259, true, (381031/1000000)⟩, ⟨246, false, (571799/1000000)⟩, ⟨14, true, (100239/250000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨256, true, (148457/1000000)⟩, ⟨469, true, (13231/62500)⟩, ⟨146, true, (176297/1000000)⟩, ⟨36, true, (138129/1000000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 7, 9, 10, 15, 16, 19, 20, 22, 25, 27, 29, 30, 32, 35, 36, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 70, 72, 75, 76, 77, 79, 82, 83, 84, 86, 87, 88, 90, 91, 93, 98, 101, 103, 104, 106, 108, 109, 110, 115, 116, 118, 119, 120, 121, 122, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [35, 4, 66, 68, 69, 49, 5], ⟨467, true, (101363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [33, 53, 20, 2, 64, 59, 51], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [33, 18, 61, 3, 35, 25], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [33, 16, 22, 3, 9, 50, 48], ⟨569, true, (75467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 16, 63, 4, 78, 12, 71], ⟨16, true, (5027/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [33, 17, 64, 5, 67, 23], ⟨126, true, (22261/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [34, 18, 65, 6, 36, 23], ⟨146, false, (405943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [35, 19, 66, 7, 36, 28], ⟨468, false, (613969/1000000)⟩⟩]
def state5 : List Endpoint := [⟨468, false, (613969/1000000)⟩, ⟨146, false, (405943/1000000)⟩, ⟨126, true, (22261/200000)⟩, ⟨16, true, (5027/40000)⟩, ⟨569, true, (75467/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨467, true, (101363/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [36, 20, 67, 8, 34, 56, 28], ⟨568, false, (169279/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [6, 12, 60, 62, 64, 57, 55], ⟨478, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [2, 51, 0, 9, 19, 83, 82], ⟨27, true, (30667/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [2, 52, 55, 14, 82, 25, 81], ⟨37, true, (159173/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [3, 53, 56, 15, 77, 13, 76], ⟨237, true, (63761/500000)⟩⟩, ⟨.polynomial 32, [12, 56], ⟨124, true, (701213/1000000)⟩⟩, ⟨.polynomial 33, [13, 24], ⟨249, true, (702531/1000000)⟩⟩, ⟨.polynomial 34, [4, 84, 76], ⟨24, true, (77167/250000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (77167/250000)⟩, ⟨249, true, (702531/1000000)⟩, ⟨124, true, (701213/1000000)⟩, ⟨237, true, (63761/500000)⟩, ⟨37, true, (159173/1000000)⟩, ⟨27, true, (30667/250000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨568, false, (169279/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [31, 11, 29], ⟨14, true, (433631/1000000)⟩⟩, ⟨.polynomial 0, [53, 85, 12], ⟨156, false, (88263/200000)⟩⟩, ⟨.polynomial 36, [86, 84, 14], ⟨59, true, (168467/500000)⟩⟩, ⟨.polynomial 37, [6, 79, 72], ⟨235, true, (156761/500000)⟩⟩, ⟨.polynomial 38, [21, 14, 72], ⟨123, true, (18133/50000)⟩⟩, ⟨.polynomial 39, [22, 80, 37], ⟨239, true, (382521/1000000)⟩⟩, ⟨.polynomial 40, [33, 81, 18], ⟨259, true, (392391/1000000)⟩⟩, ⟨.polynomial 41, [79, 74, 22], ⟨346, true, (287363/1000000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (287363/1000000)⟩, ⟨259, true, (392391/1000000)⟩, ⟨239, true, (382521/1000000)⟩, ⟨123, true, (18133/50000)⟩, ⟨235, true, (156761/500000)⟩, ⟨59, true, (168467/500000)⟩, ⟨156, false, (88263/200000)⟩, ⟨14, true, (433631/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [77, 75, 27], ⟨356, true, (306671/1000000)⟩⟩, ⟨.polynomial 43, [24, 15, 66], ⟨468, true, (78393/250000)⟩⟩, ⟨.polynomial 2, [10, 44, 100, 11, 56], ⟨29, true, (108771/1000000)⟩⟩, ⟨.polynomial 3, [13, 86, 27, 45, 55], ⟨126, true, (112071/1000000)⟩⟩, ⟨.polynomial 44, [89, 40, 13, 27, 35], ⟨479, true, (158969/1000000)⟩⟩, ⟨.polynomial 4, [103, 46, 96, 15, 66], ⟨129, true, (49337/500000)⟩⟩, ⟨.polynomial 5, [84, 72, 82, 75, 12], ⟨139, true, (131217/1000000)⟩⟩, ⟨.polynomial 7, [16, 76, 1, 78, 56], ⟨149, true, (19791/200000)⟩⟩]
def state8 : List Endpoint := [⟨149, true, (19791/200000)⟩, ⟨139, true, (131217/1000000)⟩, ⟨129, true, (49337/500000)⟩, ⟨479, true, (158969/1000000)⟩, ⟨126, true, (112071/1000000)⟩, ⟨29, true, (108771/1000000)⟩, ⟨468, true, (78393/250000)⟩, ⟨356, true, (306671/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨149, true, (19791/200000)⟩, ⟨139, true, (131217/1000000)⟩, ⟨129, true, (49337/500000)⟩, ⟨479, true, (158969/1000000)⟩, ⟨126, true, (112071/1000000)⟩, ⟨29, true, (108771/1000000)⟩, ⟨468, true, (78393/250000)⟩, ⟨356, true, (306671/1000000)⟩, ⟨346, true, (287363/1000000)⟩, ⟨259, true, (392391/1000000)⟩, ⟨239, true, (382521/1000000)⟩, ⟨123, true, (18133/50000)⟩, ⟨235, true, (156761/500000)⟩, ⟨59, true, (168467/500000)⟩, ⟨14, true, (433631/1000000)⟩, ⟨24, true, (77167/250000)⟩, ⟨249, true, (702531/1000000)⟩, ⟨124, true, (701213/1000000)⟩, ⟨237, true, (63761/500000)⟩, ⟨37, true, (159173/1000000)⟩, ⟨146, false, (405943/1000000)⟩, ⟨16, true, (5027/40000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨467, true, (101363/1000000)⟩, ⟨246, true, (339681/1000000)⟩, ⟨267, true, (122683/1000000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 27, 29, 30, 31, 32, 34, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 99, 100, 101, 102, 103, 105, 106, 107, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [11, 67, 55, 73, 4, 70, 40], ⟨236, true, (41379/250000)⟩⟩, ⟨.polynomial 9, [56, 14, 47, 71, 2, 68, 41], ⟨369, true, (35151/250000)⟩⟩, ⟨.polynomial 45, [66, 23, 55, 73, 19, 69, 34], ⟨46, true, (33289/250000)⟩⟩, ⟨.polynomial 12, [73, 64, 10, 8, 70, 13, 33], ⟨36, true, (78481/500000)⟩⟩, ⟨.polynomial 14, [64, 65, 59, 20, 12, 6, 39], ⟨146, true, (178993/1000000)⟩⟩, ⟨.polynomial 15, [62, 66, 60, 14, 12, 7, 40], ⟨156, true, (154069/1000000)⟩⟩, ⟨.polynomial 16, [79, 61, 73, 17, 77, 63, 48], ⟨256, true, (150211/1000000)⟩⟩, ⟨.polynomial 17, [32, 8, 68, 67, 23, 62, 43], ⟨469, true, (114393/500000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (114393/500000)⟩, ⟨256, true, (150211/1000000)⟩, ⟨156, true, (154069/1000000)⟩, ⟨146, true, (178993/1000000)⟩, ⟨36, true, (78481/500000)⟩, ⟨46, true, (33289/250000)⟩, ⟨369, true, (35151/250000)⟩, ⟨236, true, (41379/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [1, 9, 69, 65, 17, 63, 44], ⟨569, true, (159793/1000000)⟩⟩, ⟨.polynomial 19, [24, 3, 26, 76, 81, 32, 50], ⟨256, true, (83861/500000)⟩⟩, ⟨.polynomial 46, [25, 57, 73, 31, 78, 14, 30], ⟨27, true, (125181/1000000)⟩⟩, ⟨.polynomial 20, [11, 37, 13, 35, 27, 58, 45], ⟨679, true, (99803/1000000)⟩⟩, ⟨.polynomial 47, [27, 58, 26, 73, 84, 4, 46], ⟨69, true, (25759/250000)⟩⟩, ⟨.polynomial 23, [2, 81, 76], ⟨24, true, (311181/1000000)⟩⟩, ⟨.polynomial 24, [11, 35, 9], ⟨14, true, (6841/15625)⟩⟩, ⟨.polynomial 48, [14, 19, 70], ⟨123, true, (370587/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (370587/1000000)⟩, ⟨14, true, (6841/15625)⟩, ⟨24, true, (311181/1000000)⟩, ⟨69, true, (25759/250000)⟩, ⟨679, true, (99803/1000000)⟩, ⟨27, true, (125181/1000000)⟩, ⟨256, true, (83861/500000)⟩, ⟨569, true, (159793/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [49, 77, 8], ⟨246, false, (554709/1000000)⟩⟩, ⟨.polynomial 30, [7, 78, 8], ⟨259, true, (84103/200000)⟩⟩, ⟨.polynomial 31, [22, 44, 65], ⟨127, true, (163877/500000)⟩⟩, ⟨.polynomial 49, [25, 2], ⟨248, true, (143541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 83, 88, 9, 5, 37], ⟨147, true, (76761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [64, 80, 89, 40, 88, 28, 44], ⟨567, true, (127169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [62, 16, 43, 89, 96, 34, 6], ⟨236, true, (87053/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [63, 17, 44, 90, 12, 85, 4], ⟨267, true, (133591/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (133591/1000000)⟩, ⟨236, true, (87053/500000)⟩, ⟨567, true, (127169/1000000)⟩, ⟨147, true, (76761/500000)⟩, ⟨248, true, (143541/1000000)⟩, ⟨127, true, (163877/500000)⟩, ⟨259, true, (84103/200000)⟩, ⟨246, false, (554709/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [63, 15, 11, 91, 10, 88, 40], ⟨246, true, (346471/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [64, 16, 12, 92, 93, 77, 28], ⟨467, true, (20459/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [63, 82, 88, 44, 97, 22, 93], ⟨67, true, (100899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [61, 22, 31, 2, 9, 77, 76], ⟨569, true, (159883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [62, 7, 9, 91, 14, 100], ⟨27, true, (126229/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [63, 8, 10, 92, 63], ⟨147, false, (455741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 22, 91, 5, 102, 15, 96], ⟨16, true, (129587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [64, 23, 92, 6, 48, 33], ⟨126, true, (56703/500000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (56703/500000)⟩, ⟨16, true, (129587/1000000)⟩, ⟨147, false, (455741/1000000)⟩, ⟨27, true, (126229/1000000)⟩, ⟨569, true, (159883/1000000)⟩, ⟨67, true, (100899/1000000)⟩, ⟨467, true, (20459/200000)⟩, ⟨246, true, (346471/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨126, true, (56703/500000)⟩, ⟨16, true, (129587/1000000)⟩, ⟨147, false, (455741/1000000)⟩, ⟨27, true, (126229/1000000)⟩, ⟨569, true, (159883/1000000)⟩, ⟨67, true, (100899/1000000)⟩, ⟨467, true, (20459/200000)⟩, ⟨246, true, (346471/1000000)⟩, ⟨267, true, (133591/1000000)⟩, ⟨236, true, (87053/500000)⟩, ⟨567, true, (127169/1000000)⟩, ⟨248, true, (143541/1000000)⟩, ⟨246, false, (554709/1000000)⟩, ⟨69, true, (25759/250000)⟩, ⟨679, true, (99803/1000000)⟩, ⟨256, true, (83861/500000)⟩, ⟨469, true, (114393/500000)⟩, ⟨146, true, (178993/1000000)⟩, ⟨36, true, (78481/500000)⟩, ⟨46, true, (33289/250000)⟩, ⟨369, true, (35151/250000)⟩, ⟨149, true, (19791/200000)⟩, ⟨129, true, (49337/500000)⟩, ⟨468, true, (78393/250000)⟩, ⟨235, true, (156761/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 20, 22, 24, 27, 28, 29, 30, 32, 34, 38, 44, 54, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [33, 16, 58, 7, 31, 49, 27], ⟨568, false, (676083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [26, 11, 52, 54, 56, 50, 24], ⟨478, true, (124081/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 45, 48, 12, 69, 20, 68], ⟨37, true, (32373/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 46, 49, 13, 27, 12, 65], ⟨237, true, (134491/1000000)⟩⟩, ⟨.polynomial 32, [10, 49], ⟨124, true, (140429/200000)⟩⟩, ⟨.polynomial 33, [11, 19], ⟨249, true, (177237/250000)⟩⟩, ⟨.polynomial 34, [9, 71, 66], ⟨24, true, (312229/1000000)⟩⟩, ⟨.polynomial 35, [26, 8, 24], ⟨14, true, (55217/125000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (55217/125000)⟩, ⟨24, true, (312229/1000000)⟩, ⟨249, true, (177237/250000)⟩, ⟨124, true, (140429/200000)⟩, ⟨237, true, (134491/1000000)⟩, ⟨37, true, (32373/200000)⟩, ⟨478, true, (124081/1000000)⟩, ⟨568, false, (676083/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [48, 72, 9], ⟨156, false, (437403/1000000)⟩⟩, ⟨.polynomial 36, [73, 22, 13], ⟨59, true, (355919/1000000)⟩⟩, ⟨.polynomial 50, [11, 15, 55], ⟨17, true, (161743/500000)⟩⟩, ⟨.polynomial 37, [7, 70, 64], ⟨235, true, (320491/1000000)⟩⟩, ⟨.polynomial 38, [21, 12, 64], ⟨123, true, (11891/31250)⟩⟩, ⟨.polynomial 39, [22, 71, 33], ⟨239, true, (40771/100000)⟩⟩, ⟨.polynomial 40, [29, 72, 18], ⟨259, true, (84121/200000)⟩⟩, ⟨.polynomial 51, [15, 23, 60], ⟨127, true, (339997/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (339997/1000000)⟩, ⟨259, true, (84121/200000)⟩, ⟨239, true, (40771/100000)⟩, ⟨123, true, (11891/31250)⟩, ⟨235, true, (320491/1000000)⟩, ⟨17, true, (161743/500000)⟩, ⟨59, true, (355919/1000000)⟩, ⟨156, false, (437403/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [72, 67, 22], ⟨346, true, (57659/200000)⟩⟩, ⟨.polynomial 42, [70, 68, 27], ⟨356, true, (313169/1000000)⟩⟩, ⟨.polynomial 43, [24, 16, 61], ⟨468, true, (19961/62500)⟩⟩, ⟨.polynomial 2, [12, 41, 88, 13, 53], ⟨29, true, (27593/250000)⟩⟩, ⟨.polynomial 52, [7, 31, 82, 15, 49], ⟨234, true, (71669/500000)⟩⟩, ⟨.polynomial 53, [0, 79, 7, 28, 54], ⟨236, true, (176373/1000000)⟩⟩, ⟨.polynomial 3, [17, 80, 29, 44, 55], ⟨126, true, (22701/200000)⟩⟩, ⟨.polynomial 54, [18, 29, 83, 40, 35], ⟨147, true, (159493/1000000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (159493/1000000)⟩, ⟨126, true, (22701/200000)⟩, ⟨236, true, (176373/1000000)⟩, ⟨234, true, (71669/500000)⟩, ⟨29, true, (27593/250000)⟩, ⟨468, true, (19961/62500)⟩, ⟨356, true, (313169/1000000)⟩, ⟨346, true, (57659/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [84, 40, 18, 30, 36], ⟨479, true, (33819/200000)⟩⟩, ⟨.polynomial 4, [94, 46, 88, 20, 66], ⟨129, true, (49471/500000)⟩⟩, ⟨.polynomial 5, [80, 70, 78, 73, 17], ⟨139, true, (132391/1000000)⟩⟩, ⟨.polynomial 6, [92, 11, 16, 87, 29], ⟨27, true, (4231/31250)⟩⟩, ⟨.polynomial 7, [22, 75, 2, 76, 58], ⟨149, true, (4989/50000)⟩⟩, ⟨.polynomial 9, [81, 19, 73, 96, 2, 93, 69], ⟨369, true, (28689/200000)⟩⟩, ⟨.polynomial 10, [91, 43, 78, 98, 24, 94, 60], ⟨46, true, (17153/125000)⟩⟩, ⟨.polynomial 12, [98, 89, 13, 11, 95, 17, 61], ⟨36, true, (161677/1000000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (161677/1000000)⟩, ⟨46, true, (17153/125000)⟩, ⟨369, true, (28689/200000)⟩, ⟨149, true, (4989/50000)⟩, ⟨27, true, (4231/31250)⟩, ⟨139, true, (132391/1000000)⟩, ⟨129, true, (49471/500000)⟩, ⟨479, true, (33819/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [89, 90, 84, 26, 15, 6, 67], ⟨146, true, (18001/100000)⟩⟩, ⟨.polynomial 15, [87, 91, 85, 18, 15, 7, 68], ⟨156, true, (39629/250000)⟩⟩, ⟨.polynomial 17, [41, 7, 92, 91, 28, 86, 70], ⟨469, true, (28957/125000)⟩⟩, ⟨.polynomial 18, [50, 8, 93, 89, 20, 87, 71], ⟨569, true, (41887/250000)⟩⟩, ⟨.polynomial 19, [29, 2, 31, 100, 105, 62, 77], ⟨256, true, (170409/1000000)⟩⟩, ⟨.polynomial 20, [8, 45, 11, 43, 31, 82, 71], ⟨679, true, (50989/500000)⟩⟩, ⟨.polynomial 47, [31, 82, 30, 96, 107, 3, 72], ⟨69, true, (52289/500000)⟩⟩, ⟨.polynomial 23, [11, 104, 99], ⟨24, true, (20087/62500)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (20087/62500)⟩, ⟨69, true, (52289/500000)⟩, ⟨679, true, (50989/500000)⟩, ⟨256, true, (170409/1000000)⟩, ⟨569, true, (41887/250000)⟩, ⟨469, true, (28957/125000)⟩, ⟨156, true, (39629/250000)⟩, ⟨146, true, (18001/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨24, true, (20087/62500)⟩, ⟨69, true, (52289/500000)⟩, ⟨679, true, (50989/500000)⟩, ⟨256, true, (170409/1000000)⟩, ⟨569, true, (41887/250000)⟩, ⟨469, true, (28957/125000)⟩, ⟨156, true, (39629/250000)⟩, ⟨146, true, (18001/100000)⟩, ⟨36, true, (161677/1000000)⟩, ⟨46, true, (17153/125000)⟩, ⟨369, true, (28689/200000)⟩, ⟨149, true, (4989/50000)⟩, ⟨27, true, (4231/31250)⟩, ⟨129, true, (49471/500000)⟩, ⟨479, true, (33819/200000)⟩, ⟨147, true, (159493/1000000)⟩, ⟨126, true, (22701/200000)⟩, ⟨236, true, (176373/1000000)⟩, ⟨234, true, (71669/500000)⟩, ⟨468, true, (19961/62500)⟩, ⟨356, true, (313169/1000000)⟩, ⟨235, true, (320491/1000000)⟩, ⟨249, true, (177237/250000)⟩, ⟨124, true, (140429/200000)⟩, ⟨237, true, (134491/1000000)⟩, ⟨37, true, (32373/200000)⟩, ⟨16, true, (129587/1000000)⟩, ⟨267, true, (133591/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 28, 34, 35, 36, 37, 41, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [9, 26, 7], ⟨14, true, (446821/1000000)⟩⟩, ⟨.polynomial 27, [68, 2, 5], ⟨59, true, (182563/500000)⟩⟩, ⟨.polynomial 28, [19, 63, 12], ⟨239, true, (206409/500000)⟩⟩, ⟨.polynomial 29, [39, 64, 8], ⟨246, false, (551839/1000000)⟩⟩, ⟨.polynomial 30, [7, 65, 8], ⟨259, true, (430957/1000000)⟩⟩, ⟨.polynomial 31, [21, 32, 53], ⟨127, true, (5314/15625)⟩⟩, ⟨.polynomial 49, [25, 2], ⟨248, true, (73547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [52, 66, 75, 32, 74, 27, 36], ⟨567, true, (16009/125000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (16009/125000)⟩, ⟨248, true, (73547/500000)⟩, ⟨127, true, (5314/15625)⟩, ⟨259, true, (430957/1000000)⟩, ⟨246, false, (551839/1000000)⟩, ⟨239, true, (206409/500000)⟩, ⟨59, true, (182563/500000)⟩, ⟨14, true, (446821/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [51, 14, 34, 75, 20, 70, 2], ⟨267, true, (69/500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [51, 13, 10, 76, 9, 73, 31], ⟨246, true, (175173/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [52, 14, 11, 77, 78, 63, 24], ⟨467, true, (51861/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [51, 67, 73, 35, 82, 19, 78], ⟨67, true, (50741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [49, 27, 6, 75, 49], ⟨147, false, (443399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 18, 74, 3, 85, 12, 79], ⟨16, true, (65271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [50, 19, 75, 4, 32, 11], ⟨236, true, (180217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 20, 76, 5, 38, 28], ⟨126, true, (114049/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (114049/1000000)⟩, ⟨236, true, (180217/1000000)⟩, ⟨16, true, (65271/500000)⟩, ⟨147, false, (443399/1000000)⟩, ⟨67, true, (50741/500000)⟩, ⟨467, true, (51861/500000)⟩, ⟨246, true, (175173/500000)⟩, ⟨267, true, (69/500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [52, 21, 77, 6, 50, 68, 46], ⟨568, false, (337747/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [45, 9, 71, 73, 75, 69, 36], ⟨478, true, (62449/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 64, 67, 10, 88, 26, 87], ⟨37, true, (81287/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 65, 68, 11, 40, 4, 84], ⟨237, true, (17041/125000)⟩⟩, ⟨.polynomial 32, [9, 68], ⟨124, true, (175893/250000)⟩⟩, ⟨.polynomial 33, [10, 23], ⟨249, true, (14251/20000)⟩⟩, ⟨.polynomial 35, [31, 8, 29], ⟨14, true, (13993/31250)⟩⟩, ⟨.polynomial 0, [66, 90, 9], ⟨156, false, (13639/31250)⟩⟩]
def state20 : List Endpoint := [⟨156, false, (13639/31250)⟩, ⟨14, true, (13993/31250)⟩, ⟨249, true, (14251/20000)⟩, ⟨124, true, (175893/250000)⟩, ⟨237, true, (17041/125000)⟩, ⟨37, true, (81287/500000)⟩, ⟨478, true, (62449/500000)⟩, ⟨568, false, (337747/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 50, [10, 12, 72], ⟨17, true, (10157/31250)⟩⟩, ⟨.polynomial 37, [5, 87, 81], ⟨235, true, (40291/125000)⟩⟩, ⟨.polynomial 38, [11, 10, 81], ⟨123, true, (193633/500000)⟩⟩, ⟨.polynomial 39, [12, 88, 37], ⟨239, true, (208331/500000)⟩⟩, ⟨.polynomial 51, [12, 19, 76], ⟨127, true, (345049/1000000)⟩⟩, ⟨.polynomial 41, [88, 83, 18], ⟨346, true, (144861/500000)⟩⟩, ⟨.polynomial 42, [86, 84, 22], ⟨356, true, (39259/125000)⟩⟩, ⟨.polynomial 43, [20, 13, 77], ⟨468, true, (16081/50000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (16081/50000)⟩, ⟨356, true, (39259/125000)⟩, ⟨346, true, (144861/500000)⟩, ⟨127, true, (345049/1000000)⟩, ⟨239, true, (208331/500000)⟩, ⟨123, true, (193633/500000)⟩, ⟨235, true, (40291/125000)⟩, ⟨17, true, (10157/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 2, [32, 45, 104, 10, 69], ⟨29, true, (27971/250000)⟩⟩, ⟨.polynomial 52, [6, 26, 98, 12, 65], ⟨234, true, (146301/1000000)⟩⟩, ⟨.polynomial 53, [0, 95, 6, 24, 70], ⟨236, true, (45517/250000)⟩⟩, ⟨.polynomial 3, [14, 96, 25, 48, 71], ⟨126, true, (571/5000)⟩⟩, ⟨.polynomial 54, [15, 25, 99, 43, 32], ⟨147, true, (162577/1000000)⟩⟩, ⟨.polynomial 44, [100, 42, 15, 26, 33], ⟨479, true, (172969/1000000)⟩⟩, ⟨.polynomial 4, [110, 49, 104, 17, 82], ⟨129, true, (4961/50000)⟩⟩, ⟨.polynomial 5, [96, 86, 94, 89, 15], ⟨139, true, (132681/1000000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (132681/1000000)⟩, ⟨129, true, (4961/50000)⟩, ⟨479, true, (172969/1000000)⟩, ⟨147, true, (162577/1000000)⟩, ⟨126, true, (571/5000)⟩, ⟨236, true, (45517/250000)⟩, ⟨234, true, (146301/1000000)⟩, ⟨29, true, (27971/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨139, true, (132681/1000000)⟩, ⟨129, true, (4961/50000)⟩, ⟨479, true, (172969/1000000)⟩, ⟨147, true, (162577/1000000)⟩, ⟨126, true, (571/5000)⟩, ⟨236, true, (45517/250000)⟩, ⟨234, true, (146301/1000000)⟩, ⟨29, true, (27971/250000)⟩, ⟨468, true, (16081/50000)⟩, ⟨356, true, (39259/125000)⟩, ⟨346, true, (144861/500000)⟩, ⟨127, true, (345049/1000000)⟩, ⟨239, true, (208331/500000)⟩, ⟨235, true, (40291/125000)⟩, ⟨17, true, (10157/31250)⟩, ⟨14, true, (13993/31250)⟩, ⟨249, true, (14251/20000)⟩, ⟨124, true, (175893/250000)⟩, ⟨237, true, (17041/125000)⟩, ⟨37, true, (81287/500000)⟩, ⟨16, true, (65271/500000)⟩, ⟨147, false, (443399/1000000)⟩, ⟨467, true, (51861/500000)⟩, ⟨246, true, (175173/500000)⟩, ⟨267, true, (69/500)⟩, ⟨259, true, (430957/1000000)⟩, ⟨59, true, (182563/500000)⟩, ⟨24, true, (20087/62500)⟩, ⟨69, true, (52289/500000)⟩, ⟨256, true, (170409/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 26, 27, 29, 30, 31, 35, 38, 40, 41, 43, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [70, 11, 14, 65, 21], ⟨27, true, (140543/1000000)⟩⟩, ⟨.polynomial 7, [17, 53, 2, 54, 36], ⟨149, true, (5013/50000)⟩⟩, ⟨.polynomial 9, [59, 28, 51, 74, 2, 71, 47], ⟨369, true, (144783/1000000)⟩⟩, ⟨.polynomial 10, [69, 31, 56, 76, 19, 72, 38], ⟨46, true, (432/3125)⟩⟩, ⟨.polynomial 12, [76, 67, 13, 11, 73, 16, 39], ⟨36, true, (81773/500000)⟩⟩, ⟨.polynomial 14, [67, 68, 62, 21, 15, 6, 45], ⟨146, true, (723/4000)⟩⟩, ⟨.polynomial 15, [65, 69, 63, 31, 15, 7, 46], ⟨156, true, (160029/1000000)⟩⟩, ⟨.polynomial 17, [30, 7, 70, 69, 23, 64, 48], ⟨469, true, (46619/200000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (46619/200000)⟩, ⟨156, true, (160029/1000000)⟩, ⟨146, true, (723/4000)⟩, ⟨36, true, (81773/500000)⟩, ⟨46, true, (432/3125)⟩, ⟨369, true, (144783/1000000)⟩, ⟨149, true, (5013/50000)⟩, ⟨27, true, (140543/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 18, [37, 8, 71, 67, 33, 65, 49], ⟨569, true, (169621/1000000)⟩⟩, ⟨.polynomial 19, [36, 2, 26, 78, 83, 40, 55], ⟨256, true, (4329/25000)⟩⟩, ⟨.polynomial 20, [8, 34, 11, 32, 26, 60, 49], ⟨679, true, (103131/1000000)⟩⟩, ⟨.polynomial 47, [38, 60, 26, 74, 85, 3, 50], ⟨69, true, (13293/125000)⟩⟩, ⟨.polynomial 23, [11, 82, 77], ⟨24, true, (326543/1000000)⟩⟩, ⟨.polynomial 24, [9, 33, 7], ⟨14, true, (112383/250000)⟩⟩, ⟨.polynomial 27, [83, 2, 5], ⟨59, true, (73793/200000)⟩⟩, ⟨.polynomial 28, [20, 78, 12], ⟨239, true, (419851/1000000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (419851/1000000)⟩, ⟨59, true, (73793/200000)⟩, ⟨14, true, (112383/250000)⟩, ⟨24, true, (326543/1000000)⟩, ⟨69, true, (13293/125000)⟩, ⟨679, true, (103131/1000000)⟩, ⟨256, true, (4329/25000)⟩, ⟨569, true, (169621/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [54, 79, 8], ⟨246, false, (344/625)⟩⟩, ⟨.polynomial 30, [7, 80, 8], ⟨259, true, (435781/1000000)⟩⟩, ⟨.polynomial 31, [22, 42, 68], ⟨127, true, (863/2500)⟩⟩, ⟨.polynomial 49, [27, 2], ⟨248, true, (7429/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [67, 81, 90, 39, 89, 29, 51], ⟨567, true, (64109/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 14, 41, 90, 20, 85, 2], ⟨267, true, (28013/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [66, 13, 10, 91, 9, 88, 38], ⟨246, true, (35231/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [67, 14, 11, 92, 93, 78, 25], ⟨467, true, (26067/250000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (26067/250000)⟩, ⟨246, true, (35231/100000)⟩, ⟨267, true, (28013/200000)⟩, ⟨567, true, (64109/500000)⟩, ⟨248, true, (7429/50000)⟩, ⟨127, true, (863/2500)⟩, ⟨259, true, (435781/1000000)⟩, ⟨246, false, (344/625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 82, 88, 42, 97, 19, 93], ⟨67, true, (6357/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [64, 28, 6, 90, 64], ⟨147, false, (87659/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 18, 89, 3, 100, 12, 94], ⟨16, true, (130829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [65, 19, 90, 4, 33, 11], ⟨236, true, (184283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 20, 91, 5, 45, 29], ⟨126, true, (57267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [67, 21, 92, 6, 67], ⟨469, false, (86237/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [68, 22, 93, 7, 67, 63, 82], ⟨156, false, (86949/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [69, 23, 94, 8, 67, 85, 63], ⟨568, false, (135039/200000)⟩⟩]
def state26 : List Endpoint := [⟨568, false, (135039/200000)⟩, ⟨156, false, (86949/200000)⟩, ⟨469, false, (86237/200000)⟩, ⟨126, true, (57267/500000)⟩, ⟨236, true, (184283/1000000)⟩, ⟨16, true, (130829/1000000)⟩, ⟨147, false, (87659/200000)⟩, ⟨67, true, (6357/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨568, false, (135039/200000)⟩, ⟨156, false, (86949/200000)⟩, ⟨469, false, (86237/200000)⟩, ⟨126, true, (57267/500000)⟩, ⟨236, true, (184283/1000000)⟩, ⟨16, true, (130829/1000000)⟩, ⟨147, false, (87659/200000)⟩, ⟨67, true, (6357/62500)⟩, ⟨467, true, (26067/250000)⟩, ⟨246, true, (35231/100000)⟩, ⟨267, true, (28013/200000)⟩, ⟨567, true, (64109/500000)⟩, ⟨248, true, (7429/50000)⟩, ⟨259, true, (435781/1000000)⟩, ⟨246, false, (344/625)⟩, ⟨59, true, (73793/200000)⟩, ⟨24, true, (326543/1000000)⟩, ⟨69, true, (13293/125000)⟩, ⟨679, true, (103131/1000000)⟩, ⟨256, true, (4329/25000)⟩, ⟨469, true, (46619/200000)⟩, ⟨146, true, (723/4000)⟩, ⟨36, true, (81773/500000)⟩, ⟨46, true, (432/3125)⟩, ⟨369, true, (144783/1000000)⟩, ⟨149, true, (5013/50000)⟩, ⟨129, true, (4961/50000)⟩, ⟨468, true, (16081/50000)⟩, ⟨235, true, (40291/125000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 33, 40, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [29, 11, 55, 57, 59, 53, 27], ⟨478, true, (25043/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 48, 51, 12, 72, 23, 71], ⟨37, true, (162863/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 49, 52, 13, 30, 6, 68], ⟨237, true, (3429/25000)⟩⟩, ⟨.polynomial 32, [11, 52], ⟨124, true, (352059/500000)⟩⟩, ⟨.polynomial 33, [12, 22], ⟨249, true, (714249/1000000)⟩⟩, ⟨.polynomial 35, [28, 10, 26], ⟨14, true, (449819/1000000)⟩⟩, ⟨.polynomial 50, [11, 13, 55], ⟨17, true, (325541/1000000)⟩⟩, ⟨.polynomial 37, [4, 70, 64], ⟨235, true, (8079/25000)⟩⟩]
def state27 : List Endpoint := [⟨235, true, (8079/25000)⟩, ⟨17, true, (325541/1000000)⟩, ⟨14, true, (449819/1000000)⟩, ⟨249, true, (714249/1000000)⟩, ⟨124, true, (352059/500000)⟩, ⟨237, true, (3429/25000)⟩, ⟨37, true, (162863/1000000)⟩, ⟨478, true, (25043/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [12, 11, 64], ⟨123, true, (391817/1000000)⟩⟩, ⟨.polynomial 39, [13, 71, 33], ⟨239, true, (211033/500000)⟩⟩, ⟨.polynomial 51, [13, 20, 59], ⟨127, true, (347599/1000000)⟩⟩, ⟨.polynomial 41, [71, 66, 19], ⟨346, true, (72567/250000)⟩⟩, ⟨.polynomial 42, [69, 67, 23], ⟨356, true, (157109/500000)⟩⟩, ⟨.polynomial 43, [21, 12, 60], ⟨468, true, (322483/1000000)⟩⟩, ⟨.polynomial 2, [30, 40, 87, 9, 52], ⟨29, true, (451/4000)⟩⟩, ⟨.polynomial 52, [6, 27, 81, 11, 48], ⟨234, true, (147857/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (147857/1000000)⟩, ⟨29, true, (451/4000)⟩, ⟨468, true, (322483/1000000)⟩, ⟨356, true, (157109/500000)⟩, ⟨346, true, (72567/250000)⟩, ⟨127, true, (347599/1000000)⟩, ⟨239, true, (211033/500000)⟩, ⟨123, true, (391817/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [0, 78, 6, 25, 53], ⟨236, true, (185339/1000000)⟩⟩, ⟨.polynomial 54, [13, 25, 81, 38, 31], ⟨147, true, (163929/1000000)⟩⟩, ⟨.polynomial 44, [82, 38, 13, 26, 32], ⟨479, true, (174693/1000000)⟩⟩, ⟨.polynomial 4, [92, 44, 86, 15, 64], ⟨129, true, (99347/1000000)⟩⟩, ⟨.polynomial 5, [78, 68, 76, 71, 21], ⟨139, true, (333/2500)⟩⟩, ⟨.polynomial 55, [30, 69, 83, 42, 23], ⟨126, true, (28743/250000)⟩⟩, ⟨.polynomial 6, [91, 11, 15, 86, 28], ⟨27, true, (14283/100000)⟩⟩, ⟨.polynomial 7, [18, 74, 3, 75, 57], ⟨149, true, (20097/200000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (20097/200000)⟩, ⟨27, true, (14283/100000)⟩, ⟨126, true, (28743/250000)⟩, ⟨139, true, (333/2500)⟩, ⟨129, true, (99347/1000000)⟩, ⟨479, true, (174693/1000000)⟩, ⟨147, true, (163929/1000000)⟩, ⟨236, true, (185339/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [80, 39, 72, 95, 3, 92, 68], ⟨369, true, (145397/1000000)⟩⟩, ⟨.polynomial 10, [90, 42, 77, 97, 20, 93, 59], ⟨46, true, (4347/31250)⟩⟩, ⟨.polynomial 12, [97, 88, 13, 11, 94, 16, 60], ⟨36, true, (164597/1000000)⟩⟩, ⟨.polynomial 14, [88, 89, 83, 22, 15, 7, 66], ⟨146, true, (4527/25000)⟩⟩, ⟨.polynomial 15, [86, 90, 84, 41, 15, 8, 67], ⟨156, true, (160697/1000000)⟩⟩, ⟨.polynomial 17, [38, 8, 91, 90, 24, 85, 69], ⟨469, true, (234007/1000000)⟩⟩, ⟨.polynomial 18, [49, 9, 92, 88, 43, 86, 70], ⟨569, true, (17099/100000)⟩⟩, ⟨.polynomial 19, [47, 2, 27, 99, 104, 61, 76], ⟨256, true, (43653/250000)⟩⟩]
def state30 : List Endpoint := [⟨256, true, (43653/250000)⟩, ⟨569, true, (17099/100000)⟩, ⟨469, true, (234007/1000000)⟩, ⟨156, true, (160697/1000000)⟩, ⟨146, true, (4527/25000)⟩, ⟨36, true, (164597/1000000)⟩, ⟨46, true, (4347/31250)⟩, ⟨369, true, (145397/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨256, true, (43653/250000)⟩, ⟨569, true, (17099/100000)⟩, ⟨469, true, (234007/1000000)⟩, ⟨156, true, (160697/1000000)⟩, ⟨146, true, (4527/25000)⟩, ⟨36, true, (164597/1000000)⟩, ⟨46, true, (4347/31250)⟩, ⟨369, true, (145397/1000000)⟩, ⟨149, true, (20097/200000)⟩, ⟨27, true, (14283/100000)⟩, ⟨126, true, (28743/250000)⟩, ⟨129, true, (99347/1000000)⟩, ⟨479, true, (174693/1000000)⟩, ⟨147, true, (163929/1000000)⟩, ⟨236, true, (185339/1000000)⟩, ⟨234, true, (147857/1000000)⟩, ⟨468, true, (322483/1000000)⟩, ⟨356, true, (157109/500000)⟩, ⟨235, true, (8079/25000)⟩, ⟨14, true, (449819/1000000)⟩, ⟨249, true, (714249/1000000)⟩, ⟨237, true, (3429/25000)⟩, ⟨37, true, (162863/1000000)⟩, ⟨16, true, (130829/1000000)⟩, ⟨467, true, (26067/250000)⟩, ⟨267, true, (28013/200000)⟩, ⟨24, true, (326543/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 24, 26, 27, 29, 30, 37, 40, 42, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [8, 25, 11, 24, 20, 47, 36], ⟨679, true, (103661/1000000)⟩⟩, ⟨.polynomial 47, [27, 47, 20, 61, 72, 3, 37], ⟨69, true, (26801/250000)⟩⟩, ⟨.polynomial 23, [11, 69, 64], ⟨24, true, (32883/100000)⟩⟩, ⟨.polynomial 24, [9, 26, 7], ⟨14, true, (451013/1000000)⟩⟩, ⟨.polynomial 27, [70, 2, 5], ⟨59, true, (185597/500000)⟩⟩, ⟨.polynomial 28, [19, 65, 12], ⟨239, true, (52967/125000)⟩⟩, ⟨.polynomial 29, [41, 66, 8], ⟨246, false, (34343/62500)⟩⟩, ⟨.polynomial 30, [7, 67, 8], ⟨259, true, (219301/500000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (219301/500000)⟩, ⟨246, false, (34343/62500)⟩, ⟨239, true, (52967/125000)⟩, ⟨59, true, (185597/500000)⟩, ⟨14, true, (451013/1000000)⟩, ⟨24, true, (32883/100000)⟩, ⟨69, true, (26801/250000)⟩, ⟨679, true, (103661/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [18, 33, 55], ⟨127, true, (348037/1000000)⟩⟩, ⟨.polynomial 49, [25, 2], ⟨248, true, (74633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [54, 68, 77, 32, 76, 27, 38], ⟨567, true, (128253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 14, 34, 77, 20, 72, 2], ⟨267, true, (14107/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [53, 13, 10, 78, 9, 75, 32], ⟨246, true, (353241/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [54, 14, 11, 79, 80, 65, 25], ⟨467, true, (104511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 69, 75, 35, 84, 19, 80], ⟨67, true, (50921/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [51, 28, 6, 77, 51], ⟨147, false, (217729/500000)⟩⟩]
def state32 : List Endpoint := [⟨147, false, (217729/500000)⟩, ⟨67, true, (50921/500000)⟩, ⟨467, true, (104511/1000000)⟩, ⟨246, true, (353241/1000000)⟩, ⟨267, true, (14107/100000)⟩, ⟨567, true, (128253/1000000)⟩, ⟨248, true, (74633/500000)⟩, ⟨127, true, (348037/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 18, 76, 3, 87, 12, 81], ⟨16, true, (65493/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [52, 19, 77, 4, 32, 11], ⟨236, true, (9323/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [53, 20, 78, 5, 53], ⟨469, false, (215127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [54, 21, 79, 6, 53, 49, 68], ⟨156, false, (86751/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [55, 22, 80, 7, 53, 71, 49], ⟨568, false, (337527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 10, 74, 76, 78, 72, 37], ⟨478, true, (15667/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 67, 70, 11, 91, 27, 90], ⟨37, true, (81511/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 68, 71, 12, 41, 5, 87], ⟨237, true, (8599/62500)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (8599/62500)⟩, ⟨37, true, (81511/500000)⟩, ⟨478, true, (15667/125000)⟩, ⟨568, false, (337527/500000)⟩, ⟨156, false, (86751/200000)⟩, ⟨469, false, (215127/500000)⟩, ⟨236, true, (9323/50000)⟩, ⟨16, true, (65493/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [10, 71], ⟨124, true, (704361/1000000)⟩⟩, ⟨.polynomial 33, [11, 24], ⟨249, true, (357511/500000)⟩⟩, ⟨.polynomial 35, [32, 9, 30], ⟨14, true, (45117/100000)⟩⟩, ⟨.polynomial 50, [10, 12, 74], ⟨17, true, (81457/250000)⟩⟩, ⟨.polynomial 37, [4, 89, 83], ⟨235, true, (5056/15625)⟩⟩, ⟨.polynomial 38, [11, 39, 83], ⟨123, true, (6163/15625)⟩⟩, ⟨.polynomial 39, [12, 90, 37], ⟨239, true, (424857/1000000)⟩⟩, ⟨.polynomial 51, [41, 19, 78], ⟨127, true, (174521/500000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (174521/500000)⟩, ⟨239, true, (424857/1000000)⟩, ⟨123, true, (6163/15625)⟩, ⟨235, true, (5056/15625)⟩, ⟨17, true, (81457/250000)⟩, ⟨14, true, (45117/100000)⟩, ⟨249, true, (357511/500000)⟩, ⟨124, true, (704361/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [90, 85, 18], ⟨346, true, (290511/1000000)⟩⟩, ⟨.polynomial 42, [88, 86, 22], ⟨356, true, (314253/1000000)⟩⟩, ⟨.polynomial 43, [20, 12, 79], ⟨468, true, (322847/1000000)⟩⟩, ⟨.polynomial 2, [32, 46, 106, 9, 71], ⟨29, true, (56569/500000)⟩⟩, ⟨.polynomial 52, [6, 26, 100, 11, 67], ⟨234, true, (2323/15625)⟩⟩, ⟨.polynomial 53, [0, 97, 6, 24, 72], ⟨236, true, (93499/500000)⟩⟩, ⟨.polynomial 54, [13, 24, 100, 42, 31], ⟨147, true, (82307/500000)⟩⟩, ⟨.polynomial 44, [101, 41, 13, 25, 32], ⟨479, true, (439/2500)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (439/2500)⟩, ⟨147, true, (82307/500000)⟩, ⟨236, true, (93499/500000)⟩, ⟨234, true, (2323/15625)⟩, ⟨29, true, (56569/500000)⟩, ⟨468, true, (322847/1000000)⟩, ⟨356, true, (314253/1000000)⟩, ⟨346, true, (290511/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨479, true, (439/2500)⟩, ⟨147, true, (82307/500000)⟩, ⟨236, true, (93499/500000)⟩, ⟨234, true, (2323/15625)⟩, ⟨29, true, (56569/500000)⟩, ⟨468, true, (322847/1000000)⟩, ⟨356, true, (314253/1000000)⟩, ⟨346, true, (290511/1000000)⟩, ⟨127, true, (174521/500000)⟩, ⟨239, true, (424857/1000000)⟩, ⟨235, true, (5056/15625)⟩, ⟨17, true, (81457/250000)⟩, ⟨14, true, (45117/100000)⟩, ⟨249, true, (357511/500000)⟩, ⟨124, true, (704361/1000000)⟩, ⟨237, true, (8599/62500)⟩, ⟨37, true, (81511/500000)⟩, ⟨156, false, (86751/200000)⟩, ⟨469, false, (215127/500000)⟩, ⟨16, true, (65493/500000)⟩, ⟨147, false, (217729/500000)⟩, ⟨467, true, (104511/1000000)⟩, ⟨246, true, (353241/1000000)⟩, ⟨267, true, (14107/100000)⟩, ⟨259, true, (219301/500000)⟩, ⟨59, true, (185597/500000)⟩, ⟨24, true, (32883/100000)⟩, ⟨69, true, (26801/250000)⟩, ⟨256, true, (43653/250000)⟩, ⟨146, true, (4527/25000)⟩, ⟨149, true, (20097/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 26, 27, 28, 32, 35, 37, 38, 40, 44, 48, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [75, 30, 69, 14, 47], ⟨129, true, (24851/250000)⟩⟩, ⟨.polynomial 5, [61, 51, 59, 54, 18], ⟨139, true, (2086/15625)⟩⟩, ⟨.polynomial 55, [24, 52, 66, 31, 20], ⟨126, true, (57747/500000)⟩⟩, ⟨.polynomial 6, [74, 11, 14, 69, 23], ⟨27, true, (14413/100000)⟩⟩, ⟨.polynomial 7, [17, 57, 3, 58, 40], ⟨149, true, (25147/250000)⟩⟩, ⟨.polynomial 9, [63, 30, 55, 78, 3, 75, 51], ⟨369, true, (72877/500000)⟩⟩, ⟨.polynomial 10, [73, 33, 60, 80, 19, 76, 42], ⟨46, true, (69759/500000)⟩⟩, ⟨.polynomial 12, [80, 71, 13, 11, 77, 16, 43], ⟨36, true, (41277/250000)⟩⟩]
def state36 : List Endpoint := [⟨36, true, (41277/250000)⟩, ⟨46, true, (69759/500000)⟩, ⟨369, true, (72877/500000)⟩, ⟨149, true, (25147/250000)⟩, ⟨27, true, (14413/100000)⟩, ⟨126, true, (57747/500000)⟩, ⟨139, true, (2086/15625)⟩, ⟨129, true, (24851/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [71, 72, 66, 21, 15, 7, 49], ⟨146, true, (18123/100000)⟩⟩, ⟨.polynomial 15, [69, 73, 67, 33, 15, 8, 50], ⟨156, true, (80537/500000)⟩⟩, ⟨.polynomial 17, [32, 8, 74, 73, 23, 68, 52], ⟨469, true, (117233/500000)⟩⟩, ⟨.polynomial 18, [39, 9, 75, 71, 35, 69, 53], ⟨569, true, (171761/1000000)⟩⟩, ⟨.polynomial 19, [38, 2, 26, 82, 87, 44, 59], ⟨256, true, (35059/200000)⟩⟩, ⟨.polynomial 20, [8, 36, 12, 34, 26, 64, 53], ⟨679, true, (103909/1000000)⟩⟩, ⟨.polynomial 47, [40, 64, 26, 78, 89, 3, 54], ⟨69, true, (107639/1000000)⟩⟩, ⟨.polynomial 23, [11, 86, 81], ⟨24, true, (33013/100000)⟩⟩]
def state37 : List Endpoint := [⟨24, true, (33013/100000)⟩, ⟨69, true, (107639/1000000)⟩, ⟨679, true, (103909/1000000)⟩, ⟨256, true, (35059/200000)⟩, ⟨569, true, (171761/1000000)⟩, ⟨469, true, (117233/500000)⟩, ⟨156, true, (80537/500000)⟩, ⟨146, true, (18123/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [9, 35, 7], ⟨14, true, (225867/500000)⟩⟩, ⟨.polynomial 27, [87, 2, 5], ⟨59, true, (931/2500)⟩⟩, ⟨.polynomial 28, [20, 82, 12], ⟨239, true, (53219/125000)⟩⟩, ⟨.polynomial 29, [58, 83, 8], ⟨246, false, (549029/1000000)⟩⟩, ⟨.polynomial 30, [7, 84, 8], ⟨259, true, (55007/125000)⟩⟩, ⟨.polynomial 31, [18, 44, 72], ⟨127, true, (87391/250000)⟩⟩, ⟨.polynomial 49, [27, 2], ⟨248, true, (149579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [71, 85, 94, 39, 93, 29, 55], ⟨567, true, (128267/1000000)⟩⟩]
def state38 : List Endpoint := [⟨567, true, (128267/1000000)⟩, ⟨248, true, (149579/1000000)⟩, ⟨127, true, (87391/250000)⟩, ⟨259, true, (55007/125000)⟩, ⟨246, false, (549029/1000000)⟩, ⟨239, true, (53219/125000)⟩, ⟨59, true, (931/2500)⟩, ⟨14, true, (225867/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [70, 14, 43, 94, 20, 89, 2], ⟨267, true, (141631/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [70, 13, 10, 95, 9, 92, 38], ⟨246, true, (176873/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [71, 14, 11, 96, 97, 82, 26], ⟨467, true, (104639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [70, 86, 92, 42, 101, 19, 97], ⟨67, true, (20381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [68, 29, 6, 94, 68], ⟨147, false, (433931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [68, 18, 93, 3, 104, 12, 98], ⟨16, true, (131063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [69, 19, 94, 4, 33, 11], ⟨236, true, (46901/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [70, 20, 95, 5, 70], ⟨469, false, (429749/1000000)⟩⟩]
def state39 : List Endpoint := [⟨469, false, (429749/1000000)⟩, ⟨236, true, (46901/250000)⟩, ⟨16, true, (131063/1000000)⟩, ⟨147, false, (433931/1000000)⟩, ⟨67, true, (20381/200000)⟩, ⟨467, true, (104639/1000000)⟩, ⟨246, true, (176873/500000)⟩, ⟨267, true, (141631/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨469, false, (429749/1000000)⟩, ⟨236, true, (46901/250000)⟩, ⟨16, true, (131063/1000000)⟩, ⟨147, false, (433931/1000000)⟩, ⟨67, true, (20381/200000)⟩, ⟨467, true, (104639/1000000)⟩, ⟨246, true, (176873/500000)⟩, ⟨267, true, (141631/1000000)⟩, ⟨567, true, (128267/1000000)⟩, ⟨248, true, (149579/1000000)⟩, ⟨259, true, (55007/125000)⟩, ⟨246, false, (549029/1000000)⟩, ⟨59, true, (931/2500)⟩, ⟨24, true, (33013/100000)⟩, ⟨69, true, (107639/1000000)⟩, ⟨679, true, (103909/1000000)⟩, ⟨256, true, (35059/200000)⟩, ⟨469, true, (117233/500000)⟩, ⟨146, true, (18123/100000)⟩, ⟨36, true, (41277/250000)⟩, ⟨46, true, (69759/500000)⟩, ⟨369, true, (72877/500000)⟩, ⟨149, true, (25147/250000)⟩, ⟨126, true, (57747/500000)⟩, ⟨129, true, (24851/250000)⟩, ⟨468, true, (322847/1000000)⟩, ⟨235, true, (5056/15625)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 29, 31, 37, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [35, 17, 60, 6, 34, 30, 49], ⟨156, false, (216609/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [36, 18, 61, 7, 34, 52, 30], ⟨568, false, (674977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [29, 10, 55, 57, 59, 53, 27], ⟨478, true, (31347/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 48, 51, 11, 72, 22, 71], ⟨37, true, (1631/10000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 49, 52, 12, 30, 5, 68], ⟨237, true, (27561/200000)⟩⟩, ⟨.polynomial 32, [10, 52], ⟨124, true, (704489/1000000)⟩⟩, ⟨.polynomial 33, [11, 21], ⟨249, true, (357699/500000)⟩⟩, ⟨.polynomial 35, [27, 9, 25], ⟨14, true, (451811/1000000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (451811/1000000)⟩, ⟨249, true, (357699/500000)⟩, ⟨124, true, (704489/1000000)⟩, ⟨237, true, (27561/200000)⟩, ⟨37, true, (1631/10000)⟩, ⟨478, true, (31347/250000)⟩, ⟨568, false, (674977/1000000)⟩, ⟨156, false, (216609/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [10, 12, 55], ⟨17, true, (20373/62500)⟩⟩, ⟨.polynomial 37, [4, 70, 64], ⟨235, true, (64761/200000)⟩⟩, ⟨.polynomial 38, [11, 33, 64], ⟨123, true, (198049/500000)⟩⟩, ⟨.polynomial 39, [12, 71, 32], ⟨239, true, (213179/500000)⟩⟩, ⟨.polynomial 51, [35, 19, 59], ⟨127, true, (2801/8000)⟩⟩, ⟨.polynomial 41, [71, 66, 18], ⟨346, true, (290639/1000000)⟩⟩, ⟨.polynomial 42, [69, 67, 22], ⟨356, true, (314267/1000000)⟩⟩, ⟨.polynomial 43, [20, 12, 60], ⟨468, true, (323027/1000000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (323027/1000000)⟩, ⟨356, true, (314267/1000000)⟩, ⟨346, true, (290639/1000000)⟩, ⟨127, true, (2801/8000)⟩, ⟨239, true, (213179/500000)⟩, ⟨123, true, (198049/500000)⟩, ⟨235, true, (64761/200000)⟩, ⟨17, true, (20373/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 2, [29, 40, 87, 9, 52], ⟨29, true, (113347/1000000)⟩⟩, ⟨.polynomial 52, [6, 26, 81, 11, 48], ⟨234, true, (37283/250000)⟩⟩, ⟨.polynomial 53, [0, 78, 6, 24, 53], ⟨236, true, (93949/500000)⟩⟩, ⟨.polynomial 54, [13, 24, 81, 37, 30], ⟨147, true, (82483/500000)⟩⟩, ⟨.polynomial 44, [82, 37, 13, 25, 31], ⟨479, true, (176063/1000000)⟩⟩, ⟨.polynomial 4, [92, 43, 86, 15, 64], ⟨129, true, (99433/1000000)⟩⟩, ⟨.polynomial 5, [78, 68, 76, 71, 21], ⟨139, true, (13367/100000)⟩⟩, ⟨.polynomial 55, [29, 69, 83, 41, 23], ⟨126, true, (115771/1000000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (115771/1000000)⟩, ⟨139, true, (13367/100000)⟩, ⟨129, true, (99433/1000000)⟩, ⟨479, true, (176063/1000000)⟩, ⟨147, true, (82483/500000)⟩, ⟨236, true, (93949/500000)⟩, ⟨234, true, (37283/250000)⟩, ⟨29, true, (113347/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [91, 11, 15, 86, 27], ⟨27, true, (1449/10000)⟩⟩, ⟨.polynomial 7, [18, 74, 3, 75, 57], ⟨149, true, (50319/500000)⟩⟩, ⟨.polynomial 9, [80, 38, 72, 95, 3, 92, 68], ⟨369, true, (145947/1000000)⟩⟩, ⟨.polynomial 10, [90, 41, 77, 97, 20, 93, 59], ⟨46, true, (69863/500000)⟩⟩, ⟨.polynomial 12, [97, 88, 13, 11, 94, 16, 60], ⟨36, true, (165383/1000000)⟩⟩, ⟨.polynomial 14, [88, 89, 83, 22, 15, 7, 66], ⟨146, true, (22663/125000)⟩⟩, ⟨.polynomial 15, [86, 90, 84, 40, 15, 8, 67], ⟨156, true, (40317/250000)⟩⟩, ⟨.polynomial 17, [37, 8, 91, 90, 24, 85, 69], ⟨469, true, (23471/100000)⟩⟩]
def state43 : List Endpoint := [⟨469, true, (23471/100000)⟩, ⟨156, true, (40317/250000)⟩, ⟨146, true, (22663/125000)⟩, ⟨36, true, (165383/1000000)⟩, ⟨46, true, (69863/500000)⟩, ⟨369, true, (145947/1000000)⟩, ⟨149, true, (50319/500000)⟩, ⟨27, true, (1449/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 18, [48, 9, 92, 88, 42, 86, 70], ⟨569, true, (43037/250000)⟩⟩, ⟨.polynomial 19, [46, 2, 27, 99, 104, 61, 76], ⟨256, true, (87837/500000)⟩⟩, ⟨.polynomial 20, [8, 41, 12, 39, 27, 81, 70], ⟨679, true, (104039/1000000)⟩⟩, ⟨.polynomial 47, [48, 81, 27, 95, 106, 3, 71], ⟨69, true, (107871/1000000)⟩⟩, ⟨.polynomial 23, [11, 103, 98], ⟨24, true, (3309/10000)⟩⟩, ⟨.polynomial 24, [9, 39, 7], ⟨14, true, (452093/1000000)⟩⟩, ⟨.polynomial 27, [104, 2, 5], ⟨59, true, (373019/1000000)⟩⟩, ⟨.polynomial 28, [20, 99, 12], ⟨239, true, (85369/200000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (85369/200000)⟩, ⟨59, true, (373019/1000000)⟩, ⟨14, true, (452093/1000000)⟩, ⟨24, true, (3309/10000)⟩, ⟨69, true, (107871/1000000)⟩, ⟨679, true, (104039/1000000)⟩, ⟨256, true, (87837/500000)⟩, ⟨569, true, (43037/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨239, true, (85369/200000)⟩, ⟨59, true, (373019/1000000)⟩, ⟨14, true, (452093/1000000)⟩, ⟨24, true, (3309/10000)⟩, ⟨69, true, (107871/1000000)⟩, ⟨679, true, (104039/1000000)⟩, ⟨256, true, (87837/500000)⟩, ⟨569, true, (43037/250000)⟩, ⟨469, true, (23471/100000)⟩, ⟨156, true, (40317/250000)⟩, ⟨146, true, (22663/125000)⟩, ⟨36, true, (165383/1000000)⟩, ⟨46, true, (69863/500000)⟩, ⟨369, true, (145947/1000000)⟩, ⟨149, true, (50319/500000)⟩, ⟨27, true, (1449/10000)⟩, ⟨126, true, (115771/1000000)⟩, ⟨129, true, (99433/1000000)⟩, ⟨479, true, (176063/1000000)⟩, ⟨147, true, (82483/500000)⟩, ⟨234, true, (37283/250000)⟩, ⟨468, true, (323027/1000000)⟩, ⟨356, true, (314267/1000000)⟩, ⟨235, true, (64761/200000)⟩, ⟨249, true, (357699/500000)⟩, ⟨237, true, (27561/200000)⟩, ⟨37, true, (1631/10000)⟩, ⟨16, true, (131063/1000000)⟩, ⟨267, true, (141631/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 30, 33, 35, 36, 42, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [37, 62, 8], ⟨246, false, (109757/200000)⟩⟩, ⟨.polynomial 30, [7, 63, 8], ⟨259, true, (220411/500000)⟩⟩, ⟨.polynomial 31, [18, 30, 51], ⟨127, true, (175201/500000)⟩⟩, ⟨.polynomial 49, [24, 2], ⟨248, true, (7487/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [50, 64, 73, 30, 72, 26, 34], ⟨567, true, (64137/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 14, 32, 73, 20, 68, 2], ⟨267, true, (2218/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [49, 13, 10, 74, 9, 71, 30], ⟨246, true, (35403/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [50, 14, 11, 75, 76, 61, 25], ⟨467, true, (1636/15625)⟩⟩]
def state45 : List Endpoint := [⟨467, true, (1636/15625)⟩, ⟨246, true, (35403/100000)⟩, ⟨267, true, (2218/15625)⟩, ⟨567, true, (64137/500000)⟩, ⟨248, true, (7487/50000)⟩, ⟨127, true, (175201/500000)⟩, ⟨259, true, (220411/500000)⟩, ⟨246, false, (109757/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [49, 65, 71, 33, 80, 19, 76], ⟨67, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [47, 28, 6, 73, 47], ⟨147, false, (433093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [47, 18, 72, 3, 83, 12, 77], ⟨16, true, (131101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [48, 19, 73, 4, 31, 11], ⟨236, true, (188233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 20, 74, 5, 49], ⟨469, false, (85893/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [50, 21, 75, 6, 49, 45, 64], ⟨156, false, (108229/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [51, 22, 76, 7, 49, 67, 45], ⟨568, false, (337467/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [44, 10, 70, 72, 74, 68, 36], ⟨478, true, (125413/1000000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (125413/1000000)⟩, ⟨568, false, (337467/500000)⟩, ⟨156, false, (108229/250000)⟩, ⟨469, false, (85893/200000)⟩, ⟨236, true, (188233/1000000)⟩, ⟨16, true, (131101/1000000)⟩, ⟨147, false, (433093/1000000)⟩, ⟨67, true, (101939/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 63, 66, 11, 87, 27, 86], ⟨37, true, (163143/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 64, 67, 12, 40, 5, 83], ⟨237, true, (5517/40000)⟩⟩, ⟨.polynomial 32, [10, 67], ⟨124, true, (352277/500000)⟩⟩, ⟨.polynomial 33, [11, 24], ⟨249, true, (715593/1000000)⟩⟩, ⟨.polynomial 35, [32, 9, 30], ⟨14, true, (452131/1000000)⟩⟩, ⟨.polynomial 50, [10, 12, 70], ⟨17, true, (8151/25000)⟩⟩, ⟨.polynomial 37, [4, 85, 79], ⟨235, true, (12957/40000)⟩⟩, ⟨.polynomial 38, [11, 39, 79], ⟨123, true, (99251/250000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (99251/250000)⟩, ⟨235, true, (12957/40000)⟩, ⟨17, true, (8151/25000)⟩, ⟨14, true, (452131/1000000)⟩, ⟨249, true, (715593/1000000)⟩, ⟨124, true, (352277/500000)⟩, ⟨237, true, (5517/40000)⟩, ⟨37, true, (163143/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [12, 86, 37], ⟨239, true, (21359/50000)⟩⟩, ⟨.polynomial 51, [41, 19, 74], ⟨127, true, (350723/1000000)⟩⟩, ⟨.polynomial 41, [86, 81, 18], ⟨346, true, (18169/62500)⟩⟩, ⟨.polynomial 42, [84, 82, 22], ⟨356, true, (157137/500000)⟩⟩, ⟨.polynomial 43, [20, 12, 75], ⟨468, true, (323117/1000000)⟩⟩, ⟨.polynomial 2, [32, 46, 102, 9, 67], ⟨29, true, (56733/500000)⟩⟩, ⟨.polynomial 52, [6, 26, 96, 11, 63], ⟨234, true, (149377/1000000)⟩⟩, ⟨.polynomial 53, [0, 93, 6, 24, 68], ⟨236, true, (94197/500000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (94197/500000)⟩, ⟨234, true, (149377/1000000)⟩, ⟨29, true, (56733/500000)⟩, ⟨468, true, (323117/1000000)⟩, ⟨356, true, (157137/500000)⟩, ⟨346, true, (18169/62500)⟩, ⟨127, true, (350723/1000000)⟩, ⟨239, true, (21359/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [13, 24, 96, 42, 31], ⟨147, true, (41287/250000)⟩⟩, ⟨.polynomial 44, [97, 41, 13, 25, 32], ⟨479, true, (11019/62500)⟩⟩, ⟨.polynomial 4, [107, 48, 101, 15, 79], ⟨129, true, (99447/1000000)⟩⟩, ⟨.polynomial 5, [93, 83, 91, 86, 21], ⟨139, true, (133763/1000000)⟩⟩, ⟨.polynomial 55, [29, 84, 98, 46, 23], ⟨126, true, (4637/40000)⟩⟩, ⟨.polynomial 6, [106, 11, 15, 101, 27], ⟨27, true, (36331/250000)⟩⟩, ⟨.polynomial 7, [18, 89, 3, 90, 72], ⟨149, true, (100663/1000000)⟩⟩, ⟨.polynomial 9, [95, 40, 87, 110, 3, 107, 83], ⟨369, true, (146047/1000000)⟩⟩]
def state49 : List Endpoint := [⟨369, true, (146047/1000000)⟩, ⟨149, true, (100663/1000000)⟩, ⟨27, true, (36331/250000)⟩, ⟨126, true, (4637/40000)⟩, ⟨139, true, (133763/1000000)⟩, ⟨129, true, (99447/1000000)⟩, ⟨479, true, (11019/62500)⟩, ⟨147, true, (41287/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨369, true, (146047/1000000)⟩, ⟨149, true, (100663/1000000)⟩, ⟨27, true, (36331/250000)⟩, ⟨126, true, (4637/40000)⟩, ⟨139, true, (133763/1000000)⟩, ⟨129, true, (99447/1000000)⟩, ⟨479, true, (11019/62500)⟩, ⟨147, true, (41287/250000)⟩, ⟨236, true, (94197/500000)⟩, ⟨234, true, (149377/1000000)⟩, ⟨29, true, (56733/500000)⟩, ⟨468, true, (323117/1000000)⟩, ⟨356, true, (157137/500000)⟩, ⟨346, true, (18169/62500)⟩, ⟨239, true, (21359/50000)⟩, ⟨235, true, (12957/40000)⟩, ⟨14, true, (452131/1000000)⟩, ⟨249, true, (715593/1000000)⟩, ⟨124, true, (352277/500000)⟩, ⟨237, true, (5517/40000)⟩, ⟨37, true, (163143/1000000)⟩, ⟨16, true, (131101/1000000)⟩, ⟨467, true, (1636/15625)⟩, ⟨246, true, (35403/100000)⟩, ⟨267, true, (2218/15625)⟩, ⟨259, true, (220411/500000)⟩, ⟨24, true, (3309/10000)⟩, ⟨69, true, (107871/1000000)⟩, ⟨256, true, (87837/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 29, 32, 33, 34, 38, 43, 44, 46, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 10, [65, 27, 52, 72, 17, 68, 34], ⟨46, true, (34959/250000)⟩⟩, ⟨.polynomial 12, [72, 63, 13, 11, 69, 15, 35], ⟨36, true, (33107/200000)⟩⟩, ⟨.polynomial 14, [63, 64, 58, 19, 15, 7, 41], ⟨146, true, (181343/1000000)⟩⟩, ⟨.polynomial 15, [61, 65, 59, 28, 15, 8, 42], ⟨156, true, (161369/1000000)⟩⟩, ⟨.polynomial 17, [27, 8, 66, 65, 21, 60, 44], ⟨469, true, (46969/200000)⟩⟩, ⟨.polynomial 18, [33, 9, 67, 63, 30, 61, 45], ⟨569, true, (86179/500000)⟩⟩, ⟨.polynomial 19, [32, 2, 24, 74, 79, 36, 51], ⟨256, true, (175891/1000000)⟩⟩, ⟨.polynomial 20, [8, 31, 12, 29, 24, 56, 45], ⟨679, true, (10411/100000)⟩⟩]
def state50 : List Endpoint := [⟨679, true, (10411/100000)⟩, ⟨256, true, (175891/1000000)⟩, ⟨569, true, (86179/500000)⟩, ⟨469, true, (46969/200000)⟩, ⟨156, true, (161369/1000000)⟩, ⟨146, true, (181343/1000000)⟩, ⟨36, true, (33107/200000)⟩, ⟨46, true, (34959/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [34, 56, 24, 70, 81, 3, 46], ⟨69, true, (108001/1000000)⟩⟩, ⟨.polynomial 23, [11, 78, 73], ⟨24, true, (82831/250000)⟩⟩, ⟨.polynomial 24, [9, 31, 7], ⟨14, true, (11307/25000)⟩⟩, ⟨.polynomial 27, [79, 2, 5], ⟨59, true, (373359/1000000)⟩⟩, ⟨.polynomial 28, [20, 74, 12], ⟨239, true, (427441/1000000)⟩⟩, ⟨.polynomial 29, [50, 75, 8], ⟨246, false, (10973/20000)⟩⟩, ⟨.polynomial 30, [7, 76, 8], ⟨259, true, (441249/1000000)⟩⟩, ⟨.polynomial 31, [18, 39, 64], ⟨127, true, (350877/1000000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (350877/1000000)⟩, ⟨259, true, (441249/1000000)⟩, ⟨246, false, (10973/20000)⟩, ⟨239, true, (427441/1000000)⟩, ⟨59, true, (373359/1000000)⟩, ⟨14, true, (11307/25000)⟩, ⟨24, true, (82831/250000)⟩, ⟨69, true, (108001/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 49, [27, 2], ⟨248, true, (2341/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [63, 77, 86, 37, 85, 29, 47], ⟨567, true, (128277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 14, 39, 86, 20, 81, 2], ⟨267, true, (142131/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [62, 13, 10, 87, 9, 84, 36], ⟨246, true, (70837/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [63, 14, 11, 88, 89, 74, 26], ⟨467, true, (52369/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 78, 84, 40, 93, 19, 89], ⟨67, true, (50979/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [60, 29, 6, 86, 60], ⟨147, false, (216309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 18, 85, 3, 96, 12, 90], ⟨16, true, (131121/1000000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (131121/1000000)⟩, ⟨147, false, (216309/500000)⟩, ⟨67, true, (50979/500000)⟩, ⟨467, true, (52369/500000)⟩, ⟨246, true, (70837/200000)⟩, ⟨267, true, (142131/1000000)⟩, ⟨567, true, (128277/1000000)⟩, ⟨248, true, (2341/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [61, 19, 86, 4, 33, 11], ⟨236, true, (7543/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [62, 20, 87, 5, 62], ⟨469, false, (42931/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [63, 21, 88, 6, 62, 58, 77], ⟨156, false, (432751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [64, 22, 89, 7, 62, 80, 58], ⟨568, false, (67491/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [57, 10, 83, 85, 87, 81, 39], ⟨478, true, (62713/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 76, 79, 11, 100, 27, 99], ⟨37, true, (81583/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 77, 80, 12, 45, 5, 96], ⟨237, true, (13799/100000)⟩⟩, ⟨.polynomial 32, [10, 80], ⟨124, true, (176147/250000)⟩⟩]
def state53 : List Endpoint := [⟨124, true, (176147/250000)⟩, ⟨237, true, (13799/100000)⟩, ⟨37, true, (81583/500000)⟩, ⟨478, true, (62713/500000)⟩, ⟨568, false, (67491/100000)⟩, ⟨156, false, (432751/1000000)⟩, ⟨469, false, (42931/100000)⟩, ⟨236, true, (7543/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨124, true, (176147/250000)⟩, ⟨237, true, (13799/100000)⟩, ⟨37, true, (81583/500000)⟩, ⟨478, true, (62713/500000)⟩, ⟨156, false, (432751/1000000)⟩, ⟨469, false, (42931/100000)⟩, ⟨236, true, (7543/40000)⟩, ⟨16, true, (131121/1000000)⟩, ⟨147, false, (216309/500000)⟩, ⟨67, true, (50979/500000)⟩, ⟨467, true, (52369/500000)⟩, ⟨246, true, (70837/200000)⟩, ⟨267, true, (142131/1000000)⟩, ⟨567, true, (128277/1000000)⟩, ⟨248, true, (2341/15625)⟩, ⟨259, true, (441249/1000000)⟩, ⟨246, false, (10973/20000)⟩, ⟨59, true, (373359/1000000)⟩, ⟨24, true, (82831/250000)⟩, ⟨69, true, (108001/1000000)⟩, ⟨679, true, (10411/100000)⟩, ⟨256, true, (175891/1000000)⟩, ⟨469, true, (46969/200000)⟩, ⟨146, true, (181343/1000000)⟩, ⟨46, true, (34959/250000)⟩, ⟨369, true, (146047/1000000)⟩, ⟨149, true, (100663/1000000)⟩, ⟨126, true, (4637/40000)⟩, ⟨129, true, (99447/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 27, 29, 31, 32, 33, 35, 37, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 33, [10, 20], ⟨249, true, (357849/500000)⟩⟩, ⟨.polynomial 35, [25, 8, 24], ⟨14, true, (4523/10000)⟩⟩, ⟨.polynomial 50, [9, 11, 51], ⟨17, true, (326079/1000000)⟩⟩, ⟨.polynomial 37, [4, 66, 60], ⟨235, true, (32399/100000)⟩⟩, ⟨.polynomial 38, [10, 31, 60], ⟨123, true, (159/400)⟩⟩, ⟨.polynomial 39, [11, 67, 30], ⟨239, true, (213811/500000)⟩⟩, ⟨.polynomial 51, [33, 18, 55], ⟨127, true, (21941/62500)⟩⟩, ⟨.polynomial 41, [67, 62, 17], ⟨346, true, (145369/500000)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (145369/500000)⟩, ⟨127, true, (21941/62500)⟩, ⟨239, true, (213811/500000)⟩, ⟨123, true, (159/400)⟩, ⟨235, true, (32399/100000)⟩, ⟨17, true, (326079/1000000)⟩, ⟨14, true, (4523/10000)⟩, ⟨249, true, (357849/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [65, 63, 21], ⟨356, true, (314277/1000000)⟩⟩, ⟨.polynomial 43, [19, 12, 56], ⟨468, true, (80791/250000)⟩⟩, ⟨.polynomial 2, [28, 38, 83, 9, 48], ⟨29, true, (11353/100000)⟩⟩, ⟨.polynomial 52, [6, 25, 77, 11, 44], ⟨234, true, (14951/100000)⟩⟩, ⟨.polynomial 53, [0, 74, 6, 23, 49], ⟨236, true, (94331/500000)⟩⟩, ⟨.polynomial 56, [8, 72, 79, 74, 55], ⟨138, true, (118269/1000000)⟩⟩, ⟨.polynomial 54, [14, 24, 78, 37, 30], ⟨147, true, (33049/200000)⟩⟩, ⟨.polynomial 44, [79, 37, 14, 25, 31], ⟨479, true, (35287/200000)⟩⟩]
def state55 : List Endpoint := [⟨479, true, (35287/200000)⟩, ⟨147, true, (33049/200000)⟩, ⟨138, true, (118269/1000000)⟩, ⟨236, true, (94331/500000)⟩, ⟨234, true, (14951/100000)⟩, ⟨29, true, (11353/100000)⟩, ⟨468, true, (80791/250000)⟩, ⟨356, true, (314277/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 4, [89, 42, 83, 16, 61], ⟨129, true, (49727/500000)⟩⟩, ⟨.polynomial 5, [75, 65, 73, 68, 21], ⟨139, true, (66907/500000)⟩⟩, ⟨.polynomial 55, [29, 66, 80, 41, 23], ⟨126, true, (116009/1000000)⟩⟩, ⟨.polynomial 6, [88, 12, 16, 83, 27], ⟨27, true, (145563/1000000)⟩⟩, ⟨.polynomial 7, [19, 71, 3, 72, 54], ⟨149, true, (100677/1000000)⟩⟩, ⟨.polynomial 9, [77, 38, 69, 92, 3, 89, 65], ⟨369, true, (146103/1000000)⟩⟩, ⟨.polynomial 10, [87, 41, 74, 94, 21, 90, 56], ⟨46, true, (139897/1000000)⟩⟩, ⟨.polynomial 12, [94, 85, 14, 12, 91, 17, 57], ⟨36, true, (165617/1000000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (165617/1000000)⟩, ⟨46, true, (139897/1000000)⟩, ⟨369, true, (146103/1000000)⟩, ⟨149, true, (100677/1000000)⟩, ⟨27, true, (145563/1000000)⟩, ⟨126, true, (116009/1000000)⟩, ⟨139, true, (66907/500000)⟩, ⟨129, true, (49727/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [85, 86, 80, 23, 16, 7, 63], ⟨146, true, (181363/1000000)⟩⟩, ⟨.polynomial 15, [83, 87, 81, 40, 16, 8, 64], ⟨156, true, (6457/40000)⟩⟩, ⟨.polynomial 17, [37, 8, 88, 87, 25, 82, 66], ⟨469, true, (234919/1000000)⟩⟩, ⟨.polynomial 18, [48, 9, 89, 85, 42, 83, 67], ⟨569, true, (6899/40000)⟩⟩, ⟨.polynomial 19, [46, 2, 28, 96, 101, 58, 73], ⟨256, true, (176011/1000000)⟩⟩, ⟨.polynomial 20, [8, 41, 12, 39, 28, 78, 67], ⟨679, true, (26037/250000)⟩⟩, ⟨.polynomial 47, [48, 78, 28, 92, 103, 3, 68], ⟨69, true, (13509/125000)⟩⟩, ⟨.polynomial 23, [11, 100, 95], ⟨24, true, (331563/1000000)⟩⟩]
def state57 : List Endpoint := [⟨24, true, (331563/1000000)⟩, ⟨69, true, (13509/125000)⟩, ⟨679, true, (26037/250000)⟩, ⟨256, true, (176011/1000000)⟩, ⟨569, true, (6899/40000)⟩, ⟨469, true, (234919/1000000)⟩, ⟨156, true, (6457/40000)⟩, ⟨146, true, (181363/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨24, true, (331563/1000000)⟩, ⟨69, true, (13509/125000)⟩, ⟨679, true, (26037/250000)⟩, ⟨256, true, (176011/1000000)⟩, ⟨569, true, (6899/40000)⟩, ⟨469, true, (234919/1000000)⟩, ⟨156, true, (6457/40000)⟩, ⟨146, true, (181363/1000000)⟩, ⟨36, true, (165617/1000000)⟩, ⟨46, true, (139897/1000000)⟩, ⟨369, true, (146103/1000000)⟩, ⟨149, true, (100677/1000000)⟩, ⟨27, true, (145563/1000000)⟩, ⟨126, true, (116009/1000000)⟩, ⟨129, true, (49727/500000)⟩, ⟨479, true, (35287/200000)⟩, ⟨147, true, (33049/200000)⟩, ⟨138, true, (118269/1000000)⟩, ⟨236, true, (94331/500000)⟩, ⟨234, true, (14951/100000)⟩, ⟨468, true, (80791/250000)⟩, ⟨356, true, (314277/1000000)⟩, ⟨235, true, (32399/100000)⟩, ⟨249, true, (357849/500000)⟩, ⟨237, true, (13799/100000)⟩, ⟨37, true, (81583/500000)⟩, ⟨16, true, (131121/1000000)⟩, ⟨267, true, (142131/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 28, 31, 33, 34, 39, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 24, [9, 26, 7], ⟨14, true, (452381/1000000)⟩⟩, ⟨.polynomial 27, [67, 2, 5], ⟨59, true, (373547/1000000)⟩⟩, ⟨.polynomial 28, [20, 62, 12], ⟨239, true, (85553/200000)⟩⟩, ⟨.polynomial 29, [39, 63, 8], ⟨246, false, (17143/31250)⟩⟩, ⟨.polynomial 30, [7, 64, 8], ⟨259, true, (220743/500000)⟩⟩, ⟨.polynomial 31, [18, 32, 52], ⟨127, true, (17557/50000)⟩⟩, ⟨.polynomial 49, [26, 2], ⟨248, true, (149869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [51, 65, 74, 32, 73, 28, 36], ⟨567, true, (128279/1000000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (128279/1000000)⟩, ⟨248, true, (149869/1000000)⟩, ⟨127, true, (17557/50000)⟩, ⟨259, true, (220743/500000)⟩, ⟨246, false, (17143/31250)⟩, ⟨239, true, (85553/200000)⟩, ⟨59, true, (373547/1000000)⟩, ⟨14, true, (452381/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 14, 34, 74, 20, 69, 2], ⟨267, true, (142231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [50, 13, 10, 75, 9, 72, 32], ⟨246, true, (354271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [51, 14, 11, 76, 77, 62, 25], ⟨467, true, (26189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [51, 66, 72, 35, 81, 19, 77], ⟨67, true, (6373/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 28, 6, 74, 76, 69, 29], ⟨378, true, (95681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [50, 29, 7, 75, 50], ⟨147, false, (86471/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 19, 74, 4, 85, 13, 79], ⟨16, true, (131131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [51, 20, 75, 5, 34, 12], ⟨236, true, (94381/500000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (94381/500000)⟩, ⟨16, true, (131131/1000000)⟩, ⟨147, false, (86471/200000)⟩, ⟨378, true, (95681/1000000)⟩, ⟨67, true, (6373/62500)⟩, ⟨467, true, (26189/250000)⟩, ⟨246, true, (354271/1000000)⟩, ⟨267, true, (142231/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [52, 21, 76, 6, 52], ⟨469, false, (53653/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [53, 22, 77, 7, 52, 48, 66], ⟨156, false, (432659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [54, 23, 78, 8, 52, 69, 48], ⟨568, false, (674897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 11, 72, 74, 76, 70, 39], ⟨478, true, (15679/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [1, 65, 68, 12, 89, 28, 88], ⟨37, true, (163179/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 66, 69, 13, 43, 5, 85], ⟨237, true, (69013/500000)⟩⟩, ⟨.polynomial 32, [11, 69], ⟨124, true, (352303/500000)⟩⟩, ⟨.polynomial 33, [12, 25], ⟨249, true, (357877/500000)⟩⟩]
def state60 : List Endpoint := [⟨249, true, (357877/500000)⟩, ⟨124, true, (352303/500000)⟩, ⟨237, true, (69013/500000)⟩, ⟨37, true, (163179/1000000)⟩, ⟨478, true, (15679/125000)⟩, ⟨568, false, (674897/1000000)⟩, ⟨156, false, (432659/1000000)⟩, ⟨469, false, (53653/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 35, [33, 9, 31], ⟨14, true, (452391/1000000)⟩⟩, ⟨.polynomial 50, [10, 13, 72], ⟨17, true, (326099/1000000)⟩⟩, ⟨.polynomial 37, [4, 87, 81], ⟨235, true, (162013/500000)⟩⟩, ⟨.polynomial 38, [11, 40, 81], ⟨123, true, (397771/1000000)⟩⟩, ⟨.polynomial 39, [12, 88, 38], ⟨239, true, (85573/200000)⟩⟩, ⟨.polynomial 51, [42, 20, 76], ⟨127, true, (8781/25000)⟩⟩, ⟨.polynomial 41, [88, 83, 19], ⟨346, true, (72689/250000)⟩⟩, ⟨.polynomial 42, [86, 84, 23], ⟨356, true, (314279/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, true, (314279/1000000)⟩, ⟨346, true, (72689/250000)⟩, ⟨127, true, (8781/25000)⟩, ⟨239, true, (85573/200000)⟩, ⟨123, true, (397771/1000000)⟩, ⟨235, true, (162013/500000)⟩, ⟨17, true, (326099/1000000)⟩, ⟨14, true, (452391/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨356, true, (314279/1000000)⟩, ⟨346, true, (72689/250000)⟩, ⟨127, true, (8781/25000)⟩, ⟨239, true, (85573/200000)⟩, ⟨123, true, (397771/1000000)⟩, ⟨235, true, (162013/500000)⟩, ⟨17, true, (326099/1000000)⟩, ⟨14, true, (452391/1000000)⟩, ⟨249, true, (357877/500000)⟩, ⟨124, true, (352303/500000)⟩, ⟨37, true, (163179/1000000)⟩, ⟨478, true, (15679/125000)⟩, ⟨156, false, (432659/1000000)⟩, ⟨469, false, (53653/125000)⟩, ⟨16, true, (131131/1000000)⟩, ⟨147, false, (86471/200000)⟩, ⟨378, true, (95681/1000000)⟩, ⟨467, true, (26189/250000)⟩, ⟨246, true, (354271/1000000)⟩, ⟨267, true, (142231/1000000)⟩, ⟨248, true, (149869/1000000)⟩, ⟨259, true, (220743/500000)⟩, ⟨246, false, (17143/31250)⟩, ⟨59, true, (373547/1000000)⟩, ⟨24, true, (331563/1000000)⟩, ⟨69, true, (13509/125000)⟩, ⟨256, true, (176011/1000000)⟩, ⟨469, true, (234919/1000000)⟩, ⟨146, true, (181363/1000000)⟩, ⟨149, true, (100677/1000000)⟩, ⟨129, true, (49727/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 21, 22, 23, 25, 27, 28, 30, 32, 33, 35, 37, 39, 43, 46, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [17, 11, 45], ⟨468, true, (80797/250000)⟩⟩, ⟨.polynomial 2, [25, 31, 71, 9, 39], ⟨29, true, (56783/500000)⟩⟩, ⟨.polynomial 52, [6, 22, 66, 11, 36], ⟨234, true, (74791/500000)⟩⟩, ⟨.polynomial 53, [0, 63, 6, 21, 40], ⟨236, true, (18881/100000)⟩⟩, ⟨.polynomial 44, [66, 31, 12, 21, 26], ⟨479, true, (88253/500000)⟩⟩, ⟨.polynomial 4, [75, 34, 70, 14, 48], ⟨129, true, (49729/500000)⟩⟩, ⟨.polynomial 5, [62, 52, 60, 55, 18], ⟨139, true, (133843/1000000)⟩⟩, ⟨.polynomial 55, [25, 53, 67, 35, 20], ⟨126, true, (23211/200000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (23211/200000)⟩, ⟨139, true, (133843/1000000)⟩, ⟨129, true, (49729/500000)⟩, ⟨479, true, (88253/500000)⟩, ⟨236, true, (18881/100000)⟩, ⟨234, true, (74791/500000)⟩, ⟨29, true, (56783/500000)⟩, ⟨468, true, (80797/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 6, [75, 10, 14, 70, 23], ⟨27, true, (4553/31250)⟩⟩, ⟨.polynomial 7, [17, 58, 3, 59, 44], ⟨149, true, (20137/200000)⟩⟩, ⟨.polynomial 9, [64, 33, 56, 78, 3, 76, 52], ⟨369, true, (146133/1000000)⟩⟩, ⟨.polynomial 10, [74, 36, 61, 80, 19, 77, 46], ⟨46, true, (13993/100000)⟩⟩, ⟨.polynomial 12, [80, 72, 12, 10, 78, 15, 47], ⟨36, true, (82831/500000)⟩⟩, ⟨.polynomial 14, [72, 73, 67, 21, 14, 7, 52], ⟨146, true, (90687/500000)⟩⟩, ⟨.polynomial 15, [70, 74, 68, 35, 14, 8, 53], ⟨156, true, (10091/62500)⟩⟩, ⟨.polynomial 17, [33, 8, 75, 74, 23, 69, 55], ⟨469, true, (2937/12500)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (2937/12500)⟩, ⟨156, true, (10091/62500)⟩, ⟨146, true, (90687/500000)⟩, ⟨36, true, (82831/500000)⟩, ⟨46, true, (13993/100000)⟩, ⟨369, true, (146133/1000000)⟩, ⟨149, true, (20137/200000)⟩, ⟨27, true, (4553/31250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 18, [42, 9, 76, 72, 37, 70, 56], ⟨569, true, (172541/1000000)⟩⟩, ⟨.polynomial 19, [41, 2, 26, 83, 87, 49, 60], ⟨256, true, (88039/500000)⟩⟩, ⟨.polynomial 20, [8, 37, 12, 35, 26, 65, 56], ⟨679, true, (10417/100000)⟩⟩, ⟨.polynomial 47, [43, 65, 26, 79, 89, 3, 57], ⟨69, true, (108111/1000000)⟩⟩, ⟨.polynomial 22, [88, 65, 86, 36, 7, 68, 51], ⟨78, true, (55731/500000)⟩⟩, ⟨.polynomial 23, [12, 88, 83], ⟨24, true, (20731/62500)⟩⟩, ⟨.polynomial 57, [9, 36, 76], ⟨13, true, (389793/1000000)⟩⟩, ⟨.polynomial 24, [11, 37, 9], ⟨14, true, (90487/200000)⟩⟩]
def state64 : List Endpoint := [⟨14, true, (90487/200000)⟩, ⟨13, true, (389793/1000000)⟩, ⟨24, true, (20731/62500)⟩, ⟨78, true, (55731/500000)⟩, ⟨69, true, (108111/1000000)⟩, ⟨679, true, (10417/100000)⟩, ⟨256, true, (88039/500000)⟩, ⟨569, true, (172541/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨14, true, (90487/200000)⟩, ⟨13, true, (389793/1000000)⟩, ⟨24, true, (20731/62500)⟩, ⟨78, true, (55731/500000)⟩, ⟨69, true, (108111/1000000)⟩, ⟨679, true, (10417/100000)⟩, ⟨256, true, (88039/500000)⟩, ⟨569, true, (172541/1000000)⟩, ⟨469, true, (2937/12500)⟩, ⟨156, true, (10091/62500)⟩, ⟨146, true, (90687/500000)⟩, ⟨369, true, (146133/1000000)⟩, ⟨27, true, (4553/31250)⟩, ⟨126, true, (23211/200000)⟩, ⟨479, true, (88253/500000)⟩, ⟨236, true, (18881/100000)⟩, ⟨234, true, (74791/500000)⟩, ⟨468, true, (80797/250000)⟩, ⟨356, true, (314279/1000000)⟩, ⟨235, true, (162013/500000)⟩, ⟨17, true, (326099/1000000)⟩, ⟨249, true, (357877/500000)⟩, ⟨124, true, (352303/500000)⟩, ⟨37, true, (163179/1000000)⟩, ⟨478, true, (15679/125000)⟩, ⟨16, true, (131131/1000000)⟩, ⟨267, true, (142231/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 19, 20, 21, 23, 24, 29, 30, 32, 33, 34, 35, 38, 43, 55, 56, 57, 60, 61, 65, 66, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 94] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 26, [53, 3, 24], ⟨48, true, (164947/500000)⟩⟩, ⟨.polynomial 27, [53, 5, 8], ⟨59, true, (93413/250000)⟩⟩, ⟨.polynomial 48, [17, 15, 44], ⟨123, true, (79573/200000)⟩⟩, ⟨.polynomial 28, [18, 49, 14], ⟨239, true, (427943/1000000)⟩⟩, ⟨.polynomial 29, [35, 50, 12], ⟨246, false, (109707/200000)⟩⟩, ⟨.polynomial 30, [11, 51, 12], ⟨259, true, (441619/1000000)⟩⟩, ⟨.polynomial 31, [19, 32, 42], ⟨127, true, (175643/500000)⟩⟩, ⟨.polynomial 58, [33, 53, 12], ⟨279, true, (339401/1000000)⟩⟩]
def state65 : List Endpoint := [⟨279, true, (339401/1000000)⟩, ⟨127, true, (175643/500000)⟩, ⟨259, true, (441619/1000000)⟩, ⟨246, false, (109707/200000)⟩, ⟨239, true, (427943/1000000)⟩, ⟨123, true, (79573/200000)⟩, ⟨59, true, (93413/250000)⟩, ⟨48, true, (164947/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [42, 53, 61, 31, 60, 26, 36], ⟨567, true, (3207/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [42, 18, 34, 61, 21, 56, 2], ⟨267, true, (71143/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [42, 17, 14, 62, 12, 59, 31], ⟨246, true, (354319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [43, 18, 15, 63, 64, 51, 25], ⟨467, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [7, 0, 2, 60, 34, 22], ⟨147, true, (41331/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 21, 59, 2, 67, 13, 64], ⟨16, true, (131137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [45, 22, 60, 3, 30, 10], ⟨236, true, (37773/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [46, 23, 61, 4, 45, 54, 44], ⟨568, false, (67489/100000)⟩⟩]
def state66 : List Endpoint := [⟨568, false, (67489/100000)⟩, ⟨236, true, (37773/200000)⟩, ⟨16, true, (131137/1000000)⟩, ⟨147, true, (41331/250000)⟩, ⟨467, true, (52383/500000)⟩, ⟨246, true, (354319/1000000)⟩, ⟨267, true, (71143/500000)⟩, ⟨567, true, (3207/25000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨568, false, (67489/100000)⟩, ⟨236, true, (37773/200000)⟩, ⟨16, true, (131137/1000000)⟩, ⟨147, true, (41331/250000)⟩, ⟨467, true, (52383/500000)⟩, ⟨567, true, (3207/25000)⟩, ⟨279, true, (339401/1000000)⟩, ⟨259, true, (441619/1000000)⟩, ⟨239, true, (427943/1000000)⟩, ⟨123, true, (79573/200000)⟩, ⟨59, true, (93413/250000)⟩, ⟨48, true, (164947/500000)⟩, ⟨14, true, (90487/200000)⟩, ⟨13, true, (389793/1000000)⟩, ⟨78, true, (55731/500000)⟩, ⟨468, true, (80797/250000)⟩, ⟨235, true, (162013/500000)⟩, ⟨17, true, (326099/1000000)⟩, ⟨249, true, (357877/500000)⟩, ⟨124, true, (352303/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 33, 35, 36, 37, 38, 43, 51, 53, 54, 55, 57, 58, 59, 60, 62, 66, 68, 69] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [20, 5, 25, 27, 28, 24, 15], ⟨478, true, (31359/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [1, 22, 23, 6, 17, 2, 31], ⟨237, true, (27609/200000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (27609/200000)⟩, ⟨478, true, (31359/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-389793/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-164947/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-90487/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93413/250000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-162013/500000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-427943/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-79573/200000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-357877/500000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-352303/500000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-441619/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-80797/250000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-131137/1000000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-27609/200000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-31359/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-326099/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-41331/250000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-55731/500000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-52383/500000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-339401/1000000),[])]
def factor24 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor25 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (389793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((389793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (164947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((164947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (90487/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((90487/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (93413/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93413/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (162013/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((162013/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (427943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((427943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (79573/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((79573/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (357877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((357877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (352303/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((352303/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (441619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((441619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (80797/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((80797/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (131137/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((131137/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (27609/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((27609/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (31359/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((31359/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (326099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((326099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (41331/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((41331/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (55731/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((55731/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (52383/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((52383/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (339401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((339401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(195253/500000)), ((328507/500000),(220/251)), ((530333/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((115879/250000),(156699/200000)), ((294981/1000000),(10179/15625)), ((101431/125000),1), ((31/251),(463999/1000000)), ((31/251),(365079/1000000)), ((103591/125000),1)]

def box0 : Box := [((31/251),(21203/50000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((453399/1000000),(220/251)), ((34363/62500),(220/251)), ((28797/50000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((702049/1000000),1), ((31/251),(546601/1000000)), ((31/251),(28137/62500)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(13493/31250)⟩, ⟨0,5,true,(17757/31250)⟩, ⟨1,3,true,(453399/1000000)⟩, ⟨1,11,false,(546601/1000000)⟩, ⟨2,0,false,(21203/50000)⟩, ⟨2,5,true,(28797/50000)⟩, ⟨3,4,true,(34363/62500)⟩, ⟨3,12,false,(28137/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(21203/50000)), ((31/251),(422567/1000000)), ((577433/1000000),(220/251)), ((453399/1000000),(220/251)), ((141281/250000),(220/251)), ((578817/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((702049/1000000),1), ((31/251),(546601/1000000)), ((31/251),(28137/62500)), ((157119/200000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(552469/1000000)⟩, ⟨5,1,false,(56069/125000)⟩, ⟨5,2,true,(68931/125000)⟩, ⟨6,1,false,(422567/1000000)⟩, ⟨6,2,true,(577433/1000000)⟩, ⟨7,13,true,(157119/200000)⟩, ⟨8,5,true,(578817/1000000)⟩, ⟨9,4,true,(141281/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(21203/50000)), ((31/251),(422567/1000000)), ((577433/1000000),(220/251)), ((453399/1000000),(220/251)), ((141281/250000),(220/251)), ((578817/1000000),(220/251)), ((34831/200000),(208637/500000)), ((88279/250000),(119247/200000)), ((433073/1000000),(837309/1000000)), ((183329/1000000),(732729/1000000)), ((743081/1000000),1), ((31/251),(253883/500000)), ((31/251),(108719/250000)), ((157119/200000),1)]
def cutGroup2 : List Cut := [⟨9,12,false,(108719/250000)⟩, ⟨10,10,true,(743081/1000000)⟩, ⟨11,11,false,(253883/500000)⟩, ⟨12,6,true,(34831/200000)⟩, ⟨13,7,false,(119247/200000)⟩, ⟨14,9,true,(183329/1000000)⟩, ⟨15,8,false,(837309/1000000)⟩, ⟨16,8,true,(433073/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(181851/500000)), ((31/251),(422567/1000000)), ((577433/1000000),(220/251)), ((453399/1000000),(220/251)), ((141281/250000),(220/251)), ((578817/1000000),(220/251)), ((43301/200000),(2933/8000)), ((80753/200000),(119247/200000)), ((433073/1000000),(156699/200000)), ((234967/1000000),(86803/125000)), ((743081/1000000),1), ((31/251),(253883/500000)), ((31/251),(108719/250000)), ((157119/200000),1)]
def cutGroup3 : List Cut := [⟨17,9,false,(711171/1000000)⟩, ⟨18,9,true,(234967/1000000)⟩, ⟨19,9,false,(86803/125000)⟩, ⟨20,0,false,(181851/500000)⟩, ⟨20,6,false,(2933/8000)⟩, ⟨20,7,true,(80753/200000)⟩, ⟨21,6,true,(43301/200000)⟩, ⟨22,8,false,(156699/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(181851/500000)), ((31/251),(422567/1000000)), ((119631/200000),(220/251)), ((126653/250000),(220/251)), ((141281/250000),(220/251)), ((84641/125000),(220/251)), ((43301/200000),(2933/8000)), ((80753/200000),(110777/200000)), ((115879/250000),(156699/200000)), ((234967/1000000),(86803/125000)), ((743081/1000000),1), ((31/251),(463999/1000000)), ((31/251),(108719/250000)), ((157119/200000),1)]
def cutGroup4 : List Cut := [⟨23,8,true,(231453/500000)⟩, ⟨24,5,true,(307987/500000)⟩, ⟨25,8,true,(115879/250000)⟩, ⟨11,3,true,(126653/250000)⟩, ⟨11,11,false,(463999/1000000)⟩, ⟨13,2,true,(119631/200000)⟩, ⟨13,5,true,(84641/125000)⟩, ⟨13,7,false,(110777/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(266629/1000000)), ((31/251),(80567/200000)), ((119631/200000),(220/251)), ((126653/250000),(220/251)), ((328507/500000),(220/251)), ((84641/125000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((115879/250000),(156699/200000)), ((267087/1000000),(10179/15625)), ((743081/1000000),1), ((31/251),(463999/1000000)), ((31/251),(108719/250000)), ((157119/200000),1)]
def cutGroup5 : List Cut := [⟨26,9,true,(267087/1000000)⟩, ⟨19,9,false,(653631/1000000)⟩, ⟨20,0,false,(266629/1000000)⟩, ⟨20,4,true,(328507/500000)⟩, ⟨20,6,false,(12971/40000)⟩, ⟨20,7,true,(89223/200000)⟩, ⟨27,9,false,(10179/15625)⟩, ⟨21,1,false,(80567/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(266629/1000000)), ((31/251),(80567/200000)), ((328507/500000),(220/251)), ((530333/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((115879/250000),(156699/200000)), ((294981/1000000),(10179/15625)), ((101431/125000),1), ((31/251),(463999/1000000)), ((31/251),(365079/1000000)), ((103591/125000),1)]
def cutGroup6 : List Cut := [⟨21,12,false,(365079/1000000)⟩, ⟨28,2,true,(328507/500000)⟩, ⟨7,13,true,(788599/1000000)⟩, ⟨10,10,true,(101431/125000)⟩, ⟨29,13,true,(103591/125000)⟩, ⟨11,3,true,(530333/1000000)⟩, ⟨13,5,true,(733371/1000000)⟩, ⟨26,9,true,(294981/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨21,1,false,(195253/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-35553617123/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((8895117/157502500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-120049623751/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21091908387/125000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4918808462283/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-68005913167/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2478871711449/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1680764303801/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((417258144871/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-247243760649/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((27959437367/490234375000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-46748033816601/984390625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (2,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨568, false, (8150874617/12600200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (33131449/50200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52010376219/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (5944660821/50000000000)⟩, ⟨234, true, (35334496791/250000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (35553617123/250000000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (49045026810581/125500000000000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (111592239/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((111592239/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52010376219/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52010376219/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25719263593/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25719263593/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (12301520563169/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((12301520563169/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (63350511353613/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((63350511353613/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97100463/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97100463/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (93766854231943/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-93766854231943/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (329473671477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-329473671477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (139407761/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-139407761/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (5944660821/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-5944660821/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (35334496791/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-35334496791/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (35553617123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-35553617123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (49045026810581/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-49045026810581/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(1,[24, 347]), (-1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (-1,[124, 56]), (1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (-1,[247, 16]), (-1,[47, 126]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,3,8,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [[(-1,[24, 127]), (-1,[12, 247]), (1,[27, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(-1,[135]), (-1,[136]), (1,[356]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 69, 28], ⟨17, true, (287051/1000000)⟩⟩, ⟨.polynomial 1, [67, 58, 45], ⟨123, true, (304893/1000000)⟩⟩, ⟨.polynomial 2, [68, 55, 44], ⟨239, true, (304893/1000000)⟩⟩, ⟨.polynomial 3, [16, 64, 59], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [16, 65, 38], ⟨267, false, (304101/1000000)⟩⟩, ⟨.polynomial 5, [89, 64, 88, 69, 18], ⟨25, true, (193459/1000000)⟩⟩, ⟨.polynomial 6, [90, 61, 89, 66, 19], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [70, 60, 69, 62, 18], ⟨126, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨25, true, (193459/1000000)⟩, ⟨267, false, (304101/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨239, true, (304893/1000000)⟩, ⟨123, true, (304893/1000000)⟩, ⟨17, true, (287051/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 57, 73, 59, 25], ⟨138, true, (60613/500000)⟩⟩, ⟨.polynomial 9, [89, 70, 83, 76, 34], ⟨347, true, (49019/500000)⟩⟩, ⟨.polynomial 10, [85, 71, 84, 73, 35], ⟨147, true, (213851/1000000)⟩⟩, ⟨.polynomial 11, [94, 46, 81, 74, 32], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [59, 39, 56, 42, 13], ⟨139, true, (167159/1000000)⟩⟩, ⟨.polynomial 13, [87, 69, 12, 74, 9], ⟨27, true, (104347/1000000)⟩⟩, ⟨.polynomial 14, [74, 44, 2, 50, 23], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [13, 88, 59, 9, 7, 94, 35], ⟨236, true, (43249/250000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (43249/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨27, true, (104347/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨147, true, (213851/1000000)⟩, ⟨347, true, (49019/500000)⟩, ⟨138, true, (60613/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 88, 43, 95, 3, 89, 36], ⟨369, true, (155449/1000000)⟩⟩, ⟨.polynomial 17, [81, 85, 53, 99, 77, 90, 26], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 18, [82, 17, 58, 4, 77, 92, 31], ⟨57, true, (80347/500000)⟩⟩, ⟨.polynomial 19, [98, 72, 65, 12, 92, 16, 41], ⟨259, true, (74177/250000)⟩⟩, ⟨.polynomial 20, [71, 73, 64, 80, 70, 8, 34], ⟨146, true, (98421/500000)⟩⟩, ⟨.polynomial 21, [15, 65, 94, 19, 103, 68, 44], ⟨256, true, (40701/250000)⟩⟩, ⟨.polynomial 22, [84, 9, 75, 73, 82, 66, 37], ⟨469, true, (246719/1000000)⟩⟩, ⟨.polynomial 23, [1, 10, 76, 70, 3, 67, 38], ⟨569, true, (21953/125000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (21953/125000)⟩, ⟨469, true, (246719/1000000)⟩, ⟨256, true, (40701/250000)⟩, ⟨146, true, (98421/500000)⟩, ⟨259, true, (74177/250000)⟩, ⟨57, true, (80347/500000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨369, true, (155449/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [108, 55, 87, 97, 107, 63, 45], ⟨256, true, (83013/500000)⟩⟩, ⟨.polynomial 25, [109, 53, 86, 96, 99, 17, 28], ⟨27, true, (104433/1000000)⟩⟩, ⟨.polynomial 26, [11, 80, 14, 60, 86, 54, 39], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 27, [111, 54, 102, 80, 110, 4, 40], ⟨69, true, (13163/125000)⟩⟩, ⟨.polynomial 28, [107, 54, 101, 69, 106, 57, 34], ⟨78, true, (32609/250000)⟩⟩, ⟨.polynomial 29, [3, 103, 90], ⟨24, true, (290433/1000000)⟩⟩, ⟨.polynomial 30, [12, 2, 7], ⟨49, true, (241841/500000)⟩⟩, ⟨.polynomial 31, [105, 2, 63], ⟨48, true, (79109/250000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (79109/250000)⟩, ⟨49, true, (241841/500000)⟩, ⟨24, true, (290433/1000000)⟩, ⟨78, true, (32609/250000)⟩, ⟨69, true, (13163/125000)⟩, ⟨679, true, (47159/500000)⟩, ⟨27, true, (104433/1000000)⟩, ⟨256, true, (83013/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [105, 4, 8], ⟨59, true, (46741/125000)⟩⟩, ⟨.polynomial 33, [17, 86, 16], ⟨239, true, (84289/200000)⟩⟩, ⟨.polynomial 34, [9, 87, 10], ⟨259, true, (8693/20000)⟩⟩, ⟨.polynomial 35, [27, 89, 63], ⟨127, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [4, 61], ⟨248, true, (32059/200000)⟩⟩, ⟨.polynomial 37, [21, 32], ⟨237, true, (12157/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [63, 99, 112, 12, 121, 51], ⟨127, false, (107279/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [64, 100, 113, 13, 8, 99], ⟨479, true, (54243/250000)⟩⟩]
def state4 : List Endpoint := [⟨479, true, (54243/250000)⟩, ⟨127, false, (107279/200000)⟩, ⟨237, true, (12157/100000)⟩, ⟨248, true, (32059/200000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (8693/20000)⟩, ⟨239, true, (84289/200000)⟩, ⟨59, true, (46741/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨479, true, (54243/250000)⟩, ⟨127, false, (107279/200000)⟩, ⟨237, true, (12157/100000)⟩, ⟨248, true, (32059/200000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (8693/20000)⟩, ⟨239, true, (84289/200000)⟩, ⟨59, true, (46741/125000)⟩, ⟨24, true, (290433/1000000)⟩, ⟨69, true, (13163/125000)⟩, ⟨679, true, (47159/500000)⟩, ⟨27, true, (104433/1000000)⟩, ⟨256, true, (83013/500000)⟩, ⟨569, true, (21953/125000)⟩, ⟨469, true, (246719/1000000)⟩, ⟨146, true, (98421/500000)⟩, ⟨57, true, (80347/500000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨236, true, (43249/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨147, true, (213851/1000000)⟩, ⟨347, true, (49019/500000)⟩, ⟨138, true, (60613/500000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52010376219/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (35334496791/250000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (35553617123/250000000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (49045026810581/125500000000000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 98, 99, 101, 103, 104, 105, 107, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [47, 73, 81, 11, 7, 5, 55], ⟨579, true, (207701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [47, 24, 82, 85, 81, 64, 59], ⟨567, true, (126207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [45, 55, 81, 82, 10, 77, 76], ⟨246, true, (340521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [46, 56, 82, 83, 14, 74, 7], ⟨267, true, (24739/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [45, 17, 13, 84, 85, 61, 4], ⟨467, true, (110469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [44, 67, 76, 7, 94, 90, 85], ⟨67, true, (12901/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 67, 31, 24, 81, 75, 65], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [44, 24, 77, 25, 46, 36], ⟨356, false, (659989/1000000)⟩⟩]
def state5 : List Endpoint := [⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨67, true, (12901/125000)⟩, ⟨467, true, (110469/1000000)⟩, ⟨267, true, (24739/200000)⟩, ⟨246, true, (340521/1000000)⟩, ⟨567, true, (126207/1000000)⟩, ⟨579, true, (207701/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 23, 33, 5, 84, 74, 32], ⟨368, true, (20793/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [45, 31, 13, 82, 85, 75, 33], ⟨378, true, (47997/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [45, 5, 6, 83, 45], ⟨267, false, (35829/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [45, 25, 81, 8, 101, 93, 89], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [46, 26, 82, 9, 89, 18], ⟨236, true, (178729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [47, 27, 83, 10, 87, 34], ⟨126, true, (111399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [48, 28, 84, 11, 50, 33], ⟨146, false, (405009/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [16, 65, 11, 1, 20, 67, 14], ⟨569, true, (22007/125000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (22007/125000)⟩, ⟨146, false, (405009/1000000)⟩, ⟨126, true, (111399/1000000)⟩, ⟨236, true, (178729/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨267, false, (35829/125000)⟩, ⟨378, true, (47997/500000)⟩, ⟨368, true, (20793/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [8, 14, 76, 78, 82, 72, 70], ⟨478, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [44, 65, 0, 12, 25, 106, 105], ⟨27, true, (62737/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 66, 69, 16, 104, 103, 101], ⟨37, true, (11623/62500)⟩⟩, ⟨.polynomial 38, [14, 69], ⟨124, true, (710319/1000000)⟩⟩, ⟨.polynomial 39, [15, 30], ⟨249, true, (711637/1000000)⟩⟩, ⟨.polynomial 40, [3, 102, 94], ⟨24, true, (155737/500000)⟩⟩, ⟨.polynomial 41, [107, 10, 83], ⟨13, true, (200653/500000)⟩⟩, ⟨.polynomial 42, [103, 11, 76], ⟨15, true, (200653/500000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (200653/500000)⟩, ⟨13, true, (200653/500000)⟩, ⟨24, true, (155737/500000)⟩, ⟨249, true, (711637/1000000)⟩, ⟨124, true, (710319/1000000)⟩, ⟨37, true, (11623/62500)⟩, ⟨27, true, (62737/500000)⟩, ⟨478, true, (119209/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨15, true, (200653/500000)⟩, ⟨13, true, (200653/500000)⟩, ⟨24, true, (155737/500000)⟩, ⟨249, true, (711637/1000000)⟩, ⟨124, true, (710319/1000000)⟩, ⟨37, true, (11623/62500)⟩, ⟨478, true, (119209/1000000)⟩, ⟨569, true, (22007/125000)⟩, ⟨146, false, (405009/1000000)⟩, ⟨126, true, (111399/1000000)⟩, ⟨236, true, (178729/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨267, false, (35829/125000)⟩, ⟨378, true, (47997/500000)⟩, ⟨368, true, (20793/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨67, true, (12901/125000)⟩, ⟨467, true, (110469/1000000)⟩, ⟨267, true, (24739/200000)⟩, ⟨246, true, (340521/1000000)⟩, ⟨248, true, (32059/200000)⟩, ⟨69, true, (13163/125000)⟩, ⟨256, true, (83013/500000)⟩, ⟨57, true, (80347/500000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52010376219/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (49045026810581/125500000000000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 33, 36, 40, 41, 43, 44, 45, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 102, 104, 105, 106, 107, 110, 111, 112, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [74, 22, 7], ⟨59, true, (9359/25000)⟩⟩, ⟨.polynomial 0, [12, 18, 53], ⟨17, true, (328863/1000000)⟩⟩, ⟨.polynomial 1, [12, 11, 61], ⟨123, true, (47891/125000)⟩⟩, ⟨.polynomial 2, [13, 70, 28], ⟨239, true, (213589/500000)⟩⟩, ⟨.polynomial 44, [27, 71, 11], ⟨259, true, (217541/500000)⟩⟩, ⟨.polynomial 45, [14, 24, 57], ⟨127, true, (164047/500000)⟩⟩, ⟨.polynomial 46, [24, 12, 56], ⟨468, true, (161339/500000)⟩⟩, ⟨.polynomial 47, [85, 18, 8, 81, 52], ⟨36, true, (37721/200000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (37721/200000)⟩, ⟨468, true, (161339/500000)⟩, ⟨127, true, (164047/500000)⟩, ⟨259, true, (217541/500000)⟩, ⟨239, true, (213589/500000)⟩, ⟨123, true, (47891/125000)⟩, ⟨17, true, (328863/1000000)⟩, ⟨59, true, (9359/25000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [10, 77, 90, 79, 46], ⟨25, true, (212531/1000000)⟩⟩, ⟨.polynomial 48, [11, 3, 91, 79, 47], ⟨27, true, (6323/50000)⟩⟩, ⟨.polynomial 6, [12, 38, 92, 13, 48], ⟨29, true, (110049/1000000)⟩⟩, ⟨.polynomial 49, [8, 32, 83, 15, 44], ⟨234, true, (15441/100000)⟩⟩, ⟨.polynomial 7, [16, 79, 32, 40, 48], ⟨126, true, (11313/100000)⟩⟩, ⟨.polynomial 8, [10, 77, 85, 79, 55], ⟨138, true, (529/4000)⟩⟩, ⟨.polynomial 9, [93, 84, 89, 2, 63], ⟨347, true, (100447/1000000)⟩⟩, ⟨.polynomial 11, [97, 41, 88, 19, 61], ⟨129, true, (99799/1000000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (99799/1000000)⟩, ⟨347, true, (100447/1000000)⟩, ⟨138, true, (529/4000)⟩, ⟨126, true, (11313/100000)⟩, ⟨234, true, (15441/100000)⟩, ⟨29, true, (110049/1000000)⟩, ⟨27, true, (6323/50000)⟩, ⟨25, true, (212531/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [16, 75, 27, 78, 63], ⟨156, true, (37721/200000)⟩⟩, ⟨.polynomial 14, [20, 71, 1, 72, 51], ⟨149, true, (50109/500000)⟩⟩, ⟨.polynomial 51, [43, 9, 85, 96, 14, 92, 61], ⟨236, true, (12677/62500)⟩⟩, ⟨.polynomial 16, [78, 18, 70, 97, 46, 93, 64], ⟨369, true, (84443/500000)⟩⟩, ⟨.polynomial 52, [70, 98, 33, 94, 34, 44, 64], ⟨367, true, (49479/500000)⟩⟩, ⟨.polynomial 53, [92, 32, 79, 102, 25, 95, 56], ⟨46, true, (70153/500000)⟩⟩, ⟨.polynomial 18, [93, 20, 80, 12, 91, 97, 60], ⟨57, true, (177119/1000000)⟩⟩, ⟨.polynomial 20, [89, 90, 82, 26, 88, 7, 62], ⟨146, true, (200157/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (200157/1000000)⟩, ⟨57, true, (177119/1000000)⟩, ⟨46, true, (70153/500000)⟩, ⟨367, true, (49479/500000)⟩, ⟨369, true, (84443/500000)⟩, ⟨236, true, (12677/62500)⟩, ⟨149, true, (50109/500000)⟩, ⟨156, true, (37721/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [15, 83, 98, 21, 105, 86, 71], ⟨256, true, (35303/200000)⟩⟩, ⟨.polynomial 22, [45, 52, 92, 91, 28, 84, 65], ⟨469, true, (132393/500000)⟩⟩, ⟨.polynomial 23, [1, 53, 93, 88, 21, 85, 66], ⟨569, true, (39719/200000)⟩⟩, ⟨.polynomial 24, [29, 10, 31, 101, 109, 43, 73], ⟨256, true, (91853/500000)⟩⟩, ⟨.polynomial 25, [30, 80, 98, 39, 103, 15, 36], ⟨27, true, (3199/25000)⟩⟩, ⟨.polynomial 26, [11, 48, 13, 47, 32, 81, 67], ⟨679, true, (102229/1000000)⟩⟩, ⟨.polynomial 27, [32, 81, 106, 97, 112, 4, 68], ⟨69, true, (110667/1000000)⟩⟩, ⟨.polynomial 29, [2, 106, 101], ⟨24, true, (7849/25000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (7849/25000)⟩, ⟨69, true, (110667/1000000)⟩, ⟨679, true, (102229/1000000)⟩, ⟨27, true, (3199/25000)⟩, ⟨256, true, (91853/500000)⟩, ⟨569, true, (39719/200000)⟩, ⟨469, true, (132393/500000)⟩, ⟨256, true, (35303/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨24, true, (7849/25000)⟩, ⟨69, true, (110667/1000000)⟩, ⟨679, true, (102229/1000000)⟩, ⟨27, true, (3199/25000)⟩, ⟨256, true, (91853/500000)⟩, ⟨569, true, (39719/200000)⟩, ⟨469, true, (132393/500000)⟩, ⟨146, true, (200157/1000000)⟩, ⟨57, true, (177119/1000000)⟩, ⟨46, true, (70153/500000)⟩, ⟨367, true, (49479/500000)⟩, ⟨369, true, (84443/500000)⟩, ⟨236, true, (12677/62500)⟩, ⟨149, true, (50109/500000)⟩, ⟨156, true, (37721/200000)⟩, ⟨129, true, (99799/1000000)⟩, ⟨347, true, (100447/1000000)⟩, ⟨138, true, (529/4000)⟩, ⟨126, true, (11313/100000)⟩, ⟨29, true, (110049/1000000)⟩, ⟨36, true, (37721/200000)⟩, ⟨468, true, (161339/500000)⟩, ⟨17, true, (328863/1000000)⟩, ⟨249, true, (711637/1000000)⟩, ⟨124, true, (710319/1000000)⟩, ⟨37, true, (11623/62500)⟩, ⟨16, true, (26531/200000)⟩, ⟨267, false, (35829/125000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨267, true, (24739/200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 30, 35, 36, 37, 43, 44, 47, 48, 51, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 54, [20, 26, 60], ⟨13, true, (20713/50000)⟩⟩, ⟨.polynomial 55, [10, 27, 8], ⟨14, true, (236559/500000)⟩⟩, ⟨.polynomial 30, [11, 3, 8], ⟨49, true, (515759/1000000)⟩⟩, ⟨.polynomial 56, [78, 29, 17], ⟨15, true, (20713/50000)⟩⟩, ⟨.polynomial 32, [79, 5, 9], ⟨59, true, (201131/500000)⟩⟩, ⟨.polynomial 33, [17, 73, 16], ⟨239, true, (232359/500000)⟩⟩, ⟨.polynomial 34, [10, 74, 11], ⟨259, true, (475301/1000000)⟩⟩, ⟨.polynomial 35, [25, 37, 60], ⟨127, true, (13193/40000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (13193/40000)⟩, ⟨259, true, (475301/1000000)⟩, ⟨239, true, (232359/500000)⟩, ⟨59, true, (201131/500000)⟩, ⟨15, true, (20713/50000)⟩, ⟨49, true, (515759/1000000)⟩, ⟨14, true, (236559/500000)⟩, ⟨13, true, (20713/50000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [20, 35], ⟨237, true, (73/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [59, 80, 85, 12, 28, 46], ⟨279, false, (266627/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [60, 81, 86, 13, 8, 34], ⟨147, true, (13627/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [61, 82, 87, 14, 8, 34], ⟨479, true, (226131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [61, 28, 88, 37, 87, 74, 41], ⟨567, true, (26599/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [61, 73, 39, 33, 9, 76], ⟨156, true, (19043/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [60, 0, 40, 89, 92, 13], ⟨36, true, (19043/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [61, 1, 41, 90, 18, 84, 7], ⟨267, true, (68229/500000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (68229/500000)⟩, ⟨36, true, (19043/100000)⟩, ⟨156, true, (19043/100000)⟩, ⟨567, true, (26599/200000)⟩, ⟨479, true, (226131/1000000)⟩, ⟨147, true, (13627/62500)⟩, ⟨279, false, (266627/500000)⟩, ⟨237, true, (73/500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [60, 21, 17, 91, 16, 88, 39], ⟨246, true, (350483/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [61, 22, 18, 92, 93, 75, 5], ⟨467, true, (111759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [60, 79, 87, 9, 98, 3, 93], ⟨67, true, (105033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 26, 37, 2, 92, 84, 36], ⟨368, true, (54347/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 9, 12, 91, 93, 85, 37], ⟨378, true, (24291/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [60, 10, 13, 92, 60], ⟨147, false, (45367/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [60, 4, 6, 93, 60], ⟨267, false, (142671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [60, 29, 91, 6, 47, 38], ⟨126, true, (57637/500000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (57637/500000)⟩, ⟨267, false, (142671/500000)⟩, ⟨147, false, (45367/100000)⟩, ⟨378, true, (24291/250000)⟩, ⟨368, true, (54347/500000)⟩, ⟨67, true, (105033/1000000)⟩, ⟨467, true, (111759/1000000)⟩, ⟨246, true, (350483/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [61, 30, 92, 7, 61], ⟨469, false, (108253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [62, 31, 93, 8, 61, 58, 80], ⟨156, false, (12917/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 28, 94, 10, 107, 48, 100], ⟨16, true, (67067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [55, 14, 37, 88, 92, 84, 48], ⟨478, true, (31341/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [60, 79, 0, 10, 28, 108, 107], ⟨27, true, (64599/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [60, 80, 83, 16, 107, 14, 106], ⟨37, true, (188093/1000000)⟩⟩, ⟨.polynomial 38, [12, 83], ⟨124, true, (711609/1000000)⟩⟩, ⟨.polynomial 39, [13, 33], ⟨249, true, (360419/500000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (360419/500000)⟩, ⟨124, true, (711609/1000000)⟩, ⟨37, true, (188093/1000000)⟩, ⟨27, true, (64599/500000)⟩, ⟨478, true, (31341/250000)⟩, ⟨16, true, (67067/500000)⟩, ⟨156, false, (12917/31250)⟩, ⟨469, false, (108253/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨249, true, (360419/500000)⟩, ⟨124, true, (711609/1000000)⟩, ⟨37, true, (188093/1000000)⟩, ⟨27, true, (64599/500000)⟩, ⟨478, true, (31341/250000)⟩, ⟨16, true, (67067/500000)⟩, ⟨156, false, (12917/31250)⟩, ⟨469, false, (108253/250000)⟩, ⟨126, true, (57637/500000)⟩, ⟨267, false, (142671/500000)⟩, ⟨147, false, (45367/100000)⟩, ⟨378, true, (24291/250000)⟩, ⟨368, true, (54347/500000)⟩, ⟨67, true, (105033/1000000)⟩, ⟨467, true, (111759/1000000)⟩, ⟨246, true, (350483/1000000)⟩, ⟨267, true, (68229/500000)⟩, ⟨36, true, (19043/100000)⟩, ⟨156, true, (19043/100000)⟩, ⟨259, true, (475301/1000000)⟩, ⟨239, true, (232359/500000)⟩, ⟨59, true, (201131/500000)⟩, ⟨49, true, (515759/1000000)⟩, ⟨69, true, (110667/1000000)⟩, ⟨256, true, (91853/500000)⟩, ⟨146, true, (200157/1000000)⟩, ⟨57, true, (177119/1000000)⟩, ⟨46, true, (70153/500000)⟩, ⟨369, true, (84443/500000)⟩, ⟨236, true, (12677/62500)⟩, ⟨149, true, (50109/500000)⟩, ⟨129, true, (99799/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27, 29, 33, 36, 39, 40, 41, 43, 44, 45, 47, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [3, 77, 72], ⟨24, true, (157599/500000)⟩⟩, ⟨.polynomial 41, [18, 6, 63], ⟨13, true, (104391/250000)⟩⟩, ⟨.polynomial 57, [29, 7, 27], ⟨14, true, (474597/1000000)⟩⟩, ⟨.polynomial 42, [79, 8, 21], ⟨15, true, (104391/250000)⟩⟩, ⟨.polynomial 0, [9, 17, 59], ⟨17, true, (332167/1000000)⟩⟩, ⟨.polynomial 1, [34, 13, 67], ⟨123, true, (205553/500000)⟩⟩, ⟨.polynomial 45, [14, 22, 61], ⟨127, true, (86183/250000)⟩⟩, ⟨.polynomial 46, [21, 11, 60], ⟨468, true, (330123/1000000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (330123/1000000)⟩, ⟨127, true, (86183/250000)⟩, ⟨123, true, (205553/500000)⟩, ⟨17, true, (332167/1000000)⟩, ⟨15, true, (104391/250000)⟩, ⟨14, true, (474597/1000000)⟩, ⟨13, true, (104391/250000)⟩, ⟨24, true, (157599/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [87, 13, 6, 84, 56], ⟨36, true, (12023/62500)⟩⟩, ⟨.polynomial 5, [8, 80, 90, 82, 50], ⟨25, true, (214719/1000000)⟩⟩, ⟨.polynomial 6, [9, 41, 91, 10, 51], ⟨29, true, (112373/1000000)⟩⟩, ⟨.polynomial 8, [5, 77, 85, 79, 56], ⟨138, true, (2128/15625)⟩⟩, ⟨.polynomial 58, [86, 77, 32, 78, 57], ⟨389, true, (29531/250000)⟩⟩, ⟨.polynomial 59, [90, 13, 35, 85, 65], ⟨479, true, (113913/500000)⟩⟩, ⟨.polynomial 11, [95, 44, 89, 15, 63], ⟨129, true, (100267/1000000)⟩⟩, ⟨.polynomial 50, [11, 77, 20, 79, 65], ⟨156, true, (12023/62500)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (12023/62500)⟩, ⟨129, true, (100267/1000000)⟩, ⟨479, true, (113913/500000)⟩, ⟨389, true, (29531/250000)⟩, ⟨138, true, (2128/15625)⟩, ⟨29, true, (112373/1000000)⟩, ⟨25, true, (214719/1000000)⟩, ⟨36, true, (12023/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 12, [80, 70, 78, 73, 22], ⟨139, true, (42187/250000)⟩⟩, ⟨.polynomial 60, [32, 71, 86, 42, 24], ⟨126, true, (118263/1000000)⟩⟩, ⟨.polynomial 13, [95, 11, 13, 90, 28], ⟨27, true, (3469/25000)⟩⟩, ⟨.polynomial 14, [19, 76, 4, 77, 56], ⟨149, true, (25353/250000)⟩⟩, ⟨.polynomial 51, [48, 10, 89, 99, 40, 96, 66], ⟨236, true, (213009/1000000)⟩⟩, ⟨.polynomial 16, [83, 42, 75, 100, 4, 97, 69], ⟨369, true, (86521/500000)⟩⟩, ⟨.polynomial 52, [75, 101, 33, 98, 34, 48, 69], ⟨367, true, (50993/500000)⟩⟩, ⟨.polynomial 17, [96, 46, 81, 103, 23, 99, 60], ⟨46, true, (1769/12500)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (1769/12500)⟩, ⟨367, true, (50993/500000)⟩, ⟨369, true, (86521/500000)⟩, ⟨236, true, (213009/1000000)⟩, ⟨149, true, (25353/250000)⟩, ⟨27, true, (3469/25000)⟩, ⟨126, true, (118263/1000000)⟩, ⟨139, true, (42187/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [97, 19, 85, 5, 95, 101, 65], ⟨57, true, (2811/15625)⟩⟩, ⟨.polynomial 20, [93, 94, 87, 25, 92, 10, 67], ⟨146, true, (201499/1000000)⟩⟩, ⟨.polynomial 22, [41, 9, 95, 94, 26, 88, 69], ⟨469, true, (5389/20000)⟩⟩, ⟨.polynomial 23, [51, 10, 96, 91, 46, 89, 70], ⟨569, true, (103263/500000)⟩⟩, ⟨.polynomial 61, [102, 14, 15, 100, 48, 32, 64], ⟨347, true, (51587/500000)⟩⟩, ⟨.polynomial 24, [28, 13, 30, 105, 110, 62, 78], ⟨256, true, (186373/1000000)⟩⟩, ⟨.polynomial 26, [10, 46, 15, 44, 30, 85, 71], ⟨679, true, (105057/1000000)⟩⟩, ⟨.polynomial 27, [30, 85, 28, 100, 112, 4, 72], ⟨69, true, (11239/100000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (11239/100000)⟩, ⟨679, true, (105057/1000000)⟩, ⟨256, true, (186373/1000000)⟩, ⟨347, true, (51587/500000)⟩, ⟨569, true, (103263/500000)⟩, ⟨469, true, (5389/20000)⟩, ⟨146, true, (201499/1000000)⟩, ⟨57, true, (2811/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨69, true, (11239/100000)⟩, ⟨679, true, (105057/1000000)⟩, ⟨256, true, (186373/1000000)⟩, ⟨347, true, (51587/500000)⟩, ⟨569, true, (103263/500000)⟩, ⟨469, true, (5389/20000)⟩, ⟨146, true, (201499/1000000)⟩, ⟨57, true, (2811/15625)⟩, ⟨46, true, (1769/12500)⟩, ⟨367, true, (50993/500000)⟩, ⟨369, true, (86521/500000)⟩, ⟨236, true, (213009/1000000)⟩, ⟨149, true, (25353/250000)⟩, ⟨27, true, (3469/25000)⟩, ⟨126, true, (118263/1000000)⟩, ⟨156, true, (12023/62500)⟩, ⟨129, true, (100267/1000000)⟩, ⟨138, true, (2128/15625)⟩, ⟨29, true, (112373/1000000)⟩, ⟨36, true, (12023/62500)⟩, ⟨468, true, (330123/1000000)⟩, ⟨17, true, (332167/1000000)⟩, ⟨249, true, (360419/500000)⟩, ⟨124, true, (711609/1000000)⟩, ⟨37, true, (188093/1000000)⟩, ⟨16, true, (67067/500000)⟩, ⟨156, false, (12917/31250)⟩, ⟨267, false, (142671/500000)⟩, ⟨267, true, (68229/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 24, 27, 32, 33, 34, 37, 38, 41, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [13, 74, 69], ⟨24, true, (8119/25000)⟩⟩, ⟨.polynomial 54, [20, 26, 60], ⟨13, true, (209751/500000)⟩⟩, ⟨.polynomial 55, [10, 27, 8], ⟨14, true, (477153/1000000)⟩⟩, ⟨.polynomial 30, [11, 3, 8], ⟨49, true, (3271/6250)⟩⟩, ⟨.polynomial 56, [77, 29, 19], ⟨15, true, (209751/500000)⟩⟩, ⟨.polynomial 32, [78, 5, 9], ⟨59, true, (102979/250000)⟩⟩, ⟨.polynomial 62, [17, 20, 65], ⟨123, true, (26517/62500)⟩⟩, ⟨.polynomial 33, [18, 73, 17], ⟨239, true, (479051/1000000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (479051/1000000)⟩, ⟨123, true, (26517/62500)⟩, ⟨59, true, (102979/250000)⟩, ⟨15, true, (209751/500000)⟩, ⟨49, true, (3271/6250)⟩, ⟨14, true, (477153/1000000)⟩, ⟨13, true, (209751/500000)⟩, ⟨24, true, (8119/25000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [10, 74, 12], ⟨259, true, (485899/1000000)⟩⟩, ⟨.polynomial 35, [23, 37, 61], ⟨127, true, (347721/1000000)⟩⟩, ⟨.polynomial 63, [71, 69, 36], ⟨356, true, (33667/100000)⟩⟩, ⟨.polynomial 37, [22, 38], ⟨237, true, (30719/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [61, 81, 86, 25, 30, 48], ⟨279, false, (266413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [62, 82, 87, 26, 10, 36], ⟨147, true, (219013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [63, 83, 88, 27, 10, 36], ⟨479, true, (229227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [63, 18, 89, 39, 88, 4, 45], ⟨567, true, (133591/1000000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (133591/1000000)⟩, ⟨479, true, (229227/1000000)⟩, ⟨147, true, (219013/1000000)⟩, ⟨279, false, (266413/500000)⟩, ⟨237, true, (30719/200000)⟩, ⟨356, true, (33667/100000)⟩, ⟨127, true, (347721/1000000)⟩, ⟨259, true, (485899/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [63, 75, 41, 35, 11, 77], ⟨156, true, (192641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [62, 0, 42, 90, 93, 15], ⟨36, true, (192641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [63, 1, 43, 91, 31, 85, 8], ⟨267, true, (142249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [62, 23, 19, 92, 18, 89, 41], ⟨246, true, (355579/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [63, 24, 20, 93, 94, 77, 5], ⟨467, true, (22439/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 81, 88, 9, 98, 3, 94], ⟨67, true, (52653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 28, 36, 2, 93, 85, 39], ⟨368, true, (55261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 9, 13, 92, 94, 86, 40], ⟨378, true, (48791/500000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (48791/500000)⟩, ⟨368, true, (55261/500000)⟩, ⟨67, true, (52653/500000)⟩, ⟨467, true, (22439/200000)⟩, ⟨246, true, (355579/1000000)⟩, ⟨267, true, (142249/1000000)⟩, ⟨36, true, (192641/1000000)⟩, ⟨156, true, (192641/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [62, 10, 14, 93, 62], ⟨147, false, (217887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [62, 4, 6, 94, 62], ⟨267, false, (142453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [62, 31, 92, 6, 62], ⟨469, false, (106979/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [63, 32, 93, 7, 62, 59, 81], ⟨156, false, (51007/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 29, 94, 9, 106, 49, 100], ⟨16, true, (16843/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [58, 13, 38, 89, 92, 85, 49], ⟨478, true, (126413/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [61, 80, 83, 14, 106, 12, 105], ⟨37, true, (188411/1000000)⟩⟩, ⟨.polynomial 38, [10, 83], ⟨124, true, (142409/200000)⟩⟩]
def state23 : List Endpoint := [⟨124, true, (142409/200000)⟩, ⟨37, true, (188411/1000000)⟩, ⟨478, true, (126413/1000000)⟩, ⟨16, true, (16843/125000)⟩, ⟨156, false, (51007/125000)⟩, ⟨469, false, (106979/250000)⟩, ⟨267, false, (142453/500000)⟩, ⟨147, false, (217887/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [11, 33], ⟨249, true, (362051/500000)⟩⟩, ⟨.polynomial 41, [15, 4, 92], ⟨13, true, (84077/200000)⟩⟩, ⟨.polynomial 57, [42, 5, 40], ⟨14, true, (477763/1000000)⟩⟩, ⟨.polynomial 42, [108, 6, 18], ⟨15, true, (84077/200000)⟩⟩, ⟨.polynomial 0, [7, 14, 88], ⟨17, true, (6661/20000)⟩⟩, ⟨.polynomial 45, [51, 18, 89], ⟨127, true, (44189/125000)⟩⟩, ⟨.polynomial 46, [17, 8, 88], ⟨468, true, (41451/125000)⟩⟩, ⟨.polynomial 47, [115, 10, 5, 112, 84], ⟨36, true, (193373/1000000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (193373/1000000)⟩, ⟨468, true, (41451/125000)⟩, ⟨127, true, (44189/125000)⟩, ⟨17, true, (6661/20000)⟩, ⟨15, true, (84077/200000)⟩, ⟨14, true, (477763/1000000)⟩, ⟨13, true, (84077/200000)⟩, ⟨249, true, (362051/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨36, true, (193373/1000000)⟩, ⟨468, true, (41451/125000)⟩, ⟨127, true, (44189/125000)⟩, ⟨17, true, (6661/20000)⟩, ⟨15, true, (84077/200000)⟩, ⟨14, true, (477763/1000000)⟩, ⟨249, true, (362051/500000)⟩, ⟨124, true, (142409/200000)⟩, ⟨37, true, (188411/1000000)⟩, ⟨478, true, (126413/1000000)⟩, ⟨16, true, (16843/125000)⟩, ⟨156, false, (51007/125000)⟩, ⟨469, false, (106979/250000)⟩, ⟨267, false, (142453/500000)⟩, ⟨147, false, (217887/500000)⟩, ⟨378, true, (48791/500000)⟩, ⟨368, true, (55261/500000)⟩, ⟨467, true, (22439/200000)⟩, ⟨246, true, (355579/1000000)⟩, ⟨267, true, (142249/1000000)⟩, ⟨259, true, (485899/1000000)⟩, ⟨239, true, (479051/1000000)⟩, ⟨123, true, (26517/62500)⟩, ⟨59, true, (102979/250000)⟩, ⟨49, true, (3271/6250)⟩, ⟨24, true, (8119/25000)⟩, ⟨69, true, (11239/100000)⟩, ⟨256, true, (186373/1000000)⟩, ⟨146, true, (201499/1000000)⟩, ⟨57, true, (2811/15625)⟩, ⟨369, true, (86521/500000)⟩, ⟨149, true, (25353/250000)⟩, ⟨129, true, (100267/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 31, 32, 33, 34, 36, 39, 40, 42, 46, 47, 50, 52, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 5, [25, 72, 82, 74, 42], ⟨25, true, (110167/500000)⟩⟩, ⟨.polynomial 6, [26, 33, 83, 7, 43], ⟨29, true, (113981/1000000)⟩⟩, ⟨.polynomial 8, [24, 69, 77, 71, 48], ⟨138, true, (2157/15625)⟩⟩, ⟨.polynomial 58, [78, 69, 24, 70, 49], ⟨389, true, (7509/62500)⟩⟩, ⟨.polynomial 59, [82, 10, 28, 77, 57], ⟨479, true, (57457/250000)⟩⟩, ⟨.polynomial 11, [87, 36, 81, 12, 55], ⟨129, true, (25117/250000)⟩⟩, ⟨.polynomial 50, [10, 69, 16, 71, 57], ⟨156, true, (193373/1000000)⟩⟩, ⟨.polynomial 12, [72, 62, 70, 65, 18], ⟨139, true, (34187/200000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (34187/200000)⟩, ⟨156, true, (193373/1000000)⟩, ⟨129, true, (25117/250000)⟩, ⟨479, true, (57457/250000)⟩, ⟨389, true, (7509/62500)⟩, ⟨138, true, (2157/15625)⟩, ⟨29, true, (113981/1000000)⟩, ⟨25, true, (110167/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [26, 63, 78, 36, 20], ⟨126, true, (121071/1000000)⟩⟩, ⟨.polynomial 13, [87, 11, 12, 82, 23], ⟨27, true, (146521/1000000)⟩⟩, ⟨.polynomial 14, [16, 68, 4, 69, 48], ⟨149, true, (1273/12500)⟩⟩, ⟨.polynomial 51, [41, 10, 81, 91, 32, 88, 58], ⟨236, true, (217853/1000000)⟩⟩, ⟨.polynomial 16, [75, 35, 67, 92, 4, 89, 61], ⟨369, true, (174711/1000000)⟩⟩, ⟨.polynomial 52, [67, 93, 28, 90, 29, 42, 61], ⟨367, true, (102751/1000000)⟩⟩, ⟨.polynomial 17, [88, 40, 73, 95, 20, 91, 52], ⟨46, true, (142561/1000000)⟩⟩, ⟨.polynomial 18, [89, 18, 77, 5, 87, 93, 57], ⟨57, true, (181279/1000000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (181279/1000000)⟩, ⟨46, true, (142561/1000000)⟩, ⟨367, true, (102751/1000000)⟩, ⟨369, true, (174711/1000000)⟩, ⟨236, true, (217853/1000000)⟩, ⟨149, true, (1273/12500)⟩, ⟨27, true, (146521/1000000)⟩, ⟨126, true, (121071/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [85, 86, 79, 22, 84, 10, 59], ⟨146, true, (20199/100000)⟩⟩, ⟨.polynomial 22, [35, 9, 87, 86, 23, 80, 61], ⟨469, true, (272391/1000000)⟩⟩, ⟨.polynomial 23, [45, 10, 88, 83, 38, 81, 62], ⟨569, true, (209319/1000000)⟩⟩, ⟨.polynomial 61, [94, 14, 15, 92, 40, 28, 56], ⟨347, true, (4249/40000)⟩⟩, ⟨.polynomial 24, [45, 13, 27, 97, 102, 54, 70], ⟨256, true, (23663/125000)⟩⟩, ⟨.polynomial 26, [10, 40, 15, 38, 27, 77, 63], ⟨679, true, (53109/500000)⟩⟩, ⟨.polynomial 27, [47, 77, 27, 92, 104, 4, 64], ⟨69, true, (114053/1000000)⟩⟩, ⟨.polynomial 29, [13, 101, 96], ⟨24, true, (332521/1000000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (332521/1000000)⟩, ⟨69, true, (114053/1000000)⟩, ⟨679, true, (53109/500000)⟩, ⟨256, true, (23663/125000)⟩, ⟨347, true, (4249/40000)⟩, ⟨569, true, (209319/1000000)⟩, ⟨469, true, (272391/1000000)⟩, ⟨146, true, (20199/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [24, 34, 87], ⟨13, true, (421117/1000000)⟩⟩, ⟨.polynomial 55, [10, 35, 8], ⟨14, true, (95859/200000)⟩⟩, ⟨.polynomial 30, [11, 3, 8], ⟨49, true, (105801/200000)⟩⟩, ⟨.polynomial 56, [104, 37, 20], ⟨15, true, (421117/1000000)⟩⟩, ⟨.polynomial 32, [105, 5, 9], ⟨59, true, (104093/250000)⟩⟩, ⟨.polynomial 62, [17, 20, 92], ⟨123, true, (107981/250000)⟩⟩, ⟨.polynomial 33, [18, 100, 17], ⟨239, true, (121391/250000)⟩⟩, ⟨.polynomial 34, [10, 101, 12], ⟨259, true, (491623/1000000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (491623/1000000)⟩, ⟨239, true, (121391/250000)⟩, ⟨123, true, (107981/250000)⟩, ⟨59, true, (104093/250000)⟩, ⟨15, true, (421117/1000000)⟩, ⟨49, true, (105801/200000)⟩, ⟨14, true, (95859/200000)⟩, ⟨13, true, (421117/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [23, 51, 88], ⟨127, true, (2227/6250)⟩⟩, ⟨.polynomial 63, [98, 96, 44], ⟨356, true, (170979/500000)⟩⟩, ⟨.polynomial 37, [22, 47], ⟨237, true, (7859/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [88, 108, 113, 25, 33, 75], ⟨279, false, (53253/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 109, 114, 26, 10, 43], ⟨147, true, (6859/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [90, 110, 115, 27, 10, 43], ⟨479, true, (57717/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [90, 18, 116, 46, 115, 4, 72], ⟨567, true, (5369/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [90, 102, 49, 39, 11, 104], ⟨156, true, (48369/250000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (48369/250000)⟩, ⟨567, true, (5369/40000)⟩, ⟨479, true, (57717/250000)⟩, ⟨147, true, (6859/31250)⟩, ⟨279, false, (53253/100000)⟩, ⟨237, true, (7859/50000)⟩, ⟨356, true, (170979/500000)⟩, ⟨127, true, (2227/6250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨156, true, (48369/250000)⟩, ⟨567, true, (5369/40000)⟩, ⟨479, true, (57717/250000)⟩, ⟨147, true, (6859/31250)⟩, ⟨279, false, (53253/100000)⟩, ⟨237, true, (7859/50000)⟩, ⟨127, true, (2227/6250)⟩, ⟨259, true, (491623/1000000)⟩, ⟨239, true, (121391/250000)⟩, ⟨123, true, (107981/250000)⟩, ⟨59, true, (104093/250000)⟩, ⟨49, true, (105801/200000)⟩, ⟨13, true, (421117/1000000)⟩, ⟨24, true, (332521/1000000)⟩, ⟨69, true, (114053/1000000)⟩, ⟨679, true, (53109/500000)⟩, ⟨256, true, (23663/125000)⟩, ⟨569, true, (209319/1000000)⟩, ⟨469, true, (272391/1000000)⟩, ⟨57, true, (181279/1000000)⟩, ⟨46, true, (142561/1000000)⟩, ⟨367, true, (102751/1000000)⟩, ⟨369, true, (174711/1000000)⟩, ⟨236, true, (217853/1000000)⟩, ⟨149, true, (1273/12500)⟩, ⟨27, true, (146521/1000000)⟩, ⟨126, true, (121071/1000000)⟩, ⟨129, true, (25117/250000)⟩, ⟨138, true, (2157/15625)⟩, ⟨468, true, (41451/125000)⟩, ⟨17, true, (6661/20000)⟩, ⟨249, true, (362051/500000)⟩, ⟨124, true, (142409/200000)⟩, ⟨16, true, (16843/125000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 37, 41, 43, 46, 47, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [49, 0, 33, 77, 80, 12], ⟨36, true, (48369/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 1, 34, 78, 26, 72, 7], ⟨267, true, (72897/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [49, 19, 16, 79, 15, 76, 33], ⟨246, true, (179347/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [50, 20, 17, 80, 81, 64, 5], ⟨467, true, (112427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [49, 68, 75, 9, 85, 3, 81], ⟨67, true, (105409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [49, 68, 31, 28, 37, 74], ⟨146, true, (202221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 0, 32, 3, 81, 73, 34], ⟨368, true, (22287/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 10, 13, 80, 82, 74, 35], ⟨378, true, (97779/1000000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (97779/1000000)⟩, ⟨368, true, (22287/200000)⟩, ⟨146, true, (202221/1000000)⟩, ⟨67, true, (105409/1000000)⟩, ⟨467, true, (112427/1000000)⟩, ⟨246, true, (179347/500000)⟩, ⟨267, true, (72897/500000)⟩, ⟨36, true, (48369/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [51, 11, 14, 81, 51], ⟨147, false, (17087/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [51, 5, 7, 82, 51], ⟨267, false, (142337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [51, 28, 80, 7, 51], ⟨469, false, (424801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [52, 29, 81, 8, 51, 48, 69], ⟨156, false, (50603/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 27, 82, 10, 94, 42, 88], ⟨16, true, (134921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 14, 34, 77, 80, 73, 42], ⟨478, true, (63311/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 68, 71, 15, 94, 13, 93], ⟨37, true, (188531/1000000)⟩⟩, ⟨.polynomial 38, [11, 71], ⟨124, true, (712277/1000000)⟩⟩]
def state31 : List Endpoint := [⟨124, true, (712277/1000000)⟩, ⟨37, true, (188531/1000000)⟩, ⟨478, true, (63311/500000)⟩, ⟨16, true, (134921/1000000)⟩, ⟨156, false, (50603/125000)⟩, ⟨469, false, (424801/1000000)⟩, ⟨267, false, (142337/500000)⟩, ⟨147, false, (17087/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 39, [12, 31], ⟨249, true, (145099/200000)⟩⟩, ⟨.polynomial 41, [16, 4, 80], ⟨13, true, (421397/1000000)⟩⟩, ⟨.polynomial 57, [38, 5, 12], ⟨14, true, (479703/1000000)⟩⟩, ⟨.polynomial 42, [96, 6, 19], ⟨15, true, (421397/1000000)⟩⟩, ⟨.polynomial 0, [7, 15, 76], ⟨17, true, (33333/100000)⟩⟩, ⟨.polynomial 45, [47, 19, 77], ⟨127, true, (71973/200000)⟩⟩, ⟨.polynomial 46, [18, 8, 76], ⟨468, true, (332049/1000000)⟩⟩, ⟨.polynomial 47, [103, 10, 5, 100, 72], ⟨36, true, (48423/250000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (48423/250000)⟩, ⟨468, true, (332049/1000000)⟩, ⟨127, true, (71973/200000)⟩, ⟨17, true, (33333/100000)⟩, ⟨15, true, (421397/1000000)⟩, ⟨14, true, (479703/1000000)⟩, ⟨13, true, (421397/1000000)⟩, ⟨249, true, (145099/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 5, [37, 96, 106, 98, 67], ⟨25, true, (56223/250000)⟩⟩, ⟨.polynomial 6, [38, 52, 107, 8, 68], ⟨29, true, (115093/1000000)⟩⟩, ⟨.polynomial 8, [35, 93, 101, 95, 72], ⟨138, true, (69563/500000)⟩⟩, ⟨.polynomial 58, [102, 93, 35, 94, 73], ⟨389, true, (60531/500000)⟩⟩, ⟨.polynomial 59, [106, 11, 39, 101, 81], ⟨479, true, (1849/8000)⟩⟩, ⟨.polynomial 11, [111, 53, 105, 13, 79], ⟨129, true, (100549/1000000)⟩⟩, ⟨.polynomial 50, [10, 93, 17, 95, 81], ⟨156, true, (48423/250000)⟩⟩, ⟨.polynomial 64, [15, 94, 57, 100, 75], ⟨146, true, (101127/500000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (101127/500000)⟩, ⟨156, true, (48423/250000)⟩, ⟨129, true, (100549/1000000)⟩, ⟨479, true, (1849/8000)⟩, ⟨389, true, (60531/500000)⟩, ⟨138, true, (69563/500000)⟩, ⟨29, true, (115093/1000000)⟩, ⟨25, true, (56223/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 12, [97, 87, 95, 90, 20], ⟨139, true, (1723/10000)⟩⟩, ⟨.polynomial 60, [30, 88, 103, 1, 22], ⟨126, true, (61403/500000)⟩⟩, ⟨.polynomial 13, [112, 12, 13, 107, 25], ⟨27, true, (30183/200000)⟩⟩, ⟨.polynomial 14, [18, 93, 5, 94, 74], ⟨149, true, (51011/500000)⟩⟩, ⟨.polynomial 51, [58, 11, 106, 116, 44, 113, 83], ⟨236, true, (44107/200000)⟩⟩, ⟨.polynomial 16, [100, 47, 92, 117, 4, 114, 86], ⟨369, true, (175531/1000000)⟩⟩, ⟨.polynomial 52, [92, 118, 30, 115, 31, 57, 86], ⟨367, true, (51567/500000)⟩⟩, ⟨.polynomial 17, [113, 53, 98, 120, 22, 116, 78], ⟨46, true, (143349/1000000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (143349/1000000)⟩, ⟨367, true, (51567/500000)⟩, ⟨369, true, (175531/1000000)⟩, ⟨236, true, (44107/200000)⟩, ⟨149, true, (51011/500000)⟩, ⟨27, true, (30183/200000)⟩, ⟨126, true, (61403/500000)⟩, ⟨139, true, (1723/10000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨46, true, (143349/1000000)⟩, ⟨367, true, (51567/500000)⟩, ⟨369, true, (175531/1000000)⟩, ⟨236, true, (44107/200000)⟩, ⟨149, true, (51011/500000)⟩, ⟨27, true, (30183/200000)⟩, ⟨126, true, (61403/500000)⟩, ⟨139, true, (1723/10000)⟩, ⟨146, true, (101127/500000)⟩, ⟨156, true, (48423/250000)⟩, ⟨129, true, (100549/1000000)⟩, ⟨479, true, (1849/8000)⟩, ⟨389, true, (60531/500000)⟩, ⟨138, true, (69563/500000)⟩, ⟨29, true, (115093/1000000)⟩, ⟨36, true, (48423/250000)⟩, ⟨468, true, (332049/1000000)⟩, ⟨17, true, (33333/100000)⟩, ⟨14, true, (479703/1000000)⟩, ⟨249, true, (145099/200000)⟩, ⟨124, true, (712277/1000000)⟩, ⟨37, true, (188531/1000000)⟩, ⟨478, true, (63311/500000)⟩, ⟨16, true, (134921/1000000)⟩, ⟨156, false, (50603/125000)⟩, ⟨267, false, (142337/500000)⟩, ⟨467, true, (112427/1000000)⟩, ⟨246, true, (179347/500000)⟩, ⟨267, true, (72897/500000)⟩, ⟨259, true, (491623/1000000)⟩, ⟨239, true, (121391/250000)⟩, ⟨24, true, (332521/1000000)⟩, ⟨256, true, (23663/125000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 30, 36, 37, 38, 47, 48, 53, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 18, [73, 17, 61, 5, 71, 77, 42], ⟨57, true, (181987/1000000)⟩⟩, ⟨.polynomial 22, [28, 8, 70, 69, 20, 63, 44], ⟨469, true, (34267/125000)⟩⟩, ⟨.polynomial 23, [34, 9, 71, 66, 31, 64, 45], ⟨569, true, (52819/250000)⟩⟩, ⟨.polynomial 61, [77, 14, 15, 75, 33, 25, 40], ⟨347, true, (21503/200000)⟩⟩, ⟨.polynomial 24, [35, 13, 24, 80, 85, 38, 53], ⟨256, true, (95733/500000)⟩⟩, ⟨.polynomial 26, [9, 33, 15, 31, 24, 60, 47], ⟨679, true, (21369/200000)⟩⟩, ⟨.polynomial 27, [37, 60, 24, 75, 87, 4, 48], ⟨69, true, (115267/1000000)⟩⟩, ⟨.polynomial 29, [12, 84, 79], ⟨24, true, (67383/200000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (67383/200000)⟩, ⟨69, true, (115267/1000000)⟩, ⟨679, true, (21369/200000)⟩, ⟨256, true, (95733/500000)⟩, ⟨347, true, (21503/200000)⟩, ⟨569, true, (52819/250000)⟩, ⟨469, true, (34267/125000)⟩, ⟨57, true, (181987/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [23, 31, 70], ⟨13, true, (421613/1000000)⟩⟩, ⟨.polynomial 55, [9, 32, 17], ⟨14, true, (120131/250000)⟩⟩, ⟨.polynomial 30, [10, 3, 8], ⟨49, true, (33297/62500)⟩⟩, ⟨.polynomial 56, [87, 34, 20], ⟨15, true, (421613/1000000)⟩⟩, ⟨.polynomial 32, [88, 5, 9], ⟨59, true, (419543/1000000)⟩⟩, ⟨.polynomial 62, [16, 19, 75], ⟨123, true, (436341/1000000)⟩⟩, ⟨.polynomial 33, [17, 83, 16], ⟨239, true, (244533/500000)⟩⟩, ⟨.polynomial 65, [42, 84, 13], ⟨249, true, (72583/100000)⟩⟩]
def state36 : List Endpoint := [⟨249, true, (72583/100000)⟩, ⟨239, true, (244533/500000)⟩, ⟨123, true, (436341/1000000)⟩, ⟨59, true, (419543/1000000)⟩, ⟨15, true, (421613/1000000)⟩, ⟨49, true, (33297/62500)⟩, ⟨14, true, (120131/250000)⟩, ⟨13, true, (421613/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [11, 85, 13], ⟨259, true, (247871/500000)⟩⟩, ⟨.polynomial 35, [23, 45, 72], ⟨127, true, (226/625)⟩⟩, ⟨.polynomial 63, [82, 80, 42], ⟨356, true, (34519/100000)⟩⟩, ⟨.polynomial 37, [22, 44], ⟨237, true, (31833/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [72, 92, 97, 25, 34, 60], ⟨279, false, (21293/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 93, 98, 26, 11, 41], ⟨147, true, (219757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [74, 94, 99, 27, 11, 6], ⟨479, true, (231877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [74, 19, 100, 44, 99, 4, 57], ⟨567, true, (8413/62500)⟩⟩]
def state37 : List Endpoint := [⟨567, true, (8413/62500)⟩, ⟨479, true, (231877/1000000)⟩, ⟨147, true, (219757/1000000)⟩, ⟨279, false, (21293/40000)⟩, ⟨237, true, (31833/200000)⟩, ⟨356, true, (34519/100000)⟩, ⟨127, true, (226/625)⟩, ⟨259, true, (247871/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [74, 86, 47, 39, 12, 88], ⟨156, true, (96861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [73, 0, 48, 101, 104, 16], ⟨36, true, (96861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [74, 1, 49, 102, 31, 96, 8], ⟨267, true, (18481/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [73, 24, 20, 103, 19, 100, 11], ⟨246, true, (360503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [74, 25, 21, 104, 105, 88, 5], ⟨467, true, (112569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 92, 99, 9, 109, 3, 105], ⟨67, true, (105439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [73, 92, 36, 33, 50, 98], ⟨146, true, (101857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [74, 93, 37, 34, 102, 95], ⟨156, true, (48697/250000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (48697/250000)⟩, ⟨146, true, (101857/500000)⟩, ⟨67, true, (105439/1000000)⟩, ⟨467, true, (112569/1000000)⟩, ⟨246, true, (360503/1000000)⟩, ⟨267, true, (18481/125000)⟩, ⟨36, true, (96861/500000)⟩, ⟨156, true, (96861/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨156, true, (48697/250000)⟩, ⟨146, true, (101857/500000)⟩, ⟨67, true, (105439/1000000)⟩, ⟨467, true, (112569/1000000)⟩, ⟨246, true, (360503/1000000)⟩, ⟨267, true, (18481/125000)⟩, ⟨36, true, (96861/500000)⟩, ⟨567, true, (8413/62500)⟩, ⟨147, true, (219757/1000000)⟩, ⟨279, false, (21293/40000)⟩, ⟨356, true, (34519/100000)⟩, ⟨127, true, (226/625)⟩, ⟨259, true, (247871/500000)⟩, ⟨239, true, (244533/500000)⟩, ⟨123, true, (436341/1000000)⟩, ⟨59, true, (419543/1000000)⟩, ⟨49, true, (33297/62500)⟩, ⟨24, true, (67383/200000)⟩, ⟨69, true, (115267/1000000)⟩, ⟨679, true, (21369/200000)⟩, ⟨256, true, (95733/500000)⟩, ⟨469, true, (34267/125000)⟩, ⟨57, true, (181987/1000000)⟩, ⟨46, true, (143349/1000000)⟩, ⟨367, true, (51567/500000)⟩, ⟨369, true, (175531/1000000)⟩, ⟨149, true, (51011/500000)⟩, ⟨126, true, (61403/500000)⟩, ⟨129, true, (100549/1000000)⟩, ⟨138, true, (69563/500000)⟩, ⟨468, true, (332049/1000000)⟩, ⟨17, true, (33333/100000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 17, 18, 19, 21, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 38, 42, 45, 48, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 1, 27, 4, 72, 64, 29], ⟨368, true, (111971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 9, 12, 71, 73, 65, 30], ⟨378, true, (48947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [43, 10, 13, 72, 43], ⟨147, false, (84379/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [43, 6, 8, 73, 43], ⟨267, false, (71133/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [43, 25, 71, 8, 43], ⟨469, false, (26437/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [44, 26, 72, 9, 43, 40, 60], ⟨156, false, (402947/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 25, 73, 11, 85, 37, 79], ⟨16, true, (67493/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [39, 14, 31, 68, 71, 64, 37], ⟨478, true, (31671/250000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (31671/250000)⟩, ⟨16, true, (67493/500000)⟩, ⟨156, false, (402947/1000000)⟩, ⟨469, false, (26437/62500)⟩, ⟨267, false, (71133/250000)⟩, ⟨147, false, (84379/200000)⟩, ⟨378, true, (48947/500000)⟩, ⟨368, true, (111971/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 59, 62, 15, 85, 14, 84], ⟨37, true, (94283/500000)⟩⟩, ⟨.polynomial 38, [12, 62], ⟨124, true, (712419/1000000)⟩⟩, ⟨.polynomial 57, [33, 3, 11], ⟨14, true, (482049/1000000)⟩⟩, ⟨.polynomial 0, [4, 13, 64], ⟨17, true, (13337/40000)⟩⟩, ⟨.polynomial 66, [16, 79, 33], ⟨249, true, (727639/1000000)⟩⟩, ⟨.polynomial 45, [40, 18, 66], ⟨127, true, (181827/500000)⟩⟩, ⟨.polynomial 46, [17, 6, 65], ⟨468, true, (332253/1000000)⟩⟩, ⟨.polynomial 6, [32, 43, 94, 2, 56], ⟨29, true, (23171/200000)⟩⟩]
def state40 : List Endpoint := [⟨29, true, (23171/200000)⟩, ⟨468, true, (332253/1000000)⟩, ⟨127, true, (181827/500000)⟩, ⟨249, true, (727639/1000000)⟩, ⟨17, true, (13337/40000)⟩, ⟨14, true, (482049/1000000)⟩, ⟨124, true, (712419/1000000)⟩, ⟨37, true, (94283/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 8, [30, 80, 88, 82, 60], ⟨138, true, (34937/250000)⟩⟩, ⟨.polynomial 58, [89, 80, 30, 81, 61], ⟨389, true, (24311/200000)⟩⟩, ⟨.polynomial 59, [93, 5, 34, 88, 68], ⟨479, true, (23221/100000)⟩⟩, ⟨.polynomial 11, [98, 45, 92, 9, 67], ⟨129, true, (100589/1000000)⟩⟩, ⟨.polynomial 64, [10, 80, 47, 86, 62], ⟨146, true, (101867/500000)⟩⟩, ⟨.polynomial 12, [83, 73, 81, 76, 15], ⟨139, true, (86551/500000)⟩⟩, ⟨.polynomial 67, [26, 47, 89, 87, 17], ⟨236, true, (111019/500000)⟩⟩, ⟨.polynomial 60, [27, 75, 90, 2, 18], ⟨126, true, (62027/500000)⟩⟩]
def state41 : List Endpoint := [⟨126, true, (62027/500000)⟩, ⟨236, true, (111019/500000)⟩, ⟨139, true, (86551/500000)⟩, ⟨146, true, (101867/500000)⟩, ⟨129, true, (100589/1000000)⟩, ⟨479, true, (23221/100000)⟩, ⟨389, true, (24311/200000)⟩, ⟨138, true, (34937/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 13, [99, 10, 12, 94, 21], ⟨27, true, (153659/1000000)⟩⟩, ⟨.polynomial 14, [12, 80, 5, 81, 62], ⟨149, true, (25573/250000)⟩⟩, ⟨.polynomial 16, [86, 41, 78, 103, 4, 100, 73], ⟨369, true, (176091/1000000)⟩⟩, ⟨.polynomial 52, [78, 104, 25, 101, 26, 49, 73], ⟨367, true, (103347/1000000)⟩⟩, ⟨.polynomial 17, [99, 46, 84, 106, 15, 102, 65], ⟨46, true, (2251/15625)⟩⟩, ⟨.polynomial 18, [100, 17, 88, 4, 98, 104, 70], ⟨57, true, (45601/250000)⟩⟩, ⟨.polynomial 19, [107, 97, 40, 14, 104, 43, 67], ⟨36, true, (194661/1000000)⟩⟩, ⟨.polynomial 22, [35, 9, 98, 97, 18, 91, 73], ⟨469, true, (68837/250000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (68837/250000)⟩, ⟨36, true, (194661/1000000)⟩, ⟨57, true, (45601/250000)⟩, ⟨46, true, (2251/15625)⟩, ⟨367, true, (103347/1000000)⟩, ⟨369, true, (176091/1000000)⟩, ⟨149, true, (25573/250000)⟩, ⟨27, true, (153659/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 23, [52, 10, 99, 94, 44, 92, 74], ⟨569, true, (106327/500000)⟩⟩, ⟨.polynomial 61, [105, 14, 15, 103, 46, 25, 69], ⟨347, true, (108223/1000000)⟩⟩, ⟨.polynomial 24, [51, 34, 24, 108, 113, 67, 82], ⟨256, true, (12069/62500)⟩⟩, ⟨.polynomial 26, [9, 40, 15, 38, 22, 88, 76], ⟨679, true, (107379/1000000)⟩⟩, ⟨.polynomial 27, [53, 88, 25, 103, 115, 4, 77], ⟨69, true, (116111/1000000)⟩⟩, ⟨.polynomial 29, [12, 112, 107], ⟨24, true, (339659/1000000)⟩⟩, ⟨.polynomial 55, [9, 31, 17], ⟨14, true, (15087/31250)⟩⟩, ⟨.polynomial 30, [10, 2, 7], ⟨49, true, (535523/1000000)⟩⟩]
def state43 : List Endpoint := [⟨49, true, (535523/1000000)⟩, ⟨14, true, (15087/31250)⟩, ⟨24, true, (339659/1000000)⟩, ⟨69, true, (116111/1000000)⟩, ⟨679, true, (107379/1000000)⟩, ⟨256, true, (12069/62500)⟩, ⟨347, true, (108223/1000000)⟩, ⟨569, true, (106327/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨49, true, (535523/1000000)⟩, ⟨14, true, (15087/31250)⟩, ⟨24, true, (339659/1000000)⟩, ⟨69, true, (116111/1000000)⟩, ⟨679, true, (107379/1000000)⟩, ⟨256, true, (12069/62500)⟩, ⟨347, true, (108223/1000000)⟩, ⟨569, true, (106327/500000)⟩, ⟨469, true, (68837/250000)⟩, ⟨36, true, (194661/1000000)⟩, ⟨57, true, (45601/250000)⟩, ⟨46, true, (2251/15625)⟩, ⟨367, true, (103347/1000000)⟩, ⟨369, true, (176091/1000000)⟩, ⟨149, true, (25573/250000)⟩, ⟨27, true, (153659/1000000)⟩, ⟨126, true, (62027/500000)⟩, ⟨236, true, (111019/500000)⟩, ⟨129, true, (100589/1000000)⟩, ⟨138, true, (34937/250000)⟩, ⟨29, true, (23171/200000)⟩, ⟨468, true, (332253/1000000)⟩, ⟨17, true, (13337/40000)⟩, ⟨124, true, (712419/1000000)⟩, ⟨37, true, (94283/500000)⟩, ⟨16, true, (67493/500000)⟩, ⟨156, false, (402947/1000000)⟩, ⟨267, false, (71133/250000)⟩, ⟨156, true, (48697/250000)⟩, ⟨246, true, (360503/1000000)⟩, ⟨267, true, (18481/125000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 28, 30, 31, 33, 34, 36, 40, 44, 45, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [73, 3, 7], ⟨59, true, (84353/200000)⟩⟩, ⟨.polynomial 62, [18, 17, 60], ⟨123, true, (109773/250000)⟩⟩, ⟨.polynomial 33, [19, 68, 15], ⟨239, true, (491129/1000000)⟩⟩, ⟨.polynomial 65, [32, 69, 11], ⟨249, true, (728851/1000000)⟩⟩, ⟨.polynomial 34, [9, 70, 11], ⟨259, true, (249379/500000)⟩⟩, ⟨.polynomial 35, [21, 35, 57], ⟨127, true, (182451/500000)⟩⟩, ⟨.polynomial 63, [67, 65, 32], ⟨356, true, (347067/1000000)⟩⟩, ⟨.polynomial 37, [24, 34], ⟨237, true, (160281/1000000)⟩⟩]
def state44 : List Endpoint := [⟨237, true, (160281/1000000)⟩, ⟨356, true, (347067/1000000)⟩, ⟨127, true, (182451/500000)⟩, ⟨259, true, (249379/500000)⟩, ⟨249, true, (728851/1000000)⟩, ⟨239, true, (491129/1000000)⟩, ⟨123, true, (109773/250000)⟩, ⟨59, true, (84353/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [57, 77, 82, 23, 28, 46], ⟨279, false, (106437/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [58, 78, 83, 24, 10, 32], ⟨147, true, (1101/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [59, 79, 84, 25, 10, 6], ⟨479, true, (14559/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [59, 17, 85, 35, 84, 4, 43], ⟨567, true, (33707/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [58, 40, 37, 85, 27, 79, 6], ⟨267, true, (4663/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [57, 20, 16, 86, 15, 83, 9], ⟨246, true, (361933/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [58, 21, 17, 87, 88, 71, 3], ⟨467, true, (112719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [57, 75, 82, 7, 92, 24, 88], ⟨67, true, (21111/200000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (21111/200000)⟩, ⟨467, true, (112719/1000000)⟩, ⟨246, true, (361933/1000000)⟩, ⟨267, true, (4663/31250)⟩, ⟨567, true, (33707/250000)⟩, ⟨479, true, (14559/62500)⟩, ⟨147, true, (1101/5000)⟩, ⟨279, false, (106437/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [57, 75, 32, 33, 39, 81], ⟨146, true, (12799/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [58, 76, 33, 34, 85, 78], ⟨156, true, (19603/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 1, 34, 4, 89, 81, 37], ⟨368, true, (112303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 9, 13, 88, 90, 82, 38], ⟨378, true, (2449/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [60, 10, 14, 89, 60], ⟨147, false, (418593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [60, 6, 8, 90, 60], ⟨267, false, (142191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [60, 30, 88, 8, 60], ⟨469, false, (210781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [61, 31, 89, 9, 60, 57, 77], ⟨156, false, (401463/1000000)⟩⟩]
def state46 : List Endpoint := [⟨156, false, (401463/1000000)⟩, ⟨469, false, (210781/500000)⟩, ⟨267, false, (142191/500000)⟩, ⟨147, false, (418593/1000000)⟩, ⟨378, true, (2449/25000)⟩, ⟨368, true, (112303/1000000)⟩, ⟨156, true, (19603/100000)⟩, ⟨146, true, (12799/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 28, 90, 11, 102, 46, 96], ⟨16, true, (67507/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 13, 37, 85, 88, 81, 46], ⟨478, true, (126713/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [59, 76, 79, 14, 102, 35, 101], ⟨37, true, (188701/1000000)⟩⟩, ⟨.polynomial 38, [12, 79], ⟨124, true, (712569/1000000)⟩⟩, ⟨.polynomial 57, [39, 3, 11], ⟨14, true, (241931/500000)⟩⟩, ⟨.polynomial 0, [4, 13, 81], ⟨17, true, (333569/1000000)⟩⟩, ⟨.polynomial 66, [16, 96, 38], ⟨249, true, (730281/1000000)⟩⟩, ⟨.polynomial 45, [47, 18, 83], ⟨127, true, (36627/100000)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (36627/100000)⟩, ⟨249, true, (730281/1000000)⟩, ⟨17, true, (333569/1000000)⟩, ⟨14, true, (241931/500000)⟩, ⟨124, true, (712569/1000000)⟩, ⟨37, true, (188701/1000000)⟩, ⟨478, true, (126713/1000000)⟩, ⟨16, true, (67507/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 46, [17, 6, 82], ⟨468, true, (20777/62500)⟩⟩, ⟨.polynomial 6, [35, 51, 111, 2, 73], ⟨29, true, (58233/500000)⟩⟩, ⟨.polynomial 8, [32, 97, 105, 99, 77], ⟨138, true, (17517/125000)⟩⟩, ⟨.polynomial 58, [106, 97, 32, 98, 78], ⟨389, true, (60923/500000)⟩⟩, ⟨.polynomial 59, [110, 5, 36, 105, 85], ⟨479, true, (233207/1000000)⟩⟩, ⟨.polynomial 11, [115, 51, 109, 9, 84], ⟨129, true, (100641/1000000)⟩⟩, ⟨.polynomial 64, [10, 97, 54, 103, 79], ⟨146, true, (40961/200000)⟩⟩, ⟨.polynomial 12, [100, 90, 98, 93, 15], ⟨139, true, (86871/500000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (86871/500000)⟩, ⟨146, true, (40961/200000)⟩, ⟨129, true, (100641/1000000)⟩, ⟨479, true, (233207/1000000)⟩, ⟨389, true, (60923/500000)⟩, ⟨138, true, (17517/125000)⟩, ⟨29, true, (58233/500000)⟩, ⟨468, true, (20777/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨139, true, (86871/500000)⟩, ⟨146, true, (40961/200000)⟩, ⟨129, true, (100641/1000000)⟩, ⟨479, true, (233207/1000000)⟩, ⟨389, true, (60923/500000)⟩, ⟨138, true, (17517/125000)⟩, ⟨29, true, (58233/500000)⟩, ⟨468, true, (20777/62500)⟩, ⟨127, true, (36627/100000)⟩, ⟨249, true, (730281/1000000)⟩, ⟨17, true, (333569/1000000)⟩, ⟨14, true, (241931/500000)⟩, ⟨124, true, (712569/1000000)⟩, ⟨37, true, (188701/1000000)⟩, ⟨478, true, (126713/1000000)⟩, ⟨16, true, (67507/500000)⟩, ⟨156, false, (401463/1000000)⟩, ⟨469, false, (210781/500000)⟩, ⟨267, false, (142191/500000)⟩, ⟨147, false, (418593/1000000)⟩, ⟨378, true, (2449/25000)⟩, ⟨368, true, (112303/1000000)⟩, ⟨156, true, (19603/100000)⟩, ⟨467, true, (112719/1000000)⟩, ⟨246, true, (361933/1000000)⟩, ⟨267, true, (4663/31250)⟩, ⟨356, true, (347067/1000000)⟩, ⟨259, true, (249379/500000)⟩, ⟨239, true, (491129/1000000)⟩, ⟨59, true, (84353/200000)⟩, ⟨24, true, (339659/1000000)⟩, ⟨69, true, (116111/1000000)⟩, ⟨256, true, (12069/62500)⟩, ⟨57, true, (45601/250000)⟩, ⟨369, true, (176091/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 33, 35, 37, 39, 42, 43, 45, 50, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [24, 34, 70, 68, 17], ⟨236, true, (223867/1000000)⟩⟩, ⟨.polynomial 60, [25, 56, 71, 2, 18], ⟨126, true, (125027/1000000)⟩⟩, ⟨.polynomial 13, [80, 10, 12, 75, 21], ⟨27, true, (31097/200000)⟩⟩, ⟨.polynomial 14, [12, 61, 5, 62, 43], ⟨149, true, (821/8000)⟩⟩, ⟨.polynomial 16, [67, 33, 59, 84, 4, 81, 54], ⟨369, true, (88247/500000)⟩⟩, ⟨.polynomial 52, [59, 85, 25, 82, 26, 38, 54], ⟨367, true, (103477/1000000)⟩⟩, ⟨.polynomial 17, [80, 37, 65, 87, 15, 83, 46], ⟨46, true, (144703/1000000)⟩⟩, ⟨.polynomial 18, [81, 17, 69, 4, 79, 85, 51], ⟨57, true, (182707/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (182707/1000000)⟩, ⟨46, true, (144703/1000000)⟩, ⟨367, true, (103477/1000000)⟩, ⟨369, true, (88247/500000)⟩, ⟨149, true, (821/8000)⟩, ⟨27, true, (31097/200000)⟩, ⟨126, true, (125027/1000000)⟩, ⟨236, true, (223867/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [88, 78, 34, 14, 85, 36, 48], ⟨36, true, (97743/500000)⟩⟩, ⟨.polynomial 22, [33, 9, 79, 78, 18, 72, 54], ⟨469, true, (276447/1000000)⟩⟩, ⟨.polynomial 23, [42, 10, 80, 75, 37, 73, 55], ⟨569, true, (42739/200000)⟩⟩, ⟨.polynomial 61, [86, 14, 15, 84, 39, 25, 50], ⟨347, true, (54337/500000)⟩⟩, ⟨.polynomial 24, [42, 34, 24, 89, 94, 48, 63], ⟨256, true, (194393/1000000)⟩⟩, ⟨.polynomial 26, [9, 38, 15, 36, 22, 69, 57], ⟨679, true, (107899/1000000)⟩⟩, ⟨.polynomial 27, [44, 69, 25, 84, 96, 4, 58], ⟨69, true, (116711/1000000)⟩⟩, ⟨.polynomial 29, [12, 93, 88], ⟨24, true, (68297/200000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (68297/200000)⟩, ⟨69, true, (116711/1000000)⟩, ⟨679, true, (107899/1000000)⟩, ⟨256, true, (194393/1000000)⟩, ⟨347, true, (54337/500000)⟩, ⟨569, true, (42739/200000)⟩, ⟨469, true, (276447/1000000)⟩, ⟨36, true, (97743/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [9, 31, 17], ⟨14, true, (242261/500000)⟩⟩, ⟨.polynomial 30, [10, 2, 7], ⟨49, true, (537861/1000000)⟩⟩, ⟨.polynomial 32, [95, 3, 7], ⟨59, true, (211703/500000)⟩⟩, ⟨.polynomial 62, [18, 17, 82], ⟨123, true, (220947/500000)⟩⟩, ⟨.polynomial 33, [19, 90, 15], ⟨239, true, (493361/1000000)⟩⟩, ⟨.polynomial 65, [45, 91, 11], ⟨249, true, (36569/50000)⟩⟩, ⟨.polynomial 68, [9, 20, 44], ⟨125, true, (10309/20000)⟩⟩, ⟨.polynomial 34, [10, 93, 12], ⟨259, true, (15659/31250)⟩⟩]
def state51 : List Endpoint := [⟨259, true, (15659/31250)⟩, ⟨125, true, (10309/20000)⟩, ⟨249, true, (36569/50000)⟩, ⟨239, true, (493361/1000000)⟩, ⟨123, true, (220947/500000)⟩, ⟨59, true, (211703/500000)⟩, ⟨49, true, (537861/1000000)⟩, ⟨14, true, (242261/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [22, 49, 80], ⟨127, true, (367243/1000000)⟩⟩, ⟨.polynomial 63, [90, 88, 41], ⟨356, true, (348551/1000000)⟩⟩, ⟨.polynomial 37, [25, 44], ⟨237, true, (80817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [80, 100, 105, 24, 33, 69], ⟨279, false, (66509/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [81, 101, 106, 25, 11, 40], ⟨147, true, (55137/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [82, 102, 107, 26, 11, 7], ⟨479, true, (2923/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [82, 18, 108, 43, 107, 4, 66], ⟨567, true, (135009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [81, 53, 46, 108, 28, 102, 6], ⟨267, true, (150203/1000000)⟩⟩]
def state52 : List Endpoint := [⟨267, true, (150203/1000000)⟩, ⟨567, true, (135009/1000000)⟩, ⟨479, true, (2923/12500)⟩, ⟨147, true, (55137/250000)⟩, ⟨279, false, (66509/125000)⟩, ⟨237, true, (80817/500000)⟩, ⟨356, true, (348551/1000000)⟩, ⟨127, true, (367243/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨267, true, (150203/1000000)⟩, ⟨567, true, (135009/1000000)⟩, ⟨479, true, (2923/12500)⟩, ⟨147, true, (55137/250000)⟩, ⟨279, false, (66509/125000)⟩, ⟨237, true, (80817/500000)⟩, ⟨356, true, (348551/1000000)⟩, ⟨127, true, (367243/1000000)⟩, ⟨259, true, (15659/31250)⟩, ⟨125, true, (10309/20000)⟩, ⟨249, true, (36569/50000)⟩, ⟨239, true, (493361/1000000)⟩, ⟨123, true, (220947/500000)⟩, ⟨59, true, (211703/500000)⟩, ⟨49, true, (537861/1000000)⟩, ⟨24, true, (68297/200000)⟩, ⟨69, true, (116711/1000000)⟩, ⟨679, true, (107899/1000000)⟩, ⟨256, true, (194393/1000000)⟩, ⟨569, true, (42739/200000)⟩, ⟨469, true, (276447/1000000)⟩, ⟨36, true, (97743/500000)⟩, ⟨57, true, (182707/1000000)⟩, ⟨46, true, (144703/1000000)⟩, ⟨367, true, (103477/1000000)⟩, ⟨369, true, (88247/500000)⟩, ⟨149, true, (821/8000)⟩, ⟨126, true, (125027/1000000)⟩, ⟨236, true, (223867/1000000)⟩, ⟨129, true, (100641/1000000)⟩, ⟨138, true, (17517/125000)⟩, ⟨468, true, (20777/62500)⟩, ⟨17, true, (333569/1000000)⟩, ⟨124, true, (712569/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 34, 37, 39, 42, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [47, 19, 16, 75, 15, 72, 10], ⟨246, true, (362977/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [48, 20, 17, 76, 77, 61, 3], ⟨467, true, (22569/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [47, 65, 72, 7, 81, 23, 77], ⟨67, true, (105657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [47, 65, 30, 31, 36, 71], ⟨146, true, (25703/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [48, 66, 31, 32, 13, 68], ⟨156, true, (24637/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 1, 32, 4, 78, 71, 35], ⟨368, true, (2813/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 9, 13, 77, 79, 72, 36], ⟨378, true, (98001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [50, 10, 14, 78, 50], ⟨147, false, (104063/250000)⟩⟩]
def state53 : List Endpoint := [⟨147, false, (104063/250000)⟩, ⟨378, true, (98001/1000000)⟩, ⟨368, true, (2813/25000)⟩, ⟨156, true, (24637/125000)⟩, ⟨146, true, (25703/125000)⟩, ⟨67, true, (105657/1000000)⟩, ⟨467, true, (22569/200000)⟩, ⟨246, true, (362977/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [50, 6, 8, 79, 50], ⟨267, false, (8883/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [50, 29, 78, 8, 50], ⟨469, false, (210259/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [51, 30, 79, 9, 50, 47, 67], ⟨156, false, (20019/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 28, 80, 11, 91, 43, 85], ⟨16, true, (16881/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 13, 36, 75, 78, 71, 43], ⟨478, true, (63369/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [49, 66, 69, 14, 91, 34, 90], ⟨37, true, (9441/50000)⟩⟩, ⟨.polynomial 38, [12, 69], ⟨124, true, (142539/200000)⟩⟩, ⟨.polynomial 57, [38, 3, 11], ⟨14, true, (3883/8000)⟩⟩]
def state54 : List Endpoint := [⟨14, true, (3883/8000)⟩, ⟨124, true, (142539/200000)⟩, ⟨37, true, (9441/50000)⟩, ⟨478, true, (63369/500000)⟩, ⟨16, true, (16881/125000)⟩, ⟨156, false, (20019/50000)⟩, ⟨469, false, (210259/500000)⟩, ⟨267, false, (8883/31250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 0, [4, 13, 71], ⟨17, true, (66741/200000)⟩⟩, ⟨.polynomial 66, [16, 86, 37], ⟨249, true, (91553/125000)⟩⟩, ⟨.polynomial 69, [36, 45, 13], ⟨125, true, (129129/250000)⟩⟩, ⟨.polynomial 45, [46, 19, 74], ⟨127, true, (36823/100000)⟩⟩, ⟨.polynomial 46, [18, 7, 73], ⟨468, true, (332583/1000000)⟩⟩, ⟨.polynomial 6, [36, 50, 101, 3, 64], ⟨29, true, (116923/1000000)⟩⟩, ⟨.polynomial 8, [34, 88, 95, 90, 68], ⟨138, true, (140531/1000000)⟩⟩, ⟨.polynomial 58, [96, 88, 34, 89, 69], ⟨389, true, (1527/12500)⟩⟩]
def state55 : List Endpoint := [⟨389, true, (1527/12500)⟩, ⟨138, true, (140531/1000000)⟩, ⟨29, true, (116923/1000000)⟩, ⟨468, true, (332583/1000000)⟩, ⟨127, true, (36823/100000)⟩, ⟨125, true, (129129/250000)⟩, ⟨249, true, (91553/125000)⟩, ⟨17, true, (66741/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [100, 6, 38, 95, 76], ⟨479, true, (234033/1000000)⟩⟩, ⟨.polynomial 11, [105, 51, 99, 10, 75], ⟨129, true, (50349/500000)⟩⟩, ⟨.polynomial 64, [11, 88, 53, 94, 70], ⟨146, true, (102821/500000)⟩⟩, ⟨.polynomial 70, [8, 89, 54, 91, 71], ⟨156, true, (98623/500000)⟩⟩, ⟨.polynomial 12, [92, 82, 90, 85, 17], ⟨139, true, (43553/250000)⟩⟩, ⟨.polynomial 67, [28, 54, 98, 96, 19], ⟨236, true, (28151/125000)⟩⟩, ⟨.polynomial 60, [29, 84, 99, 3, 20], ⟨126, true, (125753/1000000)⟩⟩, ⟨.polynomial 13, [107, 11, 14, 102, 23], ⟨27, true, (156827/1000000)⟩⟩]
def state56 : List Endpoint := [⟨27, true, (156827/1000000)⟩, ⟨126, true, (125753/1000000)⟩, ⟨236, true, (28151/125000)⟩, ⟨139, true, (43553/250000)⟩, ⟨156, true, (98623/500000)⟩, ⟨146, true, (102821/500000)⟩, ⟨129, true, (50349/500000)⟩, ⟨479, true, (234033/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [14, 89, 6, 90, 71], ⟨149, true, (102897/1000000)⟩⟩, ⟨.polynomial 16, [95, 46, 87, 111, 4, 108, 82], ⟨369, true, (176791/1000000)⟩⟩, ⟨.polynomial 52, [87, 112, 27, 109, 28, 56, 82], ⟨367, true, (20713/200000)⟩⟩, ⟨.polynomial 17, [107, 51, 93, 114, 17, 110, 74], ⟨46, true, (14519/100000)⟩⟩, ⟨.polynomial 18, [108, 19, 97, 4, 17, 112, 79], ⟨57, true, (293/1600)⟩⟩, ⟨.polynomial 19, [115, 106, 43, 15, 112, 48, 76], ⟨36, true, (98101/500000)⟩⟩, ⟨.polynomial 22, [37, 9, 107, 106, 20, 100, 82], ⟨469, true, (138641/500000)⟩⟩, ⟨.polynomial 23, [57, 10, 108, 103, 47, 101, 83], ⟨569, true, (107251/500000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (107251/500000)⟩, ⟨469, true, (138641/500000)⟩, ⟨36, true, (98101/500000)⟩, ⟨57, true, (293/1600)⟩, ⟨46, true, (14519/100000)⟩, ⟨367, true, (20713/200000)⟩, ⟨369, true, (176791/1000000)⟩, ⟨149, true, (102897/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨569, true, (107251/500000)⟩, ⟨469, true, (138641/500000)⟩, ⟨36, true, (98101/500000)⟩, ⟨57, true, (293/1600)⟩, ⟨46, true, (14519/100000)⟩, ⟨367, true, (20713/200000)⟩, ⟨369, true, (176791/1000000)⟩, ⟨149, true, (102897/1000000)⟩, ⟨27, true, (156827/1000000)⟩, ⟨126, true, (125753/1000000)⟩, ⟨236, true, (28151/125000)⟩, ⟨156, true, (98623/500000)⟩, ⟨146, true, (102821/500000)⟩, ⟨129, true, (50349/500000)⟩, ⟨479, true, (234033/1000000)⟩, ⟨389, true, (1527/12500)⟩, ⟨138, true, (140531/1000000)⟩, ⟨29, true, (116923/1000000)⟩, ⟨468, true, (332583/1000000)⟩, ⟨249, true, (91553/125000)⟩, ⟨17, true, (66741/200000)⟩, ⟨14, true, (3883/8000)⟩, ⟨124, true, (142539/200000)⟩, ⟨37, true, (9441/50000)⟩, ⟨478, true, (63369/500000)⟩, ⟨16, true, (16881/125000)⟩, ⟨156, false, (20019/50000)⟩, ⟨267, false, (8883/31250)⟩, ⟨467, true, (22569/200000)⟩, ⟨246, true, (362977/1000000)⟩, ⟨267, true, (150203/1000000)⟩, ⟨239, true, (493361/1000000)⟩, ⟨24, true, (68297/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (12301520563169/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 31, 38, 39, 40, 51, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [71, 14, 15, 69, 31, 24, 37], ⟨347, true, (109131/1000000)⟩⟩, ⟨.polynomial 24, [33, 12, 23, 74, 79, 35, 50], ⟨256, true, (39087/200000)⟩⟩, ⟨.polynomial 26, [9, 32, 15, 30, 21, 56, 44], ⟨679, true, (108311/1000000)⟩⟩, ⟨.polynomial 27, [35, 56, 24, 70, 81, 4, 45], ⟨69, true, (58577/500000)⟩⟩, ⟨.polynomial 29, [12, 78, 73], ⟨24, true, (342827/1000000)⟩⟩, ⟨.polynomial 55, [9, 30, 17], ⟨14, true, (12147/25000)⟩⟩, ⟨.polynomial 30, [10, 2, 7], ⟨49, true, (269813/500000)⟩⟩, ⟨.polynomial 32, [80, 3, 7], ⟨59, true, (26541/62500)⟩⟩]
def state58 : List Endpoint := [⟨59, true, (26541/62500)⟩, ⟨49, true, (269813/500000)⟩, ⟨14, true, (12147/25000)⟩, ⟨24, true, (342827/1000000)⟩, ⟨69, true, (58577/500000)⟩, ⟨679, true, (108311/1000000)⟩, ⟨256, true, (39087/200000)⟩, ⟨347, true, (109131/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 33, [18, 75, 14], ⟨239, true, (494999/1000000)⟩⟩, ⟨.polynomial 65, [38, 76, 10], ⟨249, true, (733259/1000000)⟩⟩, ⟨.polynomial 68, [8, 19, 21], ⟨125, true, (259217/500000)⟩⟩, ⟨.polynomial 34, [9, 78, 11], ⟨259, true, (502937/1000000)⟩⟩, ⟨.polynomial 35, [21, 42, 66], ⟨127, true, (92239/250000)⟩⟩, ⟨.polynomial 63, [75, 73, 39], ⟨356, true, (174817/500000)⟩⟩, ⟨.polynomial 37, [24, 41], ⟨237, true, (16263/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [66, 84, 89, 23, 32, 55], ⟨279, false, (132997/250000)⟩⟩]
def state59 : List Endpoint := [⟨279, false, (132997/250000)⟩, ⟨237, true, (16263/100000)⟩, ⟨356, true, (174817/500000)⟩, ⟨127, true, (92239/250000)⟩, ⟨259, true, (502937/1000000)⟩, ⟨125, true, (259217/500000)⟩, ⟨249, true, (733259/1000000)⟩, ⟨239, true, (494999/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [67, 85, 90, 24, 10, 38], ⟨147, true, (220821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [68, 86, 91, 25, 10, 7], ⟨479, true, (14657/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [68, 17, 92, 41, 91, 4, 52], ⟨567, true, (135143/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [67, 30, 44, 92, 27, 87, 6], ⟨267, true, (1887/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [66, 20, 16, 93, 15, 90, 10], ⟨246, true, (181877/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [67, 21, 17, 94, 95, 80, 3], ⟨467, true, (5647/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 83, 90, 7, 99, 24, 95], ⟨67, true, (52873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [66, 83, 32, 33, 45, 89], ⟨146, true, (206253/1000000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (206253/1000000)⟩, ⟨67, true, (52873/500000)⟩, ⟨467, true, (5647/50000)⟩, ⟨246, true, (181877/500000)⟩, ⟨267, true, (1887/12500)⟩, ⟨567, true, (135143/1000000)⟩, ⟨479, true, (14657/62500)⟩, ⟨147, true, (220821/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [67, 84, 33, 34, 13, 86], ⟨156, true, (198239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 1, 34, 4, 96, 89, 41], ⟨368, true, (4509/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 9, 13, 95, 97, 90, 42], ⟨378, true, (98043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [69, 10, 14, 96, 69], ⟨147, false, (414539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [69, 6, 8, 97, 69], ⟨267, false, (284161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [69, 30, 96, 8, 69], ⟨469, false, (419741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [70, 31, 97, 9, 69, 66, 86], ⟨156, false, (199787/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 28, 98, 11, 109, 51, 103], ⟨16, true, (135079/1000000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (135079/1000000)⟩, ⟨156, false, (199787/500000)⟩, ⟨469, false, (419741/1000000)⟩, ⟨267, false, (284161/1000000)⟩, ⟨147, false, (414539/1000000)⟩, ⟨378, true, (98043/1000000)⟩, ⟨368, true, (4509/40000)⟩, ⟨156, true, (198239/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨16, true, (135079/1000000)⟩, ⟨156, false, (199787/500000)⟩, ⟨469, false, (419741/1000000)⟩, ⟨267, false, (284161/1000000)⟩, ⟨147, false, (414539/1000000)⟩, ⟨378, true, (98043/1000000)⟩, ⟨368, true, (4509/40000)⟩, ⟨156, true, (198239/1000000)⟩, ⟨146, true, (206253/1000000)⟩, ⟨67, true, (52873/500000)⟩, ⟨467, true, (5647/50000)⟩, ⟨246, true, (181877/500000)⟩, ⟨267, true, (1887/12500)⟩, ⟨567, true, (135143/1000000)⟩, ⟨356, true, (174817/500000)⟩, ⟨259, true, (502937/1000000)⟩, ⟨239, true, (494999/1000000)⟩, ⟨59, true, (26541/62500)⟩, ⟨49, true, (269813/500000)⟩, ⟨24, true, (342827/1000000)⟩, ⟨69, true, (58577/500000)⟩, ⟨256, true, (39087/200000)⟩, ⟨469, true, (138641/500000)⟩, ⟨36, true, (98101/500000)⟩, ⟨57, true, (293/1600)⟩, ⟨46, true, (14519/100000)⟩, ⟨367, true, (20713/200000)⟩, ⟨369, true, (176791/1000000)⟩, ⟨149, true, (102897/1000000)⟩, ⟨126, true, (125753/1000000)⟩, ⟨129, true, (50349/500000)⟩, ⟨468, true, (332583/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (93766854231943/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 20, 23, 24, 25, 27, 28, 30, 33, 34, 35, 36, 37, 38, 39, 41, 45, 50, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 13, 26, 59, 62, 56, 31], ⟨478, true, (126759/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [35, 51, 54, 14, 75, 24, 74], ⟨37, true, (94461/500000)⟩⟩, ⟨.polynomial 38, [12, 54], ⟨124, true, (71279/100000)⟩⟩, ⟨.polynomial 57, [28, 3, 11], ⟨14, true, (243261/500000)⟩⟩, ⟨.polynomial 0, [4, 13, 56], ⟨17, true, (13353/40000)⟩⟩, ⟨.polynomial 66, [16, 70, 27], ⟨249, true, (183509/250000)⟩⟩, ⟨.polynomial 69, [27, 35, 13], ⟨125, true, (519427/1000000)⟩⟩, ⟨.polynomial 45, [36, 19, 59], ⟨127, true, (369713/1000000)⟩⟩]
def state62 : List Endpoint := [⟨127, true, (369713/1000000)⟩, ⟨125, true, (519427/1000000)⟩, ⟨249, true, (183509/250000)⟩, ⟨17, true, (13353/40000)⟩, ⟨14, true, (243261/500000)⟩, ⟨124, true, (71279/100000)⟩, ⟨37, true, (94461/500000)⟩, ⟨478, true, (126759/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [18, 7, 58], ⟨468, true, (332699/1000000)⟩⟩, ⟨.polynomial 6, [28, 39, 85, 3, 49], ⟨29, true, (117271/1000000)⟩⟩, ⟨.polynomial 58, [79, 71, 26, 72, 53], ⟨389, true, (122391/1000000)⟩⟩, ⟨.polynomial 59, [83, 5, 29, 78, 60], ⟨479, true, (46931/200000)⟩⟩, ⟨.polynomial 11, [88, 40, 82, 9, 59], ⟨129, true, (100743/1000000)⟩⟩, ⟨.polynomial 64, [10, 71, 42, 77, 54], ⟨146, true, (103133/500000)⟩⟩, ⟨.polynomial 70, [7, 72, 43, 74, 55], ⟨156, true, (198379/1000000)⟩⟩, ⟨.polynomial 12, [75, 66, 73, 69, 16], ⟨139, true, (43641/250000)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (43641/250000)⟩, ⟨156, true, (198379/1000000)⟩, ⟨146, true, (103133/500000)⟩, ⟨129, true, (100743/1000000)⟩, ⟨479, true, (46931/200000)⟩, ⟨389, true, (122391/1000000)⟩, ⟨29, true, (117271/1000000)⟩, ⟨468, true, (332699/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [27, 43, 81, 79, 18], ⟨236, true, (226209/1000000)⟩⟩, ⟨.polynomial 60, [28, 68, 82, 3, 19], ⟨126, true, (15787/125000)⟩⟩, ⟨.polynomial 13, [90, 10, 13, 85, 22], ⟨27, true, (31567/200000)⟩⟩, ⟨.polynomial 14, [13, 73, 6, 74, 56], ⟨149, true, (103101/1000000)⟩⟩, ⟨.polynomial 16, [78, 37, 71, 94, 4, 91, 66], ⟨369, true, (177017/1000000)⟩⟩, ⟨.polynomial 52, [71, 95, 26, 92, 27, 45, 66], ⟨367, true, (51833/500000)⟩⟩, ⟨.polynomial 17, [90, 42, 77, 97, 16, 93, 59], ⟨46, true, (145553/1000000)⟩⟩, ⟨.polynomial 19, [97, 88, 37, 13, 94, 39, 60], ⟨36, true, (39347/200000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (39347/200000)⟩, ⟨46, true, (145553/1000000)⟩, ⟨367, true, (51833/500000)⟩, ⟨369, true, (177017/1000000)⟩, ⟨149, true, (103101/1000000)⟩, ⟨27, true, (31567/200000)⟩, ⟨126, true, (15787/125000)⟩, ⟨236, true, (226209/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 22, [35, 8, 89, 88, 18, 82, 65], ⟨469, true, (69477/250000)⟩⟩, ⟨.polynomial 23, [46, 9, 90, 85, 40, 83, 66], ⟨569, true, (215141/1000000)⟩⟩, ⟨.polynomial 61, [95, 14, 15, 93, 42, 25, 62], ⟨347, true, (109471/1000000)⟩⟩, ⟨.polynomial 24, [46, 12, 24, 98, 103, 60, 74], ⟨256, true, (98157/500000)⟩⟩, ⟨.polynomial 26, [8, 40, 15, 38, 22, 80, 68], ⟨679, true, (54311/500000)⟩⟩, ⟨.polynomial 27, [48, 80, 25, 94, 105, 4, 69], ⟨69, true, (23497/200000)⟩⟩, ⟨.polynomial 29, [11, 102, 97], ⟨24, true, (68767/200000)⟩⟩, ⟨.polynomial 55, [8, 31, 17], ⟨14, true, (243449/500000)⟩⟩]
def state65 : List Endpoint := [⟨14, true, (243449/500000)⟩, ⟨24, true, (68767/200000)⟩, ⟨69, true, (23497/200000)⟩, ⟨679, true, (54311/500000)⟩, ⟨256, true, (98157/500000)⟩, ⟨347, true, (109471/1000000)⟩, ⟨569, true, (215141/1000000)⟩, ⟨469, true, (69477/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨14, true, (243449/500000)⟩, ⟨24, true, (68767/200000)⟩, ⟨69, true, (23497/200000)⟩, ⟨679, true, (54311/500000)⟩, ⟨256, true, (98157/500000)⟩, ⟨347, true, (109471/1000000)⟩, ⟨569, true, (215141/1000000)⟩, ⟨469, true, (69477/250000)⟩, ⟨36, true, (39347/200000)⟩, ⟨46, true, (145553/1000000)⟩, ⟨367, true, (51833/500000)⟩, ⟨369, true, (177017/1000000)⟩, ⟨149, true, (103101/1000000)⟩, ⟨27, true, (31567/200000)⟩, ⟨126, true, (15787/125000)⟩, ⟨236, true, (226209/1000000)⟩, ⟨156, true, (198379/1000000)⟩, ⟨29, true, (117271/1000000)⟩, ⟨468, true, (332699/1000000)⟩, ⟨17, true, (13353/40000)⟩, ⟨124, true, (71279/100000)⟩, ⟨37, true, (94461/500000)⟩, ⟨16, true, (135079/1000000)⟩, ⟨156, false, (199787/500000)⟩, ⟨267, false, (284161/1000000)⟩, ⟨246, true, (181877/500000)⟩, ⟨267, true, (1887/12500)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨145, false, (111592239/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25719263593/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 22, 23, 27, 29, 30, 32, 33, 35, 43, 44, 64, 65, 67, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 30, [9, 2, 7], ⟨49, true, (270473/500000)⟩⟩, ⟨.polynomial 32, [61, 3, 7], ⟨59, true, (212813/500000)⟩⟩, ⟨.polynomial 65, [27, 56, 9], ⟨249, true, (367331/500000)⟩⟩, ⟨.polynomial 34, [7, 57, 9], ⟨259, true, (100891/200000)⟩⟩, ⟨.polynomial 35, [18, 30, 47], ⟨127, true, (23141/62500)⟩⟩, ⟨.polynomial 63, [55, 53, 28], ⟨356, true, (8761/25000)⟩⟩, ⟨.polynomial 37, [21, 30], ⟨237, true, (81687/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [47, 63, 68, 20, 24, 39], ⟨279, false, (132981/250000)⟩⟩]
def state66 : List Endpoint := [⟨279, false, (132981/250000)⟩, ⟨237, true, (81687/500000)⟩, ⟨356, true, (8761/25000)⟩, ⟨127, true, (23141/62500)⟩, ⟨259, true, (100891/200000)⟩, ⟨249, true, (367331/500000)⟩, ⟨59, true, (212813/500000)⟩, ⟨49, true, (270473/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [48, 64, 69, 21, 8, 28], ⟨147, true, (110513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [49, 65, 70, 22, 8, 6], ⟨479, true, (117507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [49, 15, 71, 31, 70, 4, 38], ⟨567, true, (135243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 27, 33, 71, 24, 66, 6], ⟨267, true, (37889/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [48, 18, 14, 72, 13, 69, 9], ⟨246, true, (182171/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [49, 19, 15, 73, 74, 60, 3], ⟨467, true, (113011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [49, 63, 69, 7, 77, 22, 74], ⟨67, true, (26453/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [49, 63, 29, 30, 35, 68], ⟨146, true, (206723/1000000)⟩⟩]
def state67 : List Endpoint := [⟨146, true, (206723/1000000)⟩, ⟨67, true, (26453/250000)⟩, ⟨467, true, (113011/1000000)⟩, ⟨246, true, (182171/500000)⟩, ⟨267, true, (37889/250000)⟩, ⟨567, true, (135243/1000000)⟩, ⟨479, true, (117507/500000)⟩, ⟨147, true, (110513/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [49, 7, 11, 72, 49], ⟨147, false, (413239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 24, 71, 4, 49], ⟨469, false, (419153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [50, 25, 72, 5, 49, 47, 62], ⟨156, false, (99741/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [11, 22, 73, 7, 83, 38, 78], ⟨16, true, (27021/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 9, 30, 69, 71, 66, 38], ⟨478, true, (15847/125000)⟩⟩, ⟨.polynomial 38, [7, 64], ⟨124, true, (712861/1000000)⟩⟩, ⟨.polynomial 57, [31, 2, 6], ⟨14, true, (487381/1000000)⟩⟩, ⟨.polynomial 0, [3, 8, 66], ⟨17, true, (333917/1000000)⟩⟩]
def state68 : List Endpoint := [⟨17, true, (333917/1000000)⟩, ⟨14, true, (487381/1000000)⟩, ⟨124, true, (712861/1000000)⟩, ⟨478, true, (15847/125000)⟩, ⟨16, true, (27021/200000)⟩, ⟨156, false, (99741/250000)⟩, ⟨469, false, (419153/1000000)⟩, ⟨147, false, (413239/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨17, true, (333917/1000000)⟩, ⟨14, true, (487381/1000000)⟩, ⟨124, true, (712861/1000000)⟩, ⟨478, true, (15847/125000)⟩, ⟨156, false, (99741/250000)⟩, ⟨469, false, (419153/1000000)⟩, ⟨147, false, (413239/1000000)⟩, ⟨467, true, (113011/1000000)⟩, ⟨246, true, (182171/500000)⟩, ⟨267, true, (37889/250000)⟩, ⟨259, true, (100891/200000)⟩, ⟨59, true, (212813/500000)⟩, ⟨24, true, (68767/200000)⟩, ⟨69, true, (23497/200000)⟩, ⟨256, true, (98157/500000)⟩, ⟨469, true, (69477/250000)⟩, ⟨369, true, (177017/1000000)⟩, ⟨149, true, (103101/1000000)⟩, ⟨126, true, (15787/125000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (329473671477/1000000000000)⟩, ⟨134, true, (139407761/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 5, 6, 7, 10, 11, 12, 20, 22, 25, 26, 28, 31, 35, 36, 38, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 66, [8, 38, 15], ⟨249, true, (2941/4000)⟩⟩, ⟨.polynomial 45, [19, 10, 29], ⟨127, true, (92713/250000)⟩⟩, ⟨.polynomial 46, [9, 5, 28], ⟨468, true, (332787/1000000)⟩⟩, ⟨.polynomial 11, [50, 20, 45, 5, 27], ⟨129, true, (100777/1000000)⟩⟩, ⟨.polynomial 64, [6, 36, 22, 41, 25], ⟨146, true, (206733/1000000)⟩⟩, ⟨.polynomial 12, [39, 32, 37, 34, 9], ⟨139, true, (174831/1000000)⟩⟩, ⟨.polynomial 67, [14, 22, 44, 42, 11], ⟨236, true, (226971/1000000)⟩⟩, ⟨.polynomial 60, [15, 34, 45, 2, 12], ⟨126, true, (126707/1000000)⟩⟩]
def state69 : List Endpoint := [⟨126, true, (126707/1000000)⟩, ⟨236, true, (226971/1000000)⟩, ⟨139, true, (174831/1000000)⟩, ⟨146, true, (206733/1000000)⟩, ⟨129, true, (100777/1000000)⟩, ⟨468, true, (332787/1000000)⟩, ⟨127, true, (92713/250000)⟩, ⟨249, true, (2941/4000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 13, [52, 6, 8, 47, 14], ⟨27, true, (158609/1000000)⟩⟩, ⟨.polynomial 14, [8, 38, 5, 39, 28], ⟨149, true, (20651/200000)⟩⟩, ⟨.polynomial 16, [42, 21, 37, 55, 4, 53, 33], ⟨369, true, (177191/1000000)⟩⟩, ⟨.polynomial 17, [51, 24, 41, 57, 10, 54, 30], ⟨46, true, (72913/500000)⟩⟩, ⟨.polynomial 22, [20, 6, 50, 49, 11, 44, 33], ⟨469, true, (139191/500000)⟩⟩, ⟨.polynomial 23, [27, 7, 51, 47, 23, 45, 34], ⟨569, true, (215667/1000000)⟩⟩, ⟨.polynomial 26, [4, 23, 10, 21, 13, 42, 34], ⟨679, true, (108861/1000000)⟩⟩, ⟨.polynomial 27, [27, 42, 16, 53, 62, 2, 35], ⟨69, true, (117733/1000000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (117733/1000000)⟩, ⟨679, true, (108861/1000000)⟩, ⟨569, true, (215667/1000000)⟩, ⟨469, true, (139191/500000)⟩, ⟨46, true, (72913/500000)⟩, ⟨369, true, (177191/1000000)⟩, ⟨149, true, (20651/200000)⟩, ⟨27, true, (158609/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨69, true, (117733/1000000)⟩, ⟨679, true, (108861/1000000)⟩, ⟨569, true, (215667/1000000)⟩, ⟨469, true, (139191/500000)⟩, ⟨46, true, (72913/500000)⟩, ⟨369, true, (177191/1000000)⟩, ⟨27, true, (158609/1000000)⟩, ⟨126, true, (126707/1000000)⟩, ⟨236, true, (226971/1000000)⟩, ⟨468, true, (332787/1000000)⟩, ⟨246, true, (182171/500000)⟩, ⟨267, true, (37889/250000)⟩, ⟨59, false, (41580/63001)⟩, ⟨24, false, (63350511353613/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 24, 25, 38, 41, 42, 45, 47, 48, 49, 51, 54, 55, 57, 59, 60] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 29, [6, 24, 21], ⟨24, true, (344609/1000000)⟩⟩, ⟨.polynomial 30, [5, 1, 4], ⟨49, true, (541941/1000000)⟩⟩, ⟨.polynomial 62, [10, 9, 19], ⟨123, true, (223339/500000)⟩⟩, ⟨.polynomial 33, [11, 23, 8], ⟨239, true, (248581/500000)⟩⟩, ⟨.polynomial 65, [14, 24, 7], ⟨249, true, (183931/250000)⟩⟩, ⟨.polynomial 71, [16, 25, 6], ⟨279, true, (353417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [19, 27, 30, 12, 4, 1], ⟨479, true, (235393/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [19, 9, 7, 30, 31, 23, 0], ⟨467, true, (14133/125000)⟩⟩]
def state71 : List Endpoint := [⟨467, true, (14133/125000)⟩, ⟨479, true, (235393/1000000)⟩, ⟨279, true, (353417/1000000)⟩, ⟨249, true, (183931/250000)⟩, ⟨239, true, (248581/500000)⟩, ⟨123, true, (223339/500000)⟩, ⟨49, true, (541941/1000000)⟩, ⟨24, true, (344609/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-344609/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-248581/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-223339/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-332787/1000000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-14133/125000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-353417/1000000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, true, (344609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((344609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (248581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((248581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (223339/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((223339/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (332787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((332787/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (14133/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((14133/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (353417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((353417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((6273/50000),(261287/1000000)), ((33721/250000),(73341/200000)), ((665471/1000000),(876153/1000000)), ((137783/250000),(876153/1000000)), ((665471/1000000),(876153/1000000)), ((739221/1000000),(13694/15625)), ((55419/250000),(80373/250000)), ((448813/1000000),(68957/125000)), ((481081/1000000),(783279/1000000)), ((299493/1000000),(160411/250000)), ((818967/1000000),1), ((6273/50000),(112619/250000)), ((61921/500000),(85863/250000)), ((35161/40000),1)]

def box0 : Box := [((31/251),(266629/1000000)), ((15983/125000),(91719/250000)), ((328507/500000),(438187/500000)), ((547419/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((115879/250000),(156699/200000)), ((294981/1000000),(10179/15625)), ((81173/100000),1), ((62113/500000),(463999/1000000)), ((31/251),(365079/1000000)), ((175409/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(15983/125000)⟩, ⟨1,11,true,(62113/500000)⟩, ⟨2,1,false,(379333/1000000)⟩, ⟨3,1,false,(91719/250000)⟩, ⟨4,2,false,(438187/500000)⟩, ⟨4,10,true,(81173/100000)⟩, ⟨5,13,true,(175409/200000)⟩, ⟨6,3,true,(547419/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(266571/1000000)), ((15983/125000),(91719/250000)), ((328507/500000),(438187/500000)), ((547419/1000000),(220/251)), ((657081/1000000),(220/251)), ((733423/1000000),(220/251)), ((43301/200000),(40527/125000)), ((89223/200000),(553841/1000000)), ((115879/250000),(156699/200000)), ((147869/500000),(160757/250000)), ((81173/100000),1), ((62113/500000),(112937/250000)), ((31/251),(365079/1000000)), ((175409/200000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(112937/250000)⟩, ⟨7,5,true,(733423/1000000)⟩, ⟨7,6,false,(40527/125000)⟩, ⟨7,7,false,(553841/1000000)⟩, ⟨8,9,true,(147869/500000)⟩, ⟨9,9,false,(160757/250000)⟩, ⟨10,0,false,(266571/1000000)⟩, ⟨10,4,true,(657081/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62123/500000),(266571/1000000)), ((15983/125000),(91719/250000)), ((657081/1000000),(438187/500000)), ((547419/1000000),(220/251)), ((657081/1000000),(438187/500000)), ((733423/1000000),(220/251)), ((4369/20000),(40527/125000)), ((89223/200000),(553841/1000000)), ((239239/500000),(195863/250000)), ((147869/500000),(160757/250000)), ((81173/100000),1), ((62123/500000),(112937/250000)), ((31/251),(22471/62500)), ((175409/200000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(4369/20000)⟩, ⟨11,12,false,(22471/62500)⟩, ⟨12,8,false,(195863/250000)⟩, ⟨13,8,true,(239239/500000)⟩, ⟨14,2,true,(657081/1000000)⟩, ⟨14,4,false,(438187/500000)⟩, ⟨15,0,true,(62123/500000)⟩, ⟨16,11,true,(62123/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62123/500000),(266571/1000000)), ((31993/250000),(366743/1000000)), ((657081/1000000),(219087/250000)), ((547419/1000000),(438187/500000)), ((657081/1000000),(438187/500000)), ((733423/1000000),(876473/1000000)), ((4369/20000),(40527/125000)), ((89223/200000),(553841/1000000)), ((239239/500000),(195863/250000)), ((147869/500000),(160757/250000)), ((81173/100000),1), ((15533/125000),(112937/250000)), ((7727/62500),(22471/62500)), ((175409/200000),1)]
def cutGroup3 : List Cut := [⟨17,3,false,(876473/1000000)⟩, ⟨18,5,false,(876473/1000000)⟩, ⟨19,12,true,(7727/62500)⟩, ⟨20,3,false,(438187/500000)⟩, ⟨0,1,true,(31993/250000)⟩, ⟨1,11,true,(15533/125000)⟩, ⟨3,1,false,(366743/1000000)⟩, ⟨4,2,false,(219087/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62123/500000),(266571/1000000)), ((31993/250000),(366743/1000000)), ((661019/1000000),(219087/250000)), ((548871/1000000),(438187/500000)), ((657081/1000000),(438187/500000)), ((735603/1000000),(219113/250000)), ((4369/20000),(324177/1000000)), ((89223/200000),(553841/1000000)), ((239239/500000),(195863/250000)), ((147869/500000),(160757/250000)), ((811823/1000000),1), ((15533/125000),(450571/1000000)), ((7727/62500),(22471/62500)), ((219287/250000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(811823/1000000)⟩, ⟨5,5,false,(219113/250000)⟩, ⟨5,13,true,(219287/250000)⟩, ⟨6,3,true,(548871/1000000)⟩, ⟨6,11,false,(450571/1000000)⟩, ⟨7,2,true,(661019/1000000)⟩, ⟨7,5,true,(735603/1000000)⟩, ⟨7,6,false,(324177/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62123/500000),(261703/1000000)), ((31993/250000),(366743/1000000)), ((661019/1000000),(219087/250000)), ((548871/1000000),(438187/500000)), ((664881/1000000),(438187/500000)), ((735603/1000000),(219113/250000)), ((13661/62500),(321717/1000000)), ((22433/50000),(275927/500000)), ((239239/500000),(195863/250000)), ((296383/1000000),(10028/15625)), ((811823/1000000),1), ((15533/125000),(450571/1000000)), ((7727/62500),(22471/62500)), ((219287/250000),1)]
def cutGroup5 : List Cut := [⟨7,7,false,(275927/500000)⟩, ⟨8,9,true,(296383/1000000)⟩, ⟨9,9,false,(10028/15625)⟩, ⟨10,0,false,(261703/1000000)⟩, ⟨10,4,true,(664881/1000000)⟩, ⟨10,6,false,(321717/1000000)⟩, ⟨10,7,true,(22433/50000)⟩, ⟨11,6,true,(13661/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124269/1000000),(261703/1000000)), ((33721/250000),(366743/1000000)), ((664881/1000000),(219087/250000)), ((548871/1000000),(219087/250000)), ((664881/1000000),(219087/250000)), ((735603/1000000),(219113/250000)), ((13661/62500),(321717/1000000)), ((22433/50000),(275927/500000)), ((478603/1000000),(156673/200000)), ((296383/1000000),(10028/15625)), ((811823/1000000),1), ((15533/125000),(450571/1000000)), ((7727/62500),(352519/1000000)), ((219287/250000),1)]
def cutGroup6 : List Cut := [⟨11,12,false,(352519/1000000)⟩, ⟨12,8,false,(156673/200000)⟩, ⟨13,8,true,(478603/1000000)⟩, ⟨14,2,true,(664881/1000000)⟩, ⟨14,4,false,(219087/250000)⟩, ⟨15,0,true,(124269/1000000)⟩, ⟨20,3,false,(219087/250000)⟩, ⟨0,1,true,(33721/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124269/1000000),(261703/1000000)), ((33721/250000),(73341/200000)), ((665209/1000000),(876153/1000000)), ((137783/250000),(219087/250000)), ((664881/1000000),(219087/250000)), ((735603/1000000),(219113/250000)), ((13661/62500),(321717/1000000)), ((22433/50000),(275927/500000)), ((478603/1000000),(156673/200000)), ((296383/1000000),(10028/15625)), ((818967/1000000),1), ((125427/1000000),(112619/250000)), ((7727/62500),(352519/1000000)), ((35161/40000),1)]
def cutGroup7 : List Cut := [⟨1,11,true,(125427/1000000)⟩, ⟨3,1,false,(73341/200000)⟩, ⟨4,2,false,(876153/1000000)⟩, ⟨4,10,true,(818967/1000000)⟩, ⟨5,13,true,(35161/40000)⟩, ⟨6,3,true,(137783/250000)⟩, ⟨6,11,false,(112619/250000)⟩, ⟨7,2,true,(665209/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124269/1000000),(261287/1000000)), ((33721/250000),(73341/200000)), ((665209/1000000),(876153/1000000)), ((137783/250000),(219087/250000)), ((665471/1000000),(219087/250000)), ((739221/1000000),(219113/250000)), ((13661/62500),(80373/250000)), ((22433/50000),(68957/125000)), ((478603/1000000),(156673/200000)), ((299493/1000000),(160411/250000)), ((818967/1000000),1), ((125427/1000000),(112619/250000)), ((7727/62500),(352519/1000000)), ((35161/40000),1)]
def cutGroup8 : List Cut := [⟨7,5,true,(739221/1000000)⟩, ⟨7,6,false,(321537/1000000)⟩, ⟨7,7,false,(68957/125000)⟩, ⟨8,9,true,(299493/1000000)⟩, ⟨9,9,false,(160411/250000)⟩, ⟨10,0,false,(261287/1000000)⟩, ⟨10,4,true,(665471/1000000)⟩, ⟨10,6,false,(80373/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((6273/50000),(261287/1000000)), ((33721/250000),(73341/200000)), ((665471/1000000),(876153/1000000)), ((137783/250000),(219087/250000)), ((665471/1000000),(876153/1000000)), ((739221/1000000),(219113/250000)), ((55419/250000),(80373/250000)), ((448813/1000000),(68957/125000)), ((481081/1000000),(783279/1000000)), ((299493/1000000),(160411/250000)), ((818967/1000000),1), ((125427/1000000),(112619/250000)), ((7727/62500),(85863/250000)), ((35161/40000),1)]
def cutGroup9 : List Cut := [⟨10,7,true,(448813/1000000)⟩, ⟨11,6,true,(55419/250000)⟩, ⟨11,12,false,(85863/250000)⟩, ⟨12,8,false,(783279/1000000)⟩, ⟨13,8,true,(481081/1000000)⟩, ⟨14,2,true,(665471/1000000)⟩, ⟨14,4,false,(876153/1000000)⟩, ⟨15,0,true,(6273/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨16,11,true,(6273/50000)⟩, ⟨18,5,false,(13694/15625)⟩, ⟨19,12,true,(61921/500000)⟩, ⟨20,3,false,(876153/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  exact coordinate_bounds p hbox hs hstate71


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmpp
