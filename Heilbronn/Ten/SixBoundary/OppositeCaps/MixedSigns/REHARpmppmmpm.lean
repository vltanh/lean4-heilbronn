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

/-! The scalar contradiction of the HA/RE route Rpmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmpm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨168, false, (7615131749/15750250000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (7615131749/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((7615131749/15750250000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 5 2 3 1 6
def clause : Clause := [[(1,[123, 456]), (-1,[136, 245]), (-1,[126, 345]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (-1,[124, 56]), (1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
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
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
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
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (8,4,5,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,0,4,6,9⟩
def clause : Clause := [[(-1,[24, 269]), (1,[26, 249]), (-1,[29, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,2,3,4,6⟩
def clause : Clause := [[(1,[239, 469]), (-1,[249, 369]), (-1,[269, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(-1,[239, 479]), (-1,[249, 379]), (1,[279, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,2,3,5,7⟩
def clause : Clause := [[(-1,[239, 579]), (-1,[259, 379]), (1,[279, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(1,[249, 579]), (-1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,3,4,1,6⟩
def clause : Clause := [[(-1,[349, 169]), (1,[139, 469]), (-1,[369, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (-1,[579, 234]), (1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (-1,[467, 239]), (1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 2 3 4 9
def clause : Clause := [[(-1,[234, 169]), (-1,[349, 126]), (-1,[249, 136]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 56, 54], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [52, 44, 50, 47, 6], ⟨234, true, (108161/1000000)⟩⟩, ⟨.polynomial 2, [48, 40, 47, 41, 10], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [63, 34, 62, 37, 7], ⟨37, true, (16067/100000)⟩⟩, ⟨.polynomial 4, [2, 36, 55, 41, 7], ⟨235, true, (154171/1000000)⟩⟩, ⟨.polynomial 5, [63, 47, 62, 49, 23], ⟨479, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [68, 32, 59, 52, 21], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 7, [48, 37, 4, 39, 19], ⟨156, true, (33153/250000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (33153/250000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (131143/1000000)⟩, ⟨235, true, (154171/1000000)⟩, ⟨37, true, (16067/100000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108161/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 29, 38, 31, 7], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 9, [51, 32, 2, 36, 15], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 10, [61, 66, 40, 73, 7, 69, 24], ⟨236, true, (1833/12500)⟩⟩, ⟨.polynomial 11, [41, 66, 32, 70, 2, 67, 25], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 12, [59, 64, 39, 73, 54, 68, 18], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 13, [49, 51, 43, 55, 48, 6, 24], ⟨146, true, (176297/1000000)⟩⟩, ⟨.polynomial 14, [78, 45, 58, 73, 72, 9, 18], ⟨27, true, (95193/500000)⟩⟩, ⟨.polynomial 15, [78, 45, 71, 66, 76, 47, 31], ⟨256, true, (69211/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (69211/500000)⟩, ⟨27, true, (95193/500000)⟩, ⟨146, true, (176297/1000000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨236, true, (1833/12500)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (30543/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 7, 54, 52, 58, 46, 28], ⟨469, true, (13231/62500)⟩⟩, ⟨.polynomial 17, [1, 8, 55, 49, 57, 47, 29], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 18, [45, 68, 58, 52, 60, 49, 28], ⟨379, true, (71839/500000)⟩⟩, ⟨.polynomial 19, [49, 66, 16, 56, 8, 48, 31], ⟨456, true, (55199/500000)⟩⟩, ⟨.polynomial 20, [84, 12, 66, 76, 82, 0, 35], ⟨256, true, (29697/200000)⟩⟩, ⟨.polynomial 21, [19, 43, 63, 52, 69, 49, 23], ⟨257, true, (1521/12500)⟩⟩, ⟨.polynomial 22, [7, 80, 66], ⟨24, true, (188193/500000)⟩⟩, ⟨.polynomial 23, [19, 81, 57], ⟨34, true, (34667/100000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (34667/100000)⟩, ⟨24, true, (188193/500000)⟩, ⟨257, true, (1521/12500)⟩, ⟨256, true, (29697/200000)⟩, ⟨456, true, (55199/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (13231/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 78, 10], ⟨14, true, (100239/250000)⟩⟩, ⟨.polynomial 25, [12, 77, 8], ⟨49, true, (87271/200000)⟩⟩, ⟨.polynomial 26, [82, 80, 18], ⟨15, true, (79653/250000)⟩⟩, ⟨.polynomial 27, [83, 79, 9], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 28, [17, 66, 16], ⟨239, true, (185403/500000)⟩⟩, ⟨.polynomial 29, [73, 7, 57], ⟨245, true, (1923/6250)⟩⟩, ⟨.polynomial 30, [38, 68, 13], ⟨246, false, (571799/1000000)⟩⟩, ⟨.polynomial 31, [10, 28, 23], ⟨125, true, (24021/62500)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (24021/62500)⟩, ⟨246, false, (571799/1000000)⟩, ⟨245, true, (1923/6250)⟩, ⟨239, true, (185403/500000)⟩, ⟨59, true, (162787/500000)⟩, ⟨15, true, (79653/250000)⟩, ⟨49, true, (87271/200000)⟩, ⟨14, true, (100239/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 70, 14], ⟨259, true, (381059/1000000)⟩⟩, ⟨.polynomial 33, [67, 14, 27], ⟨349, true, (367821/1000000)⟩⟩, ⟨.polynomial 34, [59, 3], ⟨248, true, (61527/500000)⟩⟩, ⟨.polynomial 35, [60, 35], ⟨148, true, (73569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [54, 80, 94, 21, 10, 78], ⟨479, true, (4761/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [55, 81, 95, 22, 9, 4, 64], ⟨579, true, (40793/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [55, 72, 96, 34, 11, 70, 67], ⟨157, true, (7649/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [54, 25, 93, 26, 11, 66, 62], ⟨569, true, (36863/250000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (36863/250000)⟩, ⟨157, true, (7649/40000)⟩, ⟨579, true, (40793/250000)⟩, ⟨479, true, (4761/31250)⟩, ⟨148, true, (73569/500000)⟩, ⟨248, true, (61527/500000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨259, true, (381059/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (36863/250000)⟩, ⟨157, true, (7649/40000)⟩, ⟨579, true, (40793/250000)⟩, ⟨479, true, (4761/31250)⟩, ⟨148, true, (73569/500000)⟩, ⟨248, true, (61527/500000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨259, true, (381059/1000000)⟩, ⟨125, true, (24021/62500)⟩, ⟨245, true, (1923/6250)⟩, ⟨239, true, (185403/500000)⟩, ⟨14, true, (100239/250000)⟩, ⟨34, true, (34667/100000)⟩, ⟨24, true, (188193/500000)⟩, ⟨256, true, (29697/200000)⟩, ⟨146, true, (176297/1000000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨236, true, (1833/12500)⟩, ⟨149, true, (97719/1000000)⟩, ⟨156, true, (33153/250000)⟩, ⟨129, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108161/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 19, 26, 27, 28, 29, 30, 32, 33, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 82, 84, 86, 89, 92, 93, 94, 96, 98, 99, 102] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [37, 20, 63, 64, 12, 55, 54], ⟨346, true, (15777/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [37, 1, 62, 65, 14, 10, 58], ⟨246, true, (188733/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [38, 2, 63, 66, 67, 49, 5], ⟨467, true, (101363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [38, 52, 25, 21, 12, 58, 51], ⟨456, true, (173781/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [39, 53, 26, 22, 61, 10, 23], ⟨469, true, (27999/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [40, 54, 27, 23, 13, 56], ⟨156, true, (137011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 21, 28, 4, 13, 52, 50], ⟨569, true, (150939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 2, 63, 5, 74, 18, 69], ⟨16, true, (5027/40000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (5027/40000)⟩, ⟨569, true, (150939/1000000)⟩, ⟨156, true, (137011/1000000)⟩, ⟨469, true, (27999/125000)⟩, ⟨456, true, (173781/1000000)⟩, ⟨467, true, (101363/1000000)⟩, ⟨246, true, (188733/500000)⟩, ⟨346, true, (15777/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [39, 3, 64, 6, 31, 18], ⟨236, true, (34233/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [40, 4, 65, 7, 40], ⟨246, false, (559503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [41, 5, 66, 8, 69, 31], ⟨126, true, (14437/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [42, 6, 67, 9, 43, 30], ⟨146, false, (72789/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [43, 7, 68, 10, 42, 36, 56], ⟨156, false, (407987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [44, 8, 69, 11, 41, 17, 55], ⟨168, false, (331889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [41, 61, 64, 67, 26, 80], ⟨37, true, (86641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [42, 62, 65, 68, 6, 13, 29], ⟨267, true, (99123/500000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (99123/500000)⟩, ⟨37, true, (86641/500000)⟩, ⟨168, false, (331889/1000000)⟩, ⟨156, false, (407987/1000000)⟩, ⟨146, false, (72789/200000)⟩, ⟨126, true, (14437/125000)⟩, ⟨246, false, (559503/1000000)⟩, ⟨236, true, (34233/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [43, 63, 66, 69, 65, 31, 10], ⟨167, true, (118173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [44, 64, 67, 70, 34, 12, 10], ⟨679, true, (15343/100000)⟩⟩, ⟨.polynomial 36, [15, 1], ⟨124, true, (363193/500000)⟩⟩, ⟨.polynomial 37, [16, 1], ⟨249, true, (761643/1000000)⟩⟩, ⟨.polynomial 38, [5, 85, 73], ⟨34, true, (179641/500000)⟩⟩, ⟨.polynomial 39, [37, 13, 36], ⟨14, true, (433631/1000000)⟩⟩, ⟨.polynomial 40, [13, 11, 71], ⟨123, true, (379661/1000000)⟩⟩, ⟨.polynomial 41, [14, 79, 40], ⟨239, true, (395331/1000000)⟩⟩]
def state7 : List Endpoint := [⟨239, true, (395331/1000000)⟩, ⟨123, true, (379661/1000000)⟩, ⟨14, true, (433631/1000000)⟩, ⟨34, true, (179641/500000)⟩, ⟨249, true, (761643/1000000)⟩, ⟨124, true, (363193/500000)⟩, ⟨679, true, (15343/100000)⟩, ⟨167, true, (118173/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [82, 8, 21], ⟨246, true, (392609/1000000)⟩⟩, ⟨.polynomial 43, [56, 0, 81], ⟨469, false, (195443/500000)⟩⟩, ⟨.polynomial 44, [40, 15, 20], ⟨125, true, (12531/31250)⟩⟩, ⟨.polynomial 45, [41, 83, 20], ⟨259, true, (49053/125000)⟩⟩, ⟨.polynomial 46, [12, 84, 10], ⟨279, true, (111169/250000)⟩⟩, ⟨.polynomial 47, [26, 74, 70], ⟨468, true, (287363/1000000)⟩⟩, ⟨.polynomial 48, [43, 3, 97, 39, 62], ⟨25, true, (204841/1000000)⟩⟩, ⟨.polynomial 49, [44, 52, 98, 11, 63], ⟨29, true, (122553/1000000)⟩⟩]
def state8 : List Endpoint := [⟨29, true, (122553/1000000)⟩, ⟨25, true, (204841/1000000)⟩, ⟨468, true, (287363/1000000)⟩, ⟨279, true, (111169/250000)⟩, ⟨259, true, (49053/125000)⟩, ⟨125, true, (12531/31250)⟩, ⟨469, false, (195443/500000)⟩, ⟨246, true, (392609/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [45, 88, 0, 7, 63], ⟨26, true, (94831/1000000)⟩⟩, ⟨.polynomial 1, [10, 38, 93, 14, 61], ⟨234, true, (13659/100000)⟩⟩, ⟨.polynomial 51, [0, 5, 10, 92, 65], ⟨237, true, (111243/1000000)⟩⟩, ⟨.polynomial 2, [16, 91, 10, 56, 66], ⟨126, true, (120611/1000000)⟩⟩, ⟨.polynomial 3, [15, 86, 102, 89, 63], ⟨37, true, (5493/31250)⟩⟩, ⟨.polynomial 4, [3, 88, 14, 92, 63], ⟨235, true, (203393/1000000)⟩⟩, ⟨.polynomial 52, [19, 35, 96, 53, 28], ⟨147, true, (1609/10000)⟩⟩, ⟨.polynomial 53, [97, 34, 19, 36, 29], ⟨479, true, (35043/200000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (35043/200000)⟩, ⟨147, true, (1609/10000)⟩, ⟨235, true, (203393/1000000)⟩, ⟨37, true, (5493/31250)⟩, ⟨126, true, (120611/1000000)⟩, ⟨237, true, (111243/1000000)⟩, ⟨234, true, (13659/100000)⟩, ⟨26, true, (94831/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨479, true, (35043/200000)⟩, ⟨147, true, (1609/10000)⟩, ⟨235, true, (203393/1000000)⟩, ⟨37, true, (5493/31250)⟩, ⟨126, true, (120611/1000000)⟩, ⟨237, true, (111243/1000000)⟩, ⟨234, true, (13659/100000)⟩, ⟨26, true, (94831/1000000)⟩, ⟨25, true, (204841/1000000)⟩, ⟨468, true, (287363/1000000)⟩, ⟨279, true, (111169/250000)⟩, ⟨259, true, (49053/125000)⟩, ⟨125, true, (12531/31250)⟩, ⟨469, false, (195443/500000)⟩, ⟨246, true, (392609/1000000)⟩, ⟨123, true, (379661/1000000)⟩, ⟨14, true, (433631/1000000)⟩, ⟨249, true, (761643/1000000)⟩, ⟨124, true, (363193/500000)⟩, ⟨167, true, (118173/1000000)⟩, ⟨267, true, (99123/500000)⟩, ⟨168, false, (331889/1000000)⟩, ⟨156, false, (407987/1000000)⟩, ⟨146, false, (72789/200000)⟩, ⟨16, true, (5027/40000)⟩, ⟨456, true, (173781/1000000)⟩, ⟨346, true, (15777/50000)⟩, ⟨157, true, (7649/40000)⟩, ⟨579, true, (40793/250000)⟩, ⟨245, true, (1923/6250)⟩, ⟨24, true, (188193/500000)⟩, ⟨369, true, (65583/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 28, 32, 36, 39, 41, 42, 49, 53, 57, 59, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 102, 104, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [66, 32, 62, 18, 44], ⟨129, true, (101783/1000000)⟩⟩, ⟨.polynomial 54, [19, 53, 5, 58, 42], ⟨146, true, (183097/1000000)⟩⟩, ⟨.polynomial 7, [14, 54, 6, 56, 43], ⟨156, true, (1533/10000)⟩⟩, ⟨.polynomial 8, [57, 50, 55, 51, 25], ⟨139, true, (8871/62500)⟩⟩, ⟨.polynomial 55, [18, 35, 63, 30, 17], ⟨236, true, (206817/1000000)⟩⟩, ⟨.polynomial 56, [19, 52, 64, 3, 18], ⟨126, true, (34243/250000)⟩⟩, ⟨.polynomial 9, [23, 54, 5, 55, 42], ⟨149, true, (106639/1000000)⟩⟩, ⟨.polynomial 57, [61, 21, 4, 13, 59, 36, 45], ⟨356, true, (9181/31250)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (9181/31250)⟩, ⟨149, true, (106639/1000000)⟩, ⟨126, true, (34243/250000)⟩, ⟨236, true, (206817/1000000)⟩, ⟨139, true, (8871/62500)⟩, ⟨156, true, (1533/10000)⟩, ⟨146, true, (183097/1000000)⟩, ⟨129, true, (101783/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [62, 68, 35, 14, 61, 26, 47], ⟨137, true, (51787/250000)⟩⟩, ⟨.polynomial 59, [61, 26, 56, 15, 5, 23, 47], ⟨369, true, (39721/250000)⟩⟩, ⟨.polynomial 13, [67, 69, 62, 27, 36, 9, 33], ⟨239, true, (39577/100000)⟩⟩, ⟨.polynomial 60, [65, 70, 63, 22, 3, 10, 51], ⟨156, true, (76799/500000)⟩⟩, ⟨.polynomial 14, [42, 65, 72, 77, 76, 14, 46], ⟨27, true, (351/1600)⟩⟩, ⟨.polynomial 15, [21, 65, 76, 28, 20, 67, 58], ⟨256, true, (158469/1000000)⟩⟩, ⟨.polynomial 16, [28, 10, 73, 71, 31, 66, 55], ⟨469, true, (50803/200000)⟩⟩, ⟨.polynomial 17, [1, 11, 74, 69, 26, 67, 56], ⟨569, true, (164013/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (164013/1000000)⟩, ⟨469, true, (50803/200000)⟩, ⟨256, true, (158469/1000000)⟩, ⟨27, true, (351/1600)⟩, ⟨156, true, (76799/500000)⟩, ⟨239, true, (39577/100000)⟩, ⟨369, true, (39721/250000)⟩, ⟨137, true, (51787/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [65, 21, 27, 72, 33, 69, 55], ⟨379, true, (170541/1000000)⟩⟩, ⟨.polynomial 20, [47, 5, 35, 80, 83, 42, 61], ⟨256, true, (93977/500000)⟩⟩, ⟨.polynomial 21, [24, 46, 35, 71, 7, 68, 51], ⟨257, true, (157233/1000000)⟩⟩, ⟨.polynomial 61, [49, 66, 35, 78, 85, 4, 57], ⟨69, true, (56449/500000)⟩⟩, ⟨.polynomial 22, [7, 84, 80], ⟨24, true, (3243/8000)⟩⟩, ⟨.polynomial 27, [84, 1, 5], ⟨59, true, (369911/1000000)⟩⟩, ⟨.polynomial 62, [17, 16, 74], ⟨123, true, (436789/1000000)⟩⟩, ⟨.polynomial 28, [18, 82, 13], ⟨239, true, (458701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (458701/1000000)⟩, ⟨123, true, (436789/1000000)⟩, ⟨59, true, (369911/1000000)⟩, ⟨24, true, (3243/8000)⟩, ⟨69, true, (56449/500000)⟩, ⟨257, true, (157233/1000000)⟩, ⟨256, true, (93977/500000)⟩, ⟨379, true, (170541/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨239, true, (458701/1000000)⟩, ⟨123, true, (436789/1000000)⟩, ⟨59, true, (369911/1000000)⟩, ⟨24, true, (3243/8000)⟩, ⟨69, true, (56449/500000)⟩, ⟨257, true, (157233/1000000)⟩, ⟨256, true, (93977/500000)⟩, ⟨379, true, (170541/1000000)⟩, ⟨569, true, (164013/1000000)⟩, ⟨469, true, (50803/200000)⟩, ⟨27, true, (351/1600)⟩, ⟨156, true, (76799/500000)⟩, ⟨369, true, (39721/250000)⟩, ⟨137, true, (51787/250000)⟩, ⟨149, true, (106639/1000000)⟩, ⟨126, true, (34243/250000)⟩, ⟨236, true, (206817/1000000)⟩, ⟨479, true, (35043/200000)⟩, ⟨147, true, (1609/10000)⟩, ⟨37, true, (5493/31250)⟩, ⟨234, true, (13659/100000)⟩, ⟨468, true, (287363/1000000)⟩, ⟨279, true, (111169/250000)⟩, ⟨249, true, (761643/1000000)⟩, ⟨124, true, (363193/500000)⟩, ⟨167, true, (118173/1000000)⟩, ⟨267, true, (99123/500000)⟩, ⟨168, false, (331889/1000000)⟩, ⟨16, true, (5027/40000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 24, 25, 27, 30, 33, 34, 41, 42, 43, 44, 45, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [53, 5, 44], ⟨245, true, (343233/1000000)⟩⟩, ⟨.polynomial 30, [33, 53, 10], ⟨246, false, (13237/25000)⟩⟩, ⟨.polynomial 31, [8, 17, 13], ⟨125, true, (119631/250000)⟩⟩, ⟨.polynomial 32, [9, 55, 11], ⟨259, true, (444967/1000000)⟩⟩, ⟨.polynomial 63, [19, 30, 29], ⟨127, true, (453391/1000000)⟩⟩, ⟨.polynomial 64, [55, 18, 23], ⟨134, true, (57631/125000)⟩⟩, ⟨.polynomial 33, [56, 13, 23], ⟨349, true, (109689/250000)⟩⟩, ⟨.polynomial 34, [28, 5], ⟨248, true, (13863/100000)⟩⟩]
def state13 : List Endpoint := [⟨248, true, (13863/100000)⟩, ⟨349, true, (109689/250000)⟩, ⟨134, true, (57631/125000)⟩, ⟨127, true, (453391/1000000)⟩, ⟨259, true, (444967/1000000)⟩, ⟨125, true, (119631/250000)⟩, ⟨246, false, (13237/25000)⟩, ⟨245, true, (343233/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [29, 35], ⟨148, true, (97067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [49, 62, 66, 19, 11, 5, 52], ⟨579, true, (177761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 21, 38, 66, 20, 15, 5], ⟨267, true, (213427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,7, false⟩, [49, 22, 39, 67, 30, 58, 24], ⟨367, true, (128349/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [49, 20, 16, 68, 15, 11, 35], ⟨246, true, (208817/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [50, 21, 17, 69, 70, 57, 30], ⟨467, true, (20917/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 60, 29, 30, 13, 65, 59], ⟨456, true, (93369/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [51, 61, 30, 31, 39, 9], ⟨146, true, (4951/25000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (4951/25000)⟩, ⟨456, true, (93369/500000)⟩, ⟨467, true, (20917/200000)⟩, ⟨246, true, (208817/500000)⟩, ⟨367, true, (128349/1000000)⟩, ⟨267, true, (213427/1000000)⟩, ⟨579, true, (177761/1000000)⟩, ⟨148, true, (97067/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 62, 31, 32, 39, 9, 30], ⟨469, true, (133931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [53, 63, 32, 33, 14, 65], ⟨156, true, (35471/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [51, 2, 33, 5, 51], ⟨126, false, (260821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [52, 3, 34, 6, 49, 10], ⟨168, false, (276903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,5, false⟩, [18, 6, 9, 73, 54, 26], ⟨257, false, (199751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [19, 7, 10, 74, 54, 2], ⟨127, false, (595227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [20, 8, 11, 75, 21, 7], ⟨457, true, (25149/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [21, 9, 12, 76, 47, 7], ⟨147, true, (178263/1000000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (178263/1000000)⟩, ⟨457, true, (25149/250000)⟩, ⟨127, false, (595227/1000000)⟩, ⟨257, false, (199751/500000)⟩, ⟨168, false, (276903/1000000)⟩, ⟨126, false, (260821/1000000)⟩, ⟨156, true, (35471/200000)⟩, ⟨469, true, (133931/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨147, true, (178263/1000000)⟩, ⟨457, true, (25149/250000)⟩, ⟨127, false, (595227/1000000)⟩, ⟨257, false, (199751/500000)⟩, ⟨168, false, (276903/1000000)⟩, ⟨156, true, (35471/200000)⟩, ⟨469, true, (133931/500000)⟩, ⟨146, true, (4951/25000)⟩, ⟨467, true, (20917/200000)⟩, ⟨246, true, (208817/500000)⟩, ⟨367, true, (128349/1000000)⟩, ⟨267, true, (213427/1000000)⟩, ⟨579, true, (177761/1000000)⟩, ⟨248, true, (13863/100000)⟩, ⟨259, true, (444967/1000000)⟩, ⟨125, true, (119631/250000)⟩, ⟨246, false, (13237/25000)⟩, ⟨239, true, (458701/1000000)⟩, ⟨123, true, (436789/1000000)⟩, ⟨256, true, (93977/500000)⟩, ⟨379, true, (170541/1000000)⟩, ⟨369, true, (39721/250000)⟩, ⟨149, true, (106639/1000000)⟩, ⟨126, true, (34243/250000)⟩, ⟨234, true, (13659/100000)⟩, ⟨279, true, (111169/250000)⟩, ⟨249, true, (761643/1000000)⟩, ⟨124, true, (363193/500000)⟩, ⟨167, true, (118173/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 16, 20, 21, 22, 24, 25, 30, 31, 36, 38, 39, 44, 46, 47, 48, 49, 53, 54, 55, 56, 57, 58, 59, 63, 65, 66, 67, 70, 71, 73, 74, 76, 77, 78, 79, 82] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [16, 8, 11, 45, 26, 6], ⟨479, true, (197491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [33, 7, 45, 10, 25, 18], ⟨236, true, (46611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [34, 8, 46, 11, 35, 24], ⟨146, false, (315049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [35, 2, 28, 48, 35], ⟨279, false, (146501/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [6, 32, 15, 27, 18, 42, 16], ⟨569, true, (91191/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [34, 6, 46, 48, 23, 32, 20], ⟨127, true, (15697/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [35, 7, 47, 49, 4, 15, 25], ⟨267, true, (48603/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [36, 8, 48, 50, 47, 14, 12], ⟨167, true, (130449/1000000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (130449/1000000)⟩, ⟨267, true, (48603/200000)⟩, ⟨127, true, (15697/31250)⟩, ⟨569, true, (91191/500000)⟩, ⟨279, false, (146501/250000)⟩, ⟨146, false, (315049/1000000)⟩, ⟨236, true, (46611/200000)⟩, ⟨479, true, (197491/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [37, 9, 49, 51, 29, 14, 3], ⟨679, true, (92539/500000)⟩⟩, ⟨.polynomial 40, [7, 32, 49], ⟨123, true, (463027/1000000)⟩⟩, ⟨.polynomial 41, [8, 54, 31], ⟨239, true, (484939/1000000)⟩⟩, ⟨.polynomial 65, [56, 5, 11], ⟨124, true, (773567/1000000)⟩⟩, ⟨.polynomial 42, [57, 5, 20], ⟨246, true, (2203/5000)⟩⟩, ⟨.polynomial 43, [0, 57, 19], ⟨249, true, (400731/500000)⟩⟩, ⟨.polynomial 43, [46, 1, 58], ⟨469, false, (68579/200000)⟩⟩, ⟨.polynomial 45, [34, 59, 10], ⟨259, true, (57917/125000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (57917/125000)⟩, ⟨469, false, (68579/200000)⟩, ⟨249, true, (400731/500000)⟩, ⟨246, true, (2203/5000)⟩, ⟨124, true, (773567/1000000)⟩, ⟨239, true, (484939/1000000)⟩, ⟨123, true, (463027/1000000)⟩, ⟨679, true, (92539/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [9, 60, 7], ⟨279, true, (521093/1000000)⟩⟩, ⟨.polynomial 46, [13, 61, 8], ⟨267, false, (153963/500000)⟩⟩, ⟨.polynomial 66, [61, 28, 26], ⟨346, true, (162967/500000)⟩⟩, ⟨.polynomial 67, [62, 39, 18], ⟨349, true, (57629/125000)⟩⟩, ⟨.polynomial 1, [10, 33, 66, 8, 50], ⟨234, true, (162717/1000000)⟩⟩, ⟨.polynomial 51, [0, 4, 10, 66, 53], ⟨237, true, (4631/31250)⟩⟩, ⟨.polynomial 6, [70, 44, 69, 10, 58], ⟨129, true, (13589/125000)⟩⟩, ⟨.polynomial 68, [10, 15, 46, 31, 5], ⟨146, true, (29147/125000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (29147/125000)⟩, ⟨129, true, (13589/125000)⟩, ⟨237, true, (4631/31250)⟩, ⟨234, true, (162717/1000000)⟩, ⟨349, true, (57629/125000)⟩, ⟨346, true, (162967/500000)⟩, ⟨267, false, (153963/500000)⟩, ⟨279, true, (521093/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨146, true, (29147/125000)⟩, ⟨129, true, (13589/125000)⟩, ⟨237, true, (4631/31250)⟩, ⟨234, true, (162717/1000000)⟩, ⟨349, true, (57629/125000)⟩, ⟨346, true, (162967/500000)⟩, ⟨267, false, (153963/500000)⟩, ⟨279, true, (521093/1000000)⟩, ⟨259, true, (57917/125000)⟩, ⟨469, false, (68579/200000)⟩, ⟨249, true, (400731/500000)⟩, ⟨246, true, (2203/5000)⟩, ⟨679, true, (92539/500000)⟩, ⟨279, false, (146501/250000)⟩, ⟨146, false, (315049/1000000)⟩, ⟨257, false, (199751/500000)⟩, ⟨168, false, (276903/1000000)⟩, ⟨467, true, (20917/200000)⟩, ⟨579, true, (177761/1000000)⟩, ⟨248, true, (13863/100000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 20, 21, 27, 28, 32, 36, 37, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [11, 25, 31, 0, 9], ⟨126, true, (182741/1000000)⟩⟩, ⟨.polynomial 69, [12, 13, 32, 18, 10], ⟨267, true, (266179/1000000)⟩⟩, ⟨.polynomial 69, [13, 14, 33, 19, 8], ⟨469, true, (37051/125000)⟩⟩, ⟨.polynomial 70, [8, 28, 31, 0, 17], ⟨369, true, (18371/100000)⟩⟩, ⟨.polynomial 71, [6, 22, 11, 33, 19], ⟨379, true, (46811/250000)⟩⟩, ⟨.polynomial 72, [37, 17, 12, 22, 11], ⟨479, true, (232883/1000000)⟩⟩, ⟨.polynomial 73, [16, 2, 37, 10, 15], ⟨239, true, (554433/1000000)⟩⟩, ⟨.polynomial 74, [0, 1, 17, 2, 20], ⟨349, true, (19057/40000)⟩⟩]
def state19 : List Endpoint := [⟨349, true, (19057/40000)⟩, ⟨239, true, (554433/1000000)⟩, ⟨479, true, (232883/1000000)⟩, ⟨379, true, (46811/250000)⟩, ⟨369, true, (18371/100000)⟩, ⟨469, true, (37051/125000)⟩, ⟨267, true, (266179/1000000)⟩, ⟨126, true, (182741/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 75, [1, 26, 16, 3, 21], ⟨359, true, (39529/125000)⟩⟩, ⟨.polynomial 9, [19, 35, 10, 36, 29], ⟨149, true, (112413/1000000)⟩⟩, ⟨.polynomial 76, [18, 4, 17, 37, 31], ⟨579, true, (178397/1000000)⟩⟩, ⟨.polynomial 77, [3, 36, 7, 1, 20], ⟨139, true, (94721/500000)⟩⟩, ⟨.polynomial 78, [41, 22, 1, 15, 3, 44, 35], ⟨379, true, (38543/200000)⟩⟩, ⟨.polynomial 59, [41, 23, 38, 16, 1, 24, 35], ⟨369, true, (197533/1000000)⟩⟩, ⟨.polynomial 79, [25, 1, 31, 7, 46, 0, 20], ⟨349, true, (523717/1000000)⟩⟩, ⟨.polynomial 80, [45, 14, 34, 43, 48, 15, 31], ⟨234, true, (23281/125000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (23281/125000)⟩, ⟨349, true, (523717/1000000)⟩, ⟨369, true, (197533/1000000)⟩, ⟨379, true, (38543/200000)⟩, ⟨139, true, (94721/500000)⟩, ⟨579, true, (178397/1000000)⟩, ⟨149, true, (112413/1000000)⟩, ⟨359, true, (39529/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨234, true, (23281/125000)⟩, ⟨349, true, (523717/1000000)⟩, ⟨267, true, (266179/1000000)⟩, ⟨126, true, (182741/1000000)⟩, ⟨249, true, (400731/500000)⟩, ⟨467, true, (20917/200000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 14, 15, 26, 33, 38, 40, 41, 44, 48] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 81, [0, 8, 1, 3, 4, 9, 7], ⟨146, true, (249089/1000000)⟩⟩, ⟨.polynomial 82, [7, 4, 0], ⟨246, false, (88933/200000)⟩⟩, ⟨.polynomial 83, [12, 4, 7], ⟨246, true, (115941/250000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (115941/250000)⟩, ⟨246, false, (88933/200000)⟩, ⟨146, true, (249089/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 0) (u := 1) (low := (115941/250000)) (high := (88933/200000))
    hstate21 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmpm
