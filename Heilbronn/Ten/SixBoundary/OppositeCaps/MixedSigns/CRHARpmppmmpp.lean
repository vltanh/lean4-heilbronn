module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRpmppm

/-! The scalar contradiction of the HA/CR route Rpmppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmpp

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) true hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((19128241/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-395852320543/12550000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((5979681/251000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-24300434239731/690250000000000))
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
  have hf6 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-10518495223/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((40382625616951/3150050000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-19756929231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5148990955479/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (23389461/50200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (23389461/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23389461/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (70528599/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((70528599/125500000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (14371386680651/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14371386680651/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26810539/50200000))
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
    cost_seed p.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (482263837/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-482263837/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (274277944917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-274277944917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 6 8
def clause : Clause := [[(-1,[236, 58]), (-1,[368, 25]), (1,[268, 35]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(-1,[134, 278]), (-1,[148, 237]), (1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(-1,[135, 278]), (-1,[158, 237]), (1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 2 3 7 8
def clause : Clause := [[(-1,[237, 468]), (-1,[378, 246]), (-1,[278, 346]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(1,[234, 178]), (-1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,6,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1681/1600)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(1,[247, 138]), (-1,[478, 123]), (-1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(1,[234, 789]), (-1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (1,[235, 78]), (-1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (1,[679, 15]), (-1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,2,3) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (417/1000) (38/125) (38/125) (1681/1600) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (417/1000) (5489635651/31500500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 67, 64], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [79, 40, 72, 60, 18], ⟨235, true, (278349/1000000)⟩⟩, ⟨.polynomial 2, [73, 44, 71, 48, 22], ⟨358, true, (50693/500000)⟩⟩, ⟨.polynomial 3, [62, 44, 61, 45, 16], ⟨389, true, (32067/200000)⟩⟩, ⟨.polynomial 4, [44, 38, 1, 42, 5], ⟨356, true, (56959/250000)⟩⟩, ⟨.polynomial 5, [50, 36, 47, 37, 9], ⟨148, true, (5201/40000)⟩⟩, ⟨.polynomial 6, [52, 31, 46, 36, 6], ⟨359, true, (1043/8000)⟩⟩, ⟨.polynomial 7, [63, 45, 59, 52, 18], ⟨146, true, (76277/500000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (76277/500000)⟩, ⟨359, true, (1043/8000)⟩, ⟨148, true, (5201/40000)⟩, ⟨356, true, (56959/250000)⟩, ⟨389, true, (32067/200000)⟩, ⟨358, true, (50693/500000)⟩, ⟨235, true, (278349/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 30, 46, 33, 7], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 9, [70, 76, 47, 85, 61, 80, 24], ⟨236, true, (69211/500000)⟩⟩, ⟨.polynomial 10, [0, 76, 44, 86, 69, 77, 29], ⟨268, true, (59743/500000)⟩⟩, ⟨.polynomial 11, [67, 78, 3, 87, 63, 79, 26], ⟨246, true, (141997/1000000)⟩⟩, ⟨.polynomial 12, [50, 77, 34, 83, 3, 79, 27], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 13, [70, 77, 45, 87, 69, 80, 20], ⟨46, true, (95183/1000000)⟩⟩, ⟨.polynomial 14, [59, 62, 8, 74, 56, 65, 15], ⟨247, true, (127113/1000000)⟩⟩, ⟨.polynomial 15, [55, 63, 41, 75, 12, 66, 16], ⟨257, true, (72777/500000)⟩⟩]
def state1 : List Endpoint := [⟨257, true, (72777/500000)⟩, ⟨247, true, (127113/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨246, true, (141997/1000000)⟩, ⟨268, true, (59743/500000)⟩, ⟨236, true, (69211/500000)⟩, ⟨139, true, (30543/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 65, 11, 88, 83, 74, 22], ⟨36, true, (8001/62500)⟩⟩, ⟨.polynomial 17, [57, 66, 55, 70, 12, 67, 26], ⟨156, true, (8001/62500)⟩⟩, ⟨.polynomial 18, [94, 56, 85, 79, 92, 58, 36], ⟨256, true, (69211/500000)⟩⟩, ⟨.polynomial 19, [7, 10, 68, 64, 73, 57, 30], ⟨469, true, (9043/62500)⟩⟩, ⟨.polynomial 20, [1, 11, 69, 60, 73, 58, 31], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 21, [10, 12, 68, 59, 70, 57, 32], ⟨689, true, (50373/500000)⟩⟩, ⟨.polynomial 22, [82, 50, 55, 10, 70, 66, 32], ⟨467, true, (110293/1000000)⟩⟩, ⟨.polynomial 23, [68, 71, 79, 56, 84, 50, 36], ⟨178, true, (191869/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (191869/1000000)⟩, ⟨467, true, (110293/1000000)⟩, ⟨689, true, (50373/500000)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (9043/62500)⟩, ⟨256, true, (69211/500000)⟩, ⟨156, true, (8001/62500)⟩, ⟨36, true, (8001/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 88, 62], ⟨13, true, (9813/31250)⟩⟩, ⟨.polynomial 25, [92, 87, 4], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 26, [86, 11, 69], ⟨234, true, (313113/1000000)⟩⟩, ⟨.polynomial 27, [17, 76, 14], ⟨239, true, (90647/250000)⟩⟩, ⟨.polynomial 28, [16, 77, 8], ⟨249, true, (75937/200000)⟩⟩, ⟨.polynomial 29, [10, 78, 8], ⟨259, true, (92749/250000)⟩⟩, ⟨.polynomial 30, [19, 79, 8], ⟨289, true, (19577/62500)⟩⟩, ⟨.polynomial 31, [74, 66, 8], ⟨346, true, (296293/1000000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (296293/1000000)⟩, ⟨289, true, (19577/62500)⟩, ⟨259, true, (92749/250000)⟩, ⟨249, true, (75937/200000)⟩, ⟨239, true, (90647/250000)⟩, ⟨234, true, (313113/1000000)⟩, ⟨59, true, (162787/500000)⟩, ⟨13, true, (9813/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 65, 8], ⟨138, true, (377869/1000000)⟩⟩, ⟨.polynomial 33, [67, 43], ⟨268, true, (80399/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [50, 26, 98, 20, 8, 64, 59], ⟨569, true, (140119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [50, 17, 99, 102, 112, 92, 91], ⟨246, true, (45299/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [51, 18, 100, 103, 109, 20, 87], ⟨267, true, (63307/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [51, 2, 99, 104, 115, 35, 9], ⟨236, true, (31421/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [49, 76, 90, 0, 93, 80, 32], ⟨468, true, (101813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 77, 91, 1, 10, 80, 68], ⟨469, true, (20079/125000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (20079/125000)⟩, ⟨468, true, (101813/1000000)⟩, ⟨236, true, (31421/200000)⟩, ⟨267, true, (63307/500000)⟩, ⟨246, true, (45299/200000)⟩, ⟨569, true, (140119/1000000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (377869/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, true, (20079/125000)⟩, ⟨468, true, (101813/1000000)⟩, ⟨236, true, (31421/200000)⟩, ⟨267, true, (63307/500000)⟩, ⟨246, true, (45299/200000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (377869/1000000)⟩, ⟨346, true, (296293/1000000)⟩, ⟨289, true, (19577/62500)⟩, ⟨259, true, (92749/250000)⟩, ⟨234, true, (313113/1000000)⟩, ⟨13, true, (9813/31250)⟩, ⟨178, true, (191869/1000000)⟩, ⟨256, true, (69211/500000)⟩, ⟨156, true, (8001/62500)⟩, ⟨36, true, (8001/62500)⟩, ⟨369, true, (65583/500000)⟩, ⟨146, true, (76277/500000)⟩, ⟨359, true, (1043/8000)⟩, ⟨148, true, (5201/40000)⟩, ⟨389, true, (32067/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 15, 16, 21, 22, 23, 27, 32, 33, 34, 36, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 75, 77, 78, 80, 81, 82, 83, 85, 86, 88, 89, 90, 92, 96, 97, 99, 100, 102, 103, 107, 110, 111, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [29, 50, 60, 2, 8, 20, 37], ⟨689, true, (133521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 2,1, false⟩, [29, 48, 58, 65, 30, 25], ⟨127, false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [30, 49, 59, 66, 6, 9, 3], ⟨467, true, (85149/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 5,9, false⟩, [31, 50, 60, 67, 12, 21, 43], ⟨579, true, (5021/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [31, 20, 62, 6, 75, 15, 70], ⟨16, true, (120297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [32, 21, 63, 7, 36, 27], ⟨346, false, (695297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [32, 23, 66, 10, 63, 49, 18], ⟨678, true, (29637/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [5, 46, 10, 67, 16, 48, 3], ⟨569, true, (144787/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (144787/1000000)⟩, ⟨678, true, (29637/250000)⟩, ⟨346, false, (695297/1000000)⟩, ⟨16, true, (120297/1000000)⟩, ⟨579, true, (5021/31250)⟩, ⟨467, true, (85149/500000)⟩, ⟨127, false, (124149/200000)⟩, ⟨689, true, (133521/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 5, 56, 62, 82, 81, 78], ⟨27, true, (10379/100000)⟩⟩, ⟨.polynomial 34, [78, 44], ⟨58, true, (246349/1000000)⟩⟩, ⟨.polynomial 35, [25, 5, 60], ⟨13, true, (341313/1000000)⟩⟩, ⟨.polynomial 0, [78, 6, 25], ⟨15, true, (341313/1000000)⟩⟩, ⟨.polynomial 0, [45, 79, 7], ⟨156, false, (446693/1000000)⟩⟩, ⟨.polynomial 36, [80, 78, 5], ⟨59, true, (330787/1000000)⟩⟩, ⟨.polynomial 37, [16, 74, 64], ⟨123, true, (68621/200000)⟩⟩, ⟨.polynomial 38, [17, 73, 31], ⟨239, true, (381271/1000000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (381271/1000000)⟩, ⟨123, true, (68621/200000)⟩, ⟨59, true, (330787/1000000)⟩, ⟨156, false, (446693/1000000)⟩, ⟨15, true, (341313/1000000)⟩, ⟨13, true, (341313/1000000)⟩, ⟨58, true, (246349/1000000)⟩, ⟨27, true, (10379/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [20, 74, 16], ⟨249, true, (480127/1000000)⟩⟩, ⟨.polynomial 40, [30, 75, 9], ⟨259, true, (376209/1000000)⟩⟩, ⟨.polynomial 41, [78, 21, 57], ⟨127, true, (156307/500000)⟩⟩, ⟨.polynomial 42, [24, 77, 18], ⟨289, true, (387319/1000000)⟩⟩, ⟨.polynomial 43, [74, 68, 17], ⟨346, true, (178149/500000)⟩⟩, ⟨.polynomial 44, [69, 68, 14], ⟨368, true, (76137/250000)⟩⟩, ⟨.polynomial 45, [91, 17, 11, 89, 55], ⟨36, true, (72319/500000)⟩⟩, ⟨.polynomial 46, [79, 29, 76, 74, 46], ⟨358, true, (21889/200000)⟩⟩]
def state7 : List Endpoint := [⟨358, true, (21889/200000)⟩, ⟨36, true, (72319/500000)⟩, ⟨368, true, (76137/250000)⟩, ⟨346, true, (178149/500000)⟩, ⟨289, true, (387319/1000000)⟩, ⟨127, true, (156307/500000)⟩, ⟨259, true, (376209/1000000)⟩, ⟨249, true, (480127/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [34, 43, 85, 77, 47], ⟨248, true, (104653/1000000)⟩⟩, ⟨.polynomial 48, [13, 75, 20, 76, 61], ⟨156, true, (72319/500000)⟩⟩, ⟨.polynomial 8, [77, 64, 76, 67, 13], ⟨139, true, (64819/500000)⟩⟩, ⟨.polynomial 49, [43, 99, 85, 96, 11, 94, 59], ⟨236, true, (162877/1000000)⟩⟩, ⟨.polynomial 12, [78, 14, 66, 97, 1, 95, 61], ⟨369, true, (27903/200000)⟩⟩, ⟨.polynomial 13, [91, 24, 75, 99, 90, 96, 54], ⟨46, true, (2523/25000)⟩⟩, ⟨.polynomial 15, [81, 87, 72, 94, 6, 11, 51], ⟨257, true, (4817/31250)⟩⟩, ⟨.polynomial 50, [86, 89, 81, 14, 10, 90, 58], ⟨146, true, (169267/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (169267/1000000)⟩, ⟨257, true, (4817/31250)⟩, ⟨46, true, (2523/25000)⟩, ⟨369, true, (27903/200000)⟩, ⟨236, true, (162877/1000000)⟩, ⟨139, true, (64819/500000)⟩, ⟨156, true, (72319/500000)⟩, ⟨248, true, (104653/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, true, (169267/1000000)⟩, ⟨257, true, (4817/31250)⟩, ⟨46, true, (2523/25000)⟩, ⟨369, true, (27903/200000)⟩, ⟨236, true, (162877/1000000)⟩, ⟨139, true, (64819/500000)⟩, ⟨156, true, (72319/500000)⟩, ⟨248, true, (104653/1000000)⟩, ⟨36, true, (72319/500000)⟩, ⟨368, true, (76137/250000)⟩, ⟨346, true, (178149/500000)⟩, ⟨289, true, (387319/1000000)⟩, ⟨127, true, (156307/500000)⟩, ⟨259, true, (376209/1000000)⟩, ⟨249, true, (480127/1000000)⟩, ⟨239, true, (381271/1000000)⟩, ⟨123, true, (68621/200000)⟩, ⟨58, true, (246349/1000000)⟩, ⟨27, true, (10379/100000)⟩, ⟨16, true, (120297/1000000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (377869/1000000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 27, 30, 36, 37, 38, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [51, 11, 9, 60, 23, 59, 30], ⟨168, true, (3303/25000)⟩⟩, ⟨.polynomial 18, [73, 52, 68, 17, 71, 53, 39], ⟨256, true, (2304/15625)⟩⟩, ⟨.polynomial 19, [23, 7, 61, 58, 16, 53, 34], ⟨469, true, (187401/1000000)⟩⟩, ⟨.polynomial 52, [47, 19, 61, 59, 10, 53, 28], ⟨247, true, (132333/1000000)⟩⟩, ⟨.polynomial 20, [2, 9, 63, 56, 17, 55, 36], ⟨569, true, (39153/250000)⟩⟩, ⟨.polynomial 21, [27, 10, 16, 56, 64, 28, 37], ⟨689, true, (8713/62500)⟩⟩, ⟨.polynomial 23, [62, 64, 68, 54, 22, 50, 40], ⟨178, true, (100451/500000)⟩⟩, ⟨.polynomial 53, [60, 65, 21, 55, 22, 51, 41], ⟨789, true, (161721/1000000)⟩⟩]
def state9 : List Endpoint := [⟨789, true, (161721/1000000)⟩, ⟨178, true, (100451/500000)⟩, ⟨689, true, (8713/62500)⟩, ⟨569, true, (39153/250000)⟩, ⟨247, true, (132333/1000000)⟩, ⟨469, true, (187401/1000000)⟩, ⟨256, true, (2304/15625)⟩, ⟨168, true, (3303/25000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [16, 27, 59], ⟨13, true, (71587/200000)⟩⟩, ⟨.polynomial 54, [76, 28, 15], ⟨15, true, (71587/200000)⟩⟩, ⟨.polynomial 25, [77, 75, 5], ⟨59, true, (85653/250000)⟩⟩, ⟨.polynomial 26, [75, 7, 66], ⟨234, true, (318333/1000000)⟩⟩, ⟨.polynomial 55, [16, 73, 63], ⟨123, true, (348877/1000000)⟩⟩, ⟨.polynomial 28, [34, 72, 10], ⟨249, true, (31681/62500)⟩⟩, ⟨.polynomial 29, [12, 73, 9], ⟨259, true, (99267/250000)⟩⟩, ⟨.polynomial 30, [37, 74, 9], ⟨289, true, (196603/500000)⟩⟩]
def state10 : List Endpoint := [⟨289, true, (196603/500000)⟩, ⟨259, true, (99267/250000)⟩, ⟨249, true, (31681/62500)⟩, ⟨123, true, (348877/1000000)⟩, ⟨234, true, (318333/1000000)⟩, ⟨59, true, (85653/250000)⟩, ⟨15, true, (71587/200000)⟩, ⟨13, true, (71587/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [66, 64, 9], ⟨138, true, (193451/500000)⟩⟩, ⟨.polynomial 33, [26, 48], ⟨268, true, (87761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [56, 69, 37, 26, 8, 70], ⟨156, true, (7349/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [56, 19, 38, 21, 93, 7, 6], ⟨236, true, (163293/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [56, 1, 39, 87, 89, 11], ⟨36, true, (7349/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [57, 2, 40, 88, 39, 22, 33], ⟨267, true, (142393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 73, 83, 2, 29, 76, 46], ⟨468, true, (51901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,5, true⟩, [54, 71, 81, 87, 95, 92, 40], ⟨57, true, (53131/200000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (53131/200000)⟩, ⟨468, true, (51901/500000)⟩, ⟨267, true, (142393/1000000)⟩, ⟨36, true, (7349/50000)⟩, ⟨236, true, (163293/1000000)⟩, ⟨156, true, (7349/50000)⟩, ⟨268, true, (87761/500000)⟩, ⟨138, true, (193451/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [55, 72, 82, 88, 45, 34, 1], ⟨467, true, (184309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 28, 84, 5, 96, 16, 91], ⟨16, true, (125721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [56, 29, 85, 6, 60, 52], ⟨346, false, (173363/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [56, 27, 88, 48, 85, 71, 20], ⟨678, true, (60441/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [48, 69, 6, 89, 12, 67, 20], ⟨689, true, (9267/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 4, 78, 84, 103, 102, 99], ⟨27, true, (51909/500000)⟩⟩, ⟨.polynomial 35, [9, 4, 81], ⟨13, true, (365701/1000000)⟩⟩, ⟨.polynomial 0, [98, 5, 12], ⟨15, true, (365701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (365701/1000000)⟩, ⟨13, true, (365701/1000000)⟩, ⟨27, true, (51909/500000)⟩, ⟨689, true, (9267/62500)⟩, ⟨678, true, (60441/500000)⟩, ⟨346, false, (173363/250000)⟩, ⟨16, true, (125721/1000000)⟩, ⟨467, true, (184309/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨15, true, (365701/1000000)⟩, ⟨13, true, (365701/1000000)⟩, ⟨27, true, (51909/500000)⟩, ⟨689, true, (9267/62500)⟩, ⟨678, true, (60441/500000)⟩, ⟨16, true, (125721/1000000)⟩, ⟨467, true, (184309/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨267, true, (142393/1000000)⟩, ⟨236, true, (163293/1000000)⟩, ⟨268, true, (87761/500000)⟩, ⟨138, true, (193451/500000)⟩, ⟨259, true, (99267/250000)⟩, ⟨249, true, (31681/62500)⟩, ⟨59, true, (85653/250000)⟩, ⟨168, true, (3303/25000)⟩, ⟨369, true, (27903/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 14, 15, 17, 18, 21, 31, 35, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [31, 61, 5], ⟨156, false, (441269/1000000)⟩⟩, ⟨.polynomial 37, [10, 56, 46], ⟨123, true, (349293/1000000)⟩⟩, ⟨.polynomial 38, [11, 55, 18], ⟨239, true, (12369/31250)⟩⟩, ⟨.polynomial 41, [58, 11, 38], ⟨127, true, (328393/1000000)⟩⟩, ⟨.polynomial 56, [59, 14, 19], ⟨128, true, (200321/500000)⟩⟩, ⟨.polynomial 42, [15, 58, 8], ⟨289, true, (208397/500000)⟩⟩, ⟨.polynomial 43, [55, 49, 12], ⟨346, true, (370309/1000000)⟩⟩, ⟨.polynomial 44, [50, 49, 11], ⟨368, true, (153441/500000)⟩⟩]
def state13 : List Endpoint := [⟨368, true, (153441/500000)⟩, ⟨346, true, (370309/1000000)⟩, ⟨289, true, (208397/500000)⟩, ⟨128, true, (200321/500000)⟩, ⟨127, true, (328393/1000000)⟩, ⟨239, true, (12369/31250)⟩, ⟨123, true, (349293/1000000)⟩, ⟨156, false, (441269/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 45, [71, 13, 9, 69, 39], ⟨36, true, (38107/250000)⟩⟩, ⟨.polynomial 46, [60, 20, 57, 55, 31], ⟨358, true, (55359/500000)⟩⟩, ⟨.polynomial 48, [10, 55, 15, 56, 42], ⟨156, true, (38107/250000)⟩⟩, ⟨.polynomial 8, [57, 45, 56, 47, 10], ⟨139, true, (131231/1000000)⟩⟩, ⟨.polynomial 57, [69, 31, 7, 60, 32], ⟨248, true, (53287/500000)⟩⟩, ⟨.polynomial 49, [29, 79, 66, 76, 10, 74, 43], ⟨236, true, (83561/500000)⟩⟩, ⟨.polynomial 12, [59, 28, 48, 77, 2, 75, 45], ⟨369, true, (70703/500000)⟩⟩, ⟨.polynomial 15, [61, 67, 52, 73, 5, 11, 35], ⟨257, true, (157253/1000000)⟩⟩]
def state14 : List Endpoint := [⟨257, true, (157253/1000000)⟩, ⟨369, true, (70703/500000)⟩, ⟨236, true, (83561/500000)⟩, ⟨248, true, (53287/500000)⟩, ⟨139, true, (131231/1000000)⟩, ⟨156, true, (38107/250000)⟩, ⟨358, true, (55359/500000)⟩, ⟨36, true, (38107/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [66, 69, 61, 29, 9, 70, 41], ⟨146, true, (5447/31250)⟩⟩, ⟨.polynomial 51, [62, 11, 9, 71, 28, 70, 42], ⟨168, true, (27433/200000)⟩⟩, ⟨.polynomial 18, [84, 63, 79, 16, 82, 64, 50], ⟨256, true, (18541/125000)⟩⟩, ⟨.polynomial 19, [37, 7, 72, 69, 32, 64, 46], ⟨469, true, (4793/25000)⟩⟩, ⟨.polynomial 20, [1, 8, 73, 66, 32, 65, 47], ⟨569, true, (160081/1000000)⟩⟩, ⟨.polynomial 23, [71, 73, 77, 63, 19, 59, 50], ⟨178, true, (100887/500000)⟩⟩, ⟨.polynomial 53, [69, 74, 35, 64, 19, 60, 51], ⟨789, true, (167541/1000000)⟩⟩, ⟨.polynomial 24, [14, 28, 68], ⟨13, true, (371149/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (371149/1000000)⟩, ⟨789, true, (167541/1000000)⟩, ⟨178, true, (100887/500000)⟩, ⟨569, true, (160081/1000000)⟩, ⟨469, true, (4793/25000)⟩, ⟨256, true, (18541/125000)⟩, ⟨168, true, (27433/200000)⟩, ⟨146, true, (5447/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 54, [85, 29, 13], ⟨15, true, (371149/1000000)⟩⟩, ⟨.polynomial 25, [86, 84, 4], ⟨59, true, (346081/1000000)⟩⟩, ⟨.polynomial 55, [12, 81, 71], ⟨123, true, (176561/500000)⟩⟩, ⟨.polynomial 27, [13, 80, 12], ⟨239, true, (50191/125000)⟩⟩, ⟨.polynomial 28, [46, 81, 8], ⟨249, true, (102243/200000)⟩⟩, ⟨.polynomial 29, [10, 82, 8], ⟨259, true, (401409/1000000)⟩⟩, ⟨.polynomial 32, [74, 72, 8], ⟨138, true, (193887/500000)⟩⟩, ⟨.polynomial 33, [23, 57], ⟨268, true, (176867/1000000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (176867/1000000)⟩, ⟨138, true, (193887/500000)⟩, ⟨259, true, (401409/1000000)⟩, ⟨249, true, (102243/200000)⟩, ⟨239, true, (50191/125000)⟩, ⟨123, true, (176561/500000)⟩, ⟨59, true, (346081/1000000)⟩, ⟨15, true, (371149/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [64, 77, 37, 23, 7, 78], ⟨156, true, (30639/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [64, 0, 38, 94, 96, 9], ⟨36, true, (30639/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [65, 1, 39, 95, 36, 18, 30], ⟨267, true, (145641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 80, 90, 21, 22, 83, 54], ⟨468, true, (3259/31250)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [62, 78, 88, 94, 54, 29, 0], ⟨467, true, (187593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 22, 90, 23, 102, 13, 97], ⟨16, true, (127353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [63, 23, 91, 24, 67, 59], ⟨346, false, (138607/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [63, 22, 94, 57, 91, 77, 17], ⟨678, true, (30277/250000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (30277/250000)⟩, ⟨346, false, (138607/200000)⟩, ⟨16, true, (127353/1000000)⟩, ⟨467, true, (187593/1000000)⟩, ⟨468, true, (3259/31250)⟩, ⟨267, true, (145641/1000000)⟩, ⟨36, true, (30639/200000)⟩, ⟨156, true, (30639/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (30277/250000)⟩, ⟨346, false, (138607/200000)⟩, ⟨16, true, (127353/1000000)⟩, ⟨467, true, (187593/1000000)⟩, ⟨267, true, (145641/1000000)⟩, ⟨36, true, (30639/200000)⟩, ⟨156, true, (30639/200000)⟩, ⟨268, true, (176867/1000000)⟩, ⟨138, true, (193887/500000)⟩, ⟨259, true, (401409/1000000)⟩, ⟨249, true, (102243/200000)⟩, ⟨239, true, (50191/125000)⟩, ⟨123, true, (176561/500000)⟩, ⟨59, true, (346081/1000000)⟩, ⟨789, true, (167541/1000000)⟩, ⟨168, true, (27433/200000)⟩, ⟨369, true, (70703/500000)⟩, ⟨289, true, (208397/500000)⟩, ⟨57, true, (53131/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 22, 25, 34, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [19, 37, 4, 57, 17, 35, 14], ⟨689, true, (76339/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 4, 46, 52, 71, 70, 67], ⟨27, true, (4153/40000)⟩⟩, ⟨.polynomial 35, [7, 4, 49], ⟨13, true, (93387/250000)⟩⟩, ⟨.polynomial 0, [66, 5, 9], ⟨15, true, (93387/250000)⟩⟩, ⟨.polynomial 0, [37, 67, 6], ⟨156, false, (439637/1000000)⟩⟩, ⟨.polynomial 41, [62, 9, 42], ⟨127, true, (331641/1000000)⟩⟩, ⟨.polynomial 56, [63, 13, 21], ⟨128, true, (50879/125000)⟩⟩, ⟨.polynomial 42, [14, 62, 6], ⟨289, true, (84509/200000)⟩⟩]
def state18 : List Endpoint := [⟨289, true, (84509/200000)⟩, ⟨128, true, (50879/125000)⟩, ⟨127, true, (331641/1000000)⟩, ⟨156, false, (439637/1000000)⟩, ⟨15, true, (93387/250000)⟩, ⟨13, true, (93387/250000)⟩, ⟨27, true, (4153/40000)⟩, ⟨689, true, (76339/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [59, 53, 11], ⟨346, true, (373593/1000000)⟩⟩, ⟨.polynomial 44, [54, 53, 9], ⟨368, true, (76777/250000)⟩⟩, ⟨.polynomial 45, [75, 12, 7, 73, 43], ⟨36, true, (154843/1000000)⟩⟩, ⟨.polynomial 46, [64, 19, 61, 59, 35], ⟨358, true, (110841/1000000)⟩⟩, ⟨.polynomial 48, [8, 59, 14, 60, 46], ⟨156, true, (154843/1000000)⟩⟩, ⟨.polynomial 8, [61, 49, 60, 51, 8], ⟨139, true, (65859/500000)⟩⟩, ⟨.polynomial 57, [73, 35, 7, 64, 36], ⟨248, true, (26859/250000)⟩⟩, ⟨.polynomial 49, [31, 83, 70, 80, 26, 78, 47], ⟨236, true, (84213/500000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (84213/500000)⟩, ⟨248, true, (26859/250000)⟩, ⟨139, true, (65859/500000)⟩, ⟨156, true, (154843/1000000)⟩, ⟨358, true, (110841/1000000)⟩, ⟨36, true, (154843/1000000)⟩, ⟨368, true, (76777/250000)⟩, ⟨346, true, (373593/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 12, [63, 29, 52, 81, 2, 79, 49], ⟨369, true, (141963/1000000)⟩⟩, ⟨.polynomial 15, [65, 71, 56, 77, 5, 11, 39], ⟨257, true, (157833/1000000)⟩⟩, ⟨.polynomial 50, [70, 73, 65, 28, 9, 74, 45], ⟨146, true, (175243/1000000)⟩⟩, ⟨.polynomial 51, [66, 11, 9, 75, 27, 74, 46], ⟨168, true, (138011/1000000)⟩⟩, ⟨.polynomial 18, [88, 67, 83, 32, 86, 68, 54], ⟨256, true, (148867/1000000)⟩⟩, ⟨.polynomial 19, [41, 7, 76, 73, 31, 68, 50], ⟨469, true, (12031/62500)⟩⟩, ⟨.polynomial 20, [1, 8, 77, 70, 31, 69, 51], ⟨569, true, (160909/1000000)⟩⟩, ⟨.polynomial 23, [75, 77, 81, 67, 35, 63, 54], ⟨178, true, (202313/1000000)⟩⟩]
def state20 : List Endpoint := [⟨178, true, (202313/1000000)⟩, ⟨569, true, (160909/1000000)⟩, ⟨469, true, (12031/62500)⟩, ⟨256, true, (148867/1000000)⟩, ⟨168, true, (138011/1000000)⟩, ⟨146, true, (175243/1000000)⟩, ⟨257, true, (157833/1000000)⟩, ⟨369, true, (141963/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [73, 78, 34, 68, 35, 64, 55], ⟨789, true, (42239/250000)⟩⟩, ⟨.polynomial 24, [14, 27, 72], ⟨13, true, (93799/250000)⟩⟩, ⟨.polynomial 54, [89, 28, 13], ⟨15, true, (93799/250000)⟩⟩, ⟨.polynomial 25, [90, 88, 4], ⟨59, true, (346909/1000000)⟩⟩, ⟨.polynomial 55, [12, 85, 75], ⟨123, true, (177213/500000)⟩⟩, ⟨.polynomial 27, [13, 84, 12], ⟨239, true, (403389/1000000)⟩⟩, ⟨.polynomial 28, [50, 85, 8], ⟨249, true, (511991/1000000)⟩⟩, ⟨.polynomial 29, [10, 86, 8], ⟨259, true, (50347/125000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (50347/125000)⟩, ⟨249, true, (511991/1000000)⟩, ⟨239, true, (403389/1000000)⟩, ⟨123, true, (177213/500000)⟩, ⟨59, true, (346909/1000000)⟩, ⟨15, true, (93799/250000)⟩, ⟨13, true, (93799/250000)⟩, ⟨789, true, (42239/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [78, 76, 8], ⟨138, true, (388313/1000000)⟩⟩, ⟨.polynomial 33, [23, 61], ⟨268, true, (88499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [68, 81, 36, 23, 7, 82], ⟨156, true, (6203/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [68, 0, 37, 98, 100, 9], ⟨36, true, (6203/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [69, 1, 38, 99, 34, 18, 30], ⟨267, true, (36587/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [66, 84, 94, 21, 22, 87, 58], ⟨468, true, (52241/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [66, 82, 92, 98, 58, 29, 0], ⟨467, true, (188409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 22, 94, 23, 106, 13, 101], ⟨16, true, (127853/1000000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (127853/1000000)⟩, ⟨467, true, (188409/1000000)⟩, ⟨468, true, (52241/500000)⟩, ⟨267, true, (36587/250000)⟩, ⟨36, true, (6203/40000)⟩, ⟨156, true, (6203/40000)⟩, ⟨268, true, (88499/500000)⟩, ⟨138, true, (388313/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨16, true, (127853/1000000)⟩, ⟨467, true, (188409/1000000)⟩, ⟨267, true, (36587/250000)⟩, ⟨36, true, (6203/40000)⟩, ⟨156, true, (6203/40000)⟩, ⟨268, true, (88499/500000)⟩, ⟨138, true, (388313/1000000)⟩, ⟨259, true, (50347/125000)⟩, ⟨249, true, (511991/1000000)⟩, ⟨239, true, (403389/1000000)⟩, ⟨123, true, (177213/500000)⟩, ⟨59, true, (346909/1000000)⟩, ⟨789, true, (42239/250000)⟩, ⟨178, true, (202313/1000000)⟩, ⟨168, true, (138011/1000000)⟩, ⟨146, true, (175243/1000000)⟩, ⟨369, true, (141963/1000000)⟩, ⟨236, true, (84213/500000)⟩, ⟨289, true, (84509/200000)⟩, ⟨57, true, (53131/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 20, 21, 23, 24, 32, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [28, 16, 56, 17, 32, 24], ⟨346, false, (43307/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [28, 16, 59, 22, 56, 42, 14], ⟨678, true, (121247/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [22, 40, 4, 60, 20, 38, 14], ⟨689, true, (19219/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 4, 49, 55, 74, 73, 70], ⟨27, true, (103827/1000000)⟩⟩, ⟨.polynomial 35, [7, 4, 52], ⟨13, true, (46991/125000)⟩⟩, ⟨.polynomial 0, [69, 5, 9], ⟨15, true, (46991/125000)⟩⟩, ⟨.polynomial 0, [40, 70, 6], ⟨156, false, (439137/1000000)⟩⟩, ⟨.polynomial 41, [65, 9, 45], ⟨127, true, (83087/250000)⟩⟩]
def state23 : List Endpoint := [⟨127, true, (83087/250000)⟩, ⟨156, false, (439137/1000000)⟩, ⟨15, true, (46991/125000)⟩, ⟨13, true, (46991/125000)⟩, ⟨27, true, (103827/1000000)⟩, ⟨689, true, (19219/125000)⟩, ⟨678, true, (121247/1000000)⟩, ⟨346, false, (43307/62500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [66, 13, 22], ⟨128, true, (408009/1000000)⟩⟩, ⟨.polynomial 42, [14, 65, 6], ⟨289, true, (339/800)⟩⟩, ⟨.polynomial 43, [62, 56, 11], ⟨346, true, (374409/1000000)⟩⟩, ⟨.polynomial 44, [57, 56, 9], ⟨368, true, (307247/1000000)⟩⟩, ⟨.polynomial 45, [78, 12, 7, 76, 46], ⟨36, true, (7779/50000)⟩⟩, ⟨.polynomial 46, [67, 19, 64, 62, 38], ⟨358, true, (110917/1000000)⟩⟩, ⟨.polynomial 48, [8, 62, 14, 63, 49], ⟨156, true, (7779/50000)⟩⟩, ⟨.polynomial 8, [64, 52, 63, 54, 8], ⟨139, true, (32967/250000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (32967/250000)⟩, ⟨156, true, (7779/50000)⟩, ⟨358, true, (110917/1000000)⟩, ⟨36, true, (7779/50000)⟩, ⟨368, true, (307247/1000000)⟩, ⟨346, true, (374409/1000000)⟩, ⟨289, true, (339/800)⟩, ⟨128, true, (408009/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [76, 38, 7, 67, 39], ⟨248, true, (107567/1000000)⟩⟩, ⟨.polynomial 49, [33, 86, 73, 83, 26, 81, 50], ⟨236, true, (84417/500000)⟩⟩, ⟨.polynomial 12, [66, 29, 55, 84, 2, 82, 52], ⟨369, true, (142101/1000000)⟩⟩, ⟨.polynomial 15, [68, 74, 59, 80, 5, 11, 42], ⟨257, true, (4937/31250)⟩⟩, ⟨.polynomial 50, [73, 76, 68, 28, 9, 77, 48], ⟨146, true, (175439/1000000)⟩⟩, ⟨.polynomial 51, [69, 11, 9, 78, 27, 77, 49], ⟨168, true, (138243/1000000)⟩⟩, ⟨.polynomial 18, [91, 70, 86, 32, 89, 71, 57], ⟨256, true, (149051/1000000)⟩⟩, ⟨.polynomial 19, [44, 7, 79, 76, 31, 71, 53], ⟨469, true, (12041/62500)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (12041/62500)⟩, ⟨256, true, (149051/1000000)⟩, ⟨168, true, (138243/1000000)⟩, ⟨146, true, (175439/1000000)⟩, ⟨257, true, (4937/31250)⟩, ⟨369, true, (142101/1000000)⟩, ⟨236, true, (84417/500000)⟩, ⟨248, true, (107567/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 20, [1, 8, 80, 73, 31, 72, 54], ⟨569, true, (161173/1000000)⟩⟩, ⟨.polynomial 23, [78, 80, 84, 70, 35, 66, 57], ⟨178, true, (202497/1000000)⟩⟩, ⟨.polynomial 53, [76, 81, 34, 71, 35, 67, 58], ⟨789, true, (169327/1000000)⟩⟩, ⟨.polynomial 24, [14, 27, 75], ⟨13, true, (376433/1000000)⟩⟩, ⟨.polynomial 54, [92, 28, 13], ⟨15, true, (376433/1000000)⟩⟩, ⟨.polynomial 25, [93, 91, 4], ⟨59, true, (347173/1000000)⟩⟩, ⟨.polynomial 55, [12, 88, 78], ⟨123, true, (177417/500000)⟩⟩, ⟨.polynomial 27, [13, 87, 12], ⟨239, true, (80787/200000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (80787/200000)⟩, ⟨123, true, (177417/500000)⟩, ⟨59, true, (347173/1000000)⟩, ⟨15, true, (376433/1000000)⟩, ⟨13, true, (376433/1000000)⟩, ⟨789, true, (169327/1000000)⟩, ⟨178, true, (202497/1000000)⟩, ⟨569, true, (161173/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [53, 88, 8], ⟨249, true, (512151/1000000)⟩⟩, ⟨.polynomial 29, [10, 89, 8], ⟨259, true, (50403/125000)⟩⟩, ⟨.polynomial 32, [81, 79, 8], ⟨138, true, (388497/1000000)⟩⟩, ⟨.polynomial 33, [23, 64], ⟨268, true, (88539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [71, 84, 36, 23, 7, 85], ⟨156, true, (155651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [71, 0, 37, 101, 103, 9], ⟨36, true, (155651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [72, 1, 38, 102, 34, 18, 30], ⟨267, true, (146519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [69, 87, 97, 21, 22, 90, 61], ⟨468, true, (26131/250000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (26131/250000)⟩, ⟨267, true, (146519/1000000)⟩, ⟨36, true, (155651/1000000)⟩, ⟨156, true, (155651/1000000)⟩, ⟨268, true, (88539/500000)⟩, ⟨138, true, (388497/1000000)⟩, ⟨259, true, (50403/125000)⟩, ⟨249, true, (512151/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨468, true, (26131/250000)⟩, ⟨267, true, (146519/1000000)⟩, ⟨36, true, (155651/1000000)⟩, ⟨156, true, (155651/1000000)⟩, ⟨268, true, (88539/500000)⟩, ⟨138, true, (388497/1000000)⟩, ⟨259, true, (50403/125000)⟩, ⟨249, true, (512151/1000000)⟩, ⟨239, true, (80787/200000)⟩, ⟨123, true, (177417/500000)⟩, ⟨59, true, (347173/1000000)⟩, ⟨13, true, (376433/1000000)⟩, ⟨789, true, (169327/1000000)⟩, ⟨178, true, (202497/1000000)⟩, ⟨168, true, (138243/1000000)⟩, ⟨146, true, (175439/1000000)⟩, ⟨369, true, (142101/1000000)⟩, ⟨236, true, (84417/500000)⟩, ⟨346, true, (374409/1000000)⟩, ⟨289, true, (339/800)⟩, ⟨27, true, (103827/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 21, 22, 29, 30, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [31, 47, 57, 63, 23, 18, 0], ⟨467, true, (2947/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [31, 17, 59, 18, 71, 12, 66], ⟨16, true, (64003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [31, 17, 62, 25, 59, 45, 15], ⟨678, true, (24259/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [25, 43, 4, 63, 22, 41, 15], ⟨689, true, (38497/250000)⟩⟩, ⟨.polynomial 35, [6, 2, 54], ⟨13, true, (376657/1000000)⟩⟩, ⟨.polynomial 0, [71, 3, 8], ⟨15, true, (376657/1000000)⟩⟩, ⟨.polynomial 0, [42, 72, 4], ⟨156, false, (54873/125000)⟩⟩, ⟨.polynomial 41, [67, 8, 47], ⟨127, true, (332519/1000000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (332519/1000000)⟩, ⟨156, false, (54873/125000)⟩, ⟨15, true, (376657/1000000)⟩, ⟨13, true, (376657/1000000)⟩, ⟨689, true, (38497/250000)⟩, ⟨678, true, (24259/200000)⟩, ⟨16, true, (64003/500000)⟩, ⟨467, true, (2947/15625)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 56, [68, 12, 22], ⟨128, true, (408321/1000000)⟩⟩, ⟨.polynomial 42, [13, 67, 5], ⟨289, true, (212033/500000)⟩⟩, ⟨.polynomial 43, [64, 58, 9], ⟨346, true, (23413/62500)⟩⟩, ⟨.polynomial 44, [59, 58, 8], ⟨368, true, (61459/200000)⟩⟩, ⟨.polynomial 45, [80, 10, 7, 78, 48], ⟨36, true, (31161/200000)⟩⟩, ⟨.polynomial 46, [69, 18, 66, 64, 40], ⟨358, true, (110943/1000000)⟩⟩, ⟨.polynomial 48, [8, 64, 12, 65, 51], ⟨156, true, (31161/200000)⟩⟩, ⟨.polynomial 8, [66, 54, 65, 56, 8], ⟨139, true, (65957/500000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (65957/500000)⟩, ⟨156, true, (31161/200000)⟩, ⟨358, true, (110943/1000000)⟩, ⟨36, true, (31161/200000)⟩, ⟨368, true, (61459/200000)⟩, ⟨346, true, (23413/62500)⟩, ⟨289, true, (212033/500000)⟩, ⟨128, true, (408321/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [78, 40, 7, 69, 41], ⟨248, true, (107609/1000000)⟩⟩, ⟨.polynomial 49, [33, 88, 75, 85, 25, 83, 52], ⟨236, true, (42237/250000)⟩⟩, ⟨.polynomial 12, [68, 28, 57, 86, 2, 84, 54], ⟨369, true, (28429/200000)⟩⟩, ⟨.polynomial 15, [70, 76, 61, 82, 5, 11, 44], ⟨257, true, (19753/125000)⟩⟩, ⟨.polynomial 50, [75, 78, 70, 27, 9, 79, 50], ⟨146, true, (43871/250000)⟩⟩, ⟨.polynomial 51, [71, 11, 9, 80, 26, 79, 51], ⟨168, true, (138311/1000000)⟩⟩, ⟨.polynomial 18, [93, 72, 88, 31, 91, 73, 59], ⟨256, true, (37277/250000)⟩⟩, ⟨.polynomial 19, [46, 7, 81, 78, 30, 73, 55], ⟨469, true, (38539/200000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (38539/200000)⟩, ⟨256, true, (37277/250000)⟩, ⟨168, true, (138311/1000000)⟩, ⟨146, true, (43871/250000)⟩, ⟨257, true, (19753/125000)⟩, ⟨369, true, (28429/200000)⟩, ⟨236, true, (42237/250000)⟩, ⟨248, true, (107609/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [1, 8, 82, 75, 30, 74, 56], ⟨569, true, (80629/500000)⟩⟩, ⟨.polynomial 23, [80, 82, 86, 72, 34, 68, 59], ⟨178, true, (40511/200000)⟩⟩, ⟨.polynomial 53, [78, 83, 33, 73, 34, 69, 60], ⟨789, true, (169427/1000000)⟩⟩, ⟨.polynomial 24, [14, 25, 77], ⟨13, true, (376811/1000000)⟩⟩, ⟨.polynomial 54, [94, 26, 13], ⟨15, true, (376811/1000000)⟩⟩, ⟨.polynomial 25, [95, 93, 4], ⟨59, true, (173629/500000)⟩⟩, ⟨.polynomial 55, [12, 90, 80], ⟨123, true, (88737/250000)⟩⟩, ⟨.polynomial 27, [13, 89, 12], ⟨239, true, (404093/1000000)⟩⟩]
def state31 : List Endpoint := [⟨239, true, (404093/1000000)⟩, ⟨123, true, (88737/250000)⟩, ⟨59, true, (173629/500000)⟩, ⟨15, true, (376811/1000000)⟩, ⟨13, true, (376811/1000000)⟩, ⟨789, true, (169427/1000000)⟩, ⟨178, true, (40511/200000)⟩, ⟨569, true, (80629/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [55, 90, 8], ⟨249, true, (51219/100000)⟩⟩, ⟨.polynomial 29, [10, 91, 8], ⟨259, true, (201683/500000)⟩⟩, ⟨.polynomial 32, [83, 81, 8], ⟨138, true, (77711/200000)⟩⟩, ⟨.polynomial 33, [23, 66], ⟨268, true, (35421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [73, 86, 34, 23, 7, 87], ⟨156, true, (155827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [73, 0, 35, 103, 105, 9], ⟨36, true, (155827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [74, 1, 36, 104, 58, 18, 30], ⟨267, true, (146563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [71, 89, 99, 21, 22, 92, 63], ⟨468, true, (13067/125000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (13067/125000)⟩, ⟨267, true, (146563/1000000)⟩, ⟨36, true, (155827/1000000)⟩, ⟨156, true, (155827/1000000)⟩, ⟨268, true, (35421/200000)⟩, ⟨138, true, (77711/200000)⟩, ⟨259, true, (201683/500000)⟩, ⟨249, true, (51219/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨468, true, (13067/125000)⟩, ⟨267, true, (146563/1000000)⟩, ⟨36, true, (155827/1000000)⟩, ⟨156, true, (155827/1000000)⟩, ⟨268, true, (35421/200000)⟩, ⟨138, true, (77711/200000)⟩, ⟨259, true, (201683/500000)⟩, ⟨249, true, (51219/100000)⟩, ⟨239, true, (404093/1000000)⟩, ⟨123, true, (88737/250000)⟩, ⟨59, true, (173629/500000)⟩, ⟨13, true, (376811/1000000)⟩, ⟨789, true, (169427/1000000)⟩, ⟨178, true, (40511/200000)⟩, ⟨168, true, (138311/1000000)⟩, ⟨146, true, (43871/250000)⟩, ⟨369, true, (28429/200000)⟩, ⟨236, true, (42237/250000)⟩, ⟨346, true, (23413/62500)⟩, ⟨289, true, (212033/500000)⟩, ⟨27, true, (103827/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 21, 22, 29, 30, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [31, 47, 57, 63, 23, 18, 0], ⟨467, true, (188657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [31, 17, 59, 18, 71, 12, 66], ⟨16, true, (32013/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [31, 17, 62, 25, 59, 45, 15], ⟨678, true, (12131/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [25, 43, 4, 63, 22, 41, 15], ⟨689, true, (3081/20000)⟩⟩, ⟨.polynomial 35, [6, 2, 54], ⟨13, true, (376879/1000000)⟩⟩, ⟨.polynomial 0, [71, 3, 8], ⟨15, true, (376879/1000000)⟩⟩, ⟨.polynomial 0, [42, 72, 4], ⟨156, false, (219469/500000)⟩⟩, ⟨.polynomial 41, [67, 8, 47], ⟨127, true, (332563/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (332563/1000000)⟩, ⟨156, false, (219469/500000)⟩, ⟨15, true, (376879/1000000)⟩, ⟨13, true, (376879/1000000)⟩, ⟨689, true, (3081/20000)⟩, ⟨678, true, (12131/100000)⟩, ⟨16, true, (32013/250000)⟩, ⟨467, true, (188657/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [68, 12, 22], ⟨128, true, (12763/31250)⟩⟩, ⟨.polynomial 42, [13, 67, 5], ⟨289, true, (84831/200000)⟩⟩, ⟨.polynomial 43, [64, 58, 9], ⟨346, true, (374657/1000000)⟩⟩, ⟨.polynomial 44, [59, 58, 8], ⟨368, true, (30731/100000)⟩⟩, ⟨.polynomial 45, [80, 10, 7, 78, 48], ⟨36, true, (155873/1000000)⟩⟩, ⟨.polynomial 46, [69, 18, 66, 64, 40], ⟨358, true, (110951/1000000)⟩⟩, ⟨.polynomial 48, [8, 64, 12, 65, 51], ⟨156, true, (155873/1000000)⟩⟩, ⟨.polynomial 8, [66, 54, 65, 56, 8], ⟨139, true, (16491/125000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (16491/125000)⟩, ⟨156, true, (155873/1000000)⟩, ⟨358, true, (110951/1000000)⟩, ⟨36, true, (155873/1000000)⟩, ⟨368, true, (30731/100000)⟩, ⟨346, true, (374657/1000000)⟩, ⟨289, true, (84831/200000)⟩, ⟨128, true, (12763/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [78, 40, 7, 69, 41], ⟨248, true, (53811/500000)⟩⟩, ⟨.polynomial 49, [33, 88, 75, 85, 25, 83, 52], ⟨236, true, (168981/1000000)⟩⟩, ⟨.polynomial 12, [68, 28, 57, 86, 2, 84, 54], ⟨369, true, (142159/1000000)⟩⟩, ⟨.polynomial 14, [74, 76, 43, 82, 72, 11, 44], ⟨247, true, (33583/250000)⟩⟩, ⟨.polynomial 15, [71, 77, 62, 83, 6, 12, 45], ⟨257, true, (79017/500000)⟩⟩, ⟨.polynomial 50, [76, 79, 71, 28, 10, 80, 51], ⟨146, true, (35099/200000)⟩⟩, ⟨.polynomial 51, [72, 12, 10, 81, 27, 80, 52], ⟨168, true, (138331/1000000)⟩⟩, ⟨.polynomial 18, [94, 73, 89, 32, 92, 74, 60], ⟨256, true, (37281/250000)⟩⟩]
def state35 : List Endpoint := [⟨256, true, (37281/250000)⟩, ⟨168, true, (138331/1000000)⟩, ⟨146, true, (35099/200000)⟩, ⟨257, true, (79017/500000)⟩, ⟨247, true, (33583/250000)⟩, ⟨369, true, (142159/1000000)⟩, ⟨236, true, (168981/1000000)⟩, ⟨248, true, (53811/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 19, [47, 8, 82, 79, 31, 74, 56], ⟨469, true, (38541/200000)⟩⟩, ⟨.polynomial 20, [1, 9, 83, 76, 31, 75, 57], ⟨569, true, (40321/250000)⟩⟩, ⟨.polynomial 23, [81, 83, 87, 73, 35, 69, 60], ⟨178, true, (202571/1000000)⟩⟩, ⟨.polynomial 53, [79, 84, 34, 74, 35, 70, 61], ⟨789, true, (33891/200000)⟩⟩, ⟨.polynomial 58, [84, 1, 74, 75, 79, 71, 55], ⟨578, true, (97849/1000000)⟩⟩, ⟨.polynomial 24, [16, 27, 79], ⟨13, true, (15077/40000)⟩⟩, ⟨.polynomial 54, [96, 28, 15], ⟨15, true, (15077/40000)⟩⟩, ⟨.polynomial 25, [97, 95, 5], ⟨59, true, (86821/250000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (86821/250000)⟩, ⟨15, true, (15077/40000)⟩, ⟨13, true, (15077/40000)⟩, ⟨578, true, (97849/1000000)⟩, ⟨789, true, (33891/200000)⟩, ⟨178, true, (202571/1000000)⟩, ⟨569, true, (40321/250000)⟩, ⟨469, true, (38541/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨59, true, (86821/250000)⟩, ⟨15, true, (15077/40000)⟩, ⟨13, true, (15077/40000)⟩, ⟨578, true, (97849/1000000)⟩, ⟨789, true, (33891/200000)⟩, ⟨178, true, (202571/1000000)⟩, ⟨569, true, (40321/250000)⟩, ⟨469, true, (38541/200000)⟩, ⟨256, true, (37281/250000)⟩, ⟨168, true, (138331/1000000)⟩, ⟨146, true, (35099/200000)⟩, ⟨257, true, (79017/500000)⟩, ⟨247, true, (33583/250000)⟩, ⟨369, true, (142159/1000000)⟩, ⟨236, true, (168981/1000000)⟩, ⟨248, true, (53811/500000)⟩, ⟨36, true, (155873/1000000)⟩, ⟨368, true, (30731/100000)⟩, ⟨346, true, (374657/1000000)⟩, ⟨289, true, (84831/200000)⟩, ⟨127, true, (332563/1000000)⟩, ⟨16, true, (32013/250000)⟩, ⟨27, true, (103827/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨127, false, (124149/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 30, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [63, 12, 54], ⟨234, true, (80083/250000)⟩⟩, ⟨.polynomial 55, [15, 61, 52], ⟨123, true, (354981/1000000)⟩⟩, ⟨.polynomial 27, [16, 60, 15], ⟨239, true, (20207/50000)⟩⟩, ⟨.polynomial 28, [28, 61, 10], ⟨249, true, (2561/5000)⟩⟩, ⟨.polynomial 29, [12, 62, 10], ⟨259, true, (25213/62500)⟩⟩, ⟨.polynomial 32, [55, 53, 10], ⟨138, true, (388571/1000000)⟩⟩, ⟨.polynomial 33, [23, 39], ⟨268, true, (88557/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [46, 58, 28, 23, 8, 59], ⟨156, true, (3897/25000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (3897/25000)⟩, ⟨268, true, (88557/500000)⟩, ⟨138, true, (388571/1000000)⟩, ⟨259, true, (25213/62500)⟩, ⟨249, true, (2561/5000)⟩, ⟨239, true, (20207/50000)⟩, ⟨123, true, (354981/1000000)⟩, ⟨234, true, (80083/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [46, 0, 29, 74, 76, 10], ⟨36, true, (3897/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [47, 1, 30, 75, 31, 20, 29], ⟨267, true, (5863/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [44, 61, 70, 24, 25, 63, 36], ⟨468, true, (5227/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [44, 59, 68, 74, 36, 29, 0], ⟨467, true, (18867/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 25, 70, 26, 82, 14, 77], ⟨16, true, (64033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [44, 23, 73, 38, 70, 58, 18], ⟨678, true, (60657/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [38, 56, 4, 74, 33, 54, 18], ⟨689, true, (38517/250000)⟩⟩, ⟨.polynomial 35, [6, 2, 66], ⟨13, true, (188473/500000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (188473/500000)⟩, ⟨689, true, (38517/250000)⟩, ⟨678, true, (60657/500000)⟩, ⟨16, true, (64033/500000)⟩, ⟨467, true, (18867/100000)⟩, ⟨468, true, (5227/50000)⟩, ⟨267, true, (5863/40000)⟩, ⟨36, true, (3897/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [82, 3, 8], ⟨15, true, (188473/500000)⟩⟩, ⟨.polynomial 0, [55, 83, 4], ⟨156, false, (109731/250000)⟩⟩, ⟨.polynomial 41, [78, 8, 60], ⟨127, true, (13303/40000)⟩⟩, ⟨.polynomial 56, [79, 12, 28], ⟨128, true, (81689/200000)⟩⟩, ⟨.polynomial 42, [13, 78, 5], ⟨289, true, (212091/500000)⟩⟩, ⟨.polynomial 43, [75, 70, 9], ⟨346, true, (37467/100000)⟩⟩, ⟨.polynomial 44, [71, 70, 8], ⟨368, true, (153657/500000)⟩⟩, ⟨.polynomial 45, [91, 10, 7, 89, 61], ⟨36, true, (77947/500000)⟩⟩]
def state39 : List Endpoint := [⟨36, true, (77947/500000)⟩, ⟨368, true, (153657/500000)⟩, ⟨346, true, (37467/100000)⟩, ⟨289, true, (212091/500000)⟩, ⟨128, true, (81689/200000)⟩, ⟨127, true, (13303/40000)⟩, ⟨156, false, (109731/250000)⟩, ⟨15, true, (188473/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 46, [80, 18, 77, 76, 53], ⟨358, true, (110953/1000000)⟩⟩, ⟨.polynomial 48, [8, 76, 12, 77, 64], ⟨156, true, (77947/500000)⟩⟩, ⟨.polynomial 8, [78, 67, 77, 69, 8], ⟨139, true, (32983/250000)⟩⟩, ⟨.polynomial 57, [89, 53, 7, 80, 54], ⟨248, true, (53813/500000)⟩⟩, ⟨.polynomial 49, [41, 99, 86, 96, 25, 94, 65], ⟨236, true, (5281/31250)⟩⟩, ⟨.polynomial 12, [80, 29, 70, 97, 2, 95, 67], ⟨369, true, (142163/1000000)⟩⟩, ⟨.polynomial 15, [82, 87, 74, 93, 5, 11, 57], ⟨257, true, (158037/1000000)⟩⟩, ⟨.polynomial 50, [86, 89, 82, 27, 9, 90, 63], ⟨146, true, (175497/1000000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (175497/1000000)⟩, ⟨257, true, (158037/1000000)⟩, ⟨369, true, (142163/1000000)⟩, ⟨236, true, (5281/31250)⟩, ⟨248, true, (53813/500000)⟩, ⟨139, true, (32983/250000)⟩, ⟨156, true, (77947/500000)⟩, ⟨358, true, (110953/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, true, (175497/1000000)⟩, ⟨257, true, (158037/1000000)⟩, ⟨369, true, (142163/1000000)⟩, ⟨236, true, (5281/31250)⟩, ⟨248, true, (53813/500000)⟩, ⟨139, true, (32983/250000)⟩, ⟨156, true, (77947/500000)⟩, ⟨358, true, (110953/1000000)⟩, ⟨36, true, (77947/500000)⟩, ⟨368, true, (153657/500000)⟩, ⟨346, true, (37467/100000)⟩, ⟨289, true, (212091/500000)⟩, ⟨127, true, (13303/40000)⟩, ⟨16, true, (64033/500000)⟩, ⟨138, true, (388571/1000000)⟩, ⟨259, true, (25213/62500)⟩, ⟨123, true, (354981/1000000)⟩, ⟨234, true, (80083/250000)⟩, ⟨578, true, (97849/1000000)⟩, ⟨27, true, (103827/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 19, 26, 27, 30, 31, 35, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [46, 11, 9, 54, 14, 53, 28], ⟨168, true, (138337/1000000)⟩⟩, ⟨.polynomial 18, [67, 47, 62, 17, 65, 48, 36], ⟨256, true, (149129/1000000)⟩⟩, ⟨.polynomial 20, [0, 7, 55, 49, 17, 48, 32], ⟨569, true, (40323/250000)⟩⟩, ⟨.polynomial 59, [20, 42, 59, 10, 19, 45, 28], ⟨258, true, (49261/250000)⟩⟩, ⟨.polynomial 60, [71, 22, 67, 56, 70, 47, 35], ⟨78, true, (98953/1000000)⟩⟩, ⟨.polynomial 23, [55, 57, 61, 48, 21, 45, 37], ⟨178, true, (8103/40000)⟩⟩, ⟨.polynomial 24, [14, 19, 52], ⟨13, true, (1178/3125)⟩⟩, ⟨.polynomial 61, [69, 2, 50], ⟨38, true, (284953/1000000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (284953/1000000)⟩, ⟨13, true, (1178/3125)⟩, ⟨178, true, (8103/40000)⟩, ⟨78, true, (98953/1000000)⟩, ⟨258, true, (49261/250000)⟩, ⟨569, true, (40323/250000)⟩, ⟨256, true, (149129/1000000)⟩, ⟨168, true, (138337/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [69, 21, 14], ⟨15, true, (1178/3125)⟩⟩, ⟨.polynomial 25, [70, 68, 6], ⟨59, true, (86823/250000)⟩⟩, ⟨.polynomial 55, [13, 65, 56], ⟨123, true, (22187/62500)⟩⟩, ⟨.polynomial 27, [14, 64, 13], ⟨239, true, (80831/200000)⟩⟩, ⟨.polynomial 29, [10, 65, 9], ⟨259, true, (403421/1000000)⟩⟩, ⟨.polynomial 32, [58, 56, 7], ⟨138, true, (15543/40000)⟩⟩, ⟨.polynomial 33, [23, 43], ⟨268, true, (44279/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [50, 61, 28, 23, 6, 62], ⟨156, true, (19487/125000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (19487/125000)⟩, ⟨268, true, (44279/250000)⟩, ⟨138, true, (15543/40000)⟩, ⟨259, true, (403421/1000000)⟩, ⟨239, true, (80831/200000)⟩, ⟨123, true, (22187/62500)⟩, ⟨59, true, (86823/250000)⟩, ⟨15, true, (1178/3125)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [50, 0, 29, 77, 79, 9], ⟨36, true, (19487/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [51, 1, 30, 78, 36, 18, 29], ⟨267, true, (146579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 64, 73, 21, 22, 66, 40], ⟨468, true, (104541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [48, 62, 71, 77, 40, 29, 0], ⟨467, true, (188673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 22, 73, 23, 85, 13, 80], ⟨16, true, (128071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [48, 21, 76, 42, 73, 61, 15], ⟨678, true, (24263/200000)⟩⟩, ⟨.polynomial 35, [5, 1, 68], ⟨13, true, (376967/1000000)⟩⟩, ⟨.polynomial 0, [84, 2, 7], ⟨15, true, (376967/1000000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (376967/1000000)⟩, ⟨13, true, (376967/1000000)⟩, ⟨678, true, (24263/200000)⟩, ⟨16, true, (128071/1000000)⟩, ⟨467, true, (188673/1000000)⟩, ⟨468, true, (104541/1000000)⟩, ⟨267, true, (146579/1000000)⟩, ⟨36, true, (19487/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨15, true, (376967/1000000)⟩, ⟨13, true, (376967/1000000)⟩, ⟨678, true, (24263/200000)⟩, ⟨16, true, (128071/1000000)⟩, ⟨467, true, (188673/1000000)⟩, ⟨468, true, (104541/1000000)⟩, ⟨267, true, (146579/1000000)⟩, ⟨268, true, (44279/250000)⟩, ⟨138, true, (15543/40000)⟩, ⟨259, true, (403421/1000000)⟩, ⟨239, true, (80831/200000)⟩, ⟨123, true, (22187/62500)⟩, ⟨59, true, (86823/250000)⟩, ⟨38, true, (284953/1000000)⟩, ⟨258, true, (49261/250000)⟩, ⟨168, true, (138337/1000000)⟩, ⟨369, true, (142163/1000000)⟩, ⟨27, true, (103827/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨246, true, (45299/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 20, 23, 26, 43, 44, 45, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 0, [29, 52, 3], ⟨156, false, (438919/1000000)⟩⟩, ⟨.polynomial 41, [48, 7, 33], ⟨127, true, (332579/1000000)⟩⟩, ⟨.polynomial 56, [49, 9, 17], ⟨128, true, (408453/1000000)⟩⟩, ⟨.polynomial 43, [46, 42, 7], ⟨346, true, (374673/1000000)⟩⟩, ⟨.polynomial 45, [57, 7, 5, 56, 33], ⟨36, true, (155901/1000000)⟩⟩, ⟨.polynomial 46, [49, 13, 47, 46, 27], ⟨358, true, (55477/500000)⟩⟩, ⟨.polynomial 48, [6, 46, 9, 47, 36], ⟨156, true, (155901/1000000)⟩⟩, ⟨.polynomial 8, [48, 38, 47, 40, 6], ⟨139, true, (65967/500000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (65967/500000)⟩, ⟨156, true, (155901/1000000)⟩, ⟨358, true, (55477/500000)⟩, ⟨36, true, (155901/1000000)⟩, ⟨346, true, (374673/1000000)⟩, ⟨128, true, (408453/1000000)⟩, ⟨127, true, (332579/1000000)⟩, ⟨156, false, (438919/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [24, 64, 54, 61, 18, 60, 36], ⟨236, true, (33799/200000)⟩⟩, ⟨.polynomial 12, [49, 21, 40, 62, 1, 61, 38], ⟨369, true, (28433/200000)⟩⟩, ⟨.polynomial 62, [44, 64, 7, 62, 24, 13, 33], ⟨68, true, (20841/200000)⟩⟩, ⟨.polynomial 15, [52, 56, 45, 60, 5, 9, 31], ⟨257, true, (79019/500000)⟩⟩, ⟨.polynomial 18, [68, 52, 64, 23, 66, 53, 42], ⟨256, true, (149131/1000000)⟩⟩, ⟨.polynomial 20, [0, 5, 59, 54, 22, 53, 39], ⟨569, true, (80647/500000)⟩⟩, ⟨.polynomial 24, [9, 17, 54], ⟨13, true, (94243/250000)⟩⟩, ⟨.polynomial 54, [67, 18, 8], ⟨15, true, (94243/250000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (94243/250000)⟩, ⟨13, true, (94243/250000)⟩, ⟨569, true, (80647/500000)⟩, ⟨256, true, (149131/1000000)⟩, ⟨257, true, (79019/500000)⟩, ⟨68, true, (20841/200000)⟩, ⟨369, true, (28433/200000)⟩, ⟨236, true, (33799/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 25, [68, 66, 2], ⟨59, true, (173647/500000)⟩⟩, ⟨.polynomial 27, [8, 63, 7], ⟨239, true, (1263/3125)⟩⟩, ⟨.polynomial 29, [5, 64, 4], ⟨259, true, (16137/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [49, 59, 22, 14, 3, 60], ⟨156, true, (77951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [49, 0, 23, 72, 73, 5], ⟨36, true, (77951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 1, 24, 73, 38, 9, 19], ⟨267, true, (7329/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,6, true⟩, [47, 60, 67, 71, 76, 1, 11], ⟨67, true, (108901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [48, 61, 68, 72, 42, 19, 28], ⟨467, true, (94337/500000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (94337/500000)⟩, ⟨67, true, (108901/1000000)⟩, ⟨267, true, (7329/50000)⟩, ⟨36, true, (77951/500000)⟩, ⟨156, true, (77951/500000)⟩, ⟨259, true, (16137/40000)⟩, ⟨239, true, (1263/3125)⟩, ⟨59, true, (173647/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨467, true, (94337/500000)⟩, ⟨67, true, (108901/1000000)⟩, ⟨267, true, (7329/50000)⟩, ⟨36, true, (77951/500000)⟩, ⟨259, true, (16137/40000)⟩, ⟨239, true, (1263/3125)⟩, ⟨59, true, (173647/500000)⟩, ⟨13, true, (94243/250000)⟩, ⟨256, true, (149131/1000000)⟩, ⟨369, true, (28433/200000)⟩, ⟨236, true, (33799/200000)⟩, ⟨139, true, (65967/500000)⟩, ⟨678, true, (24263/200000)⟩, ⟨38, true, (284953/1000000)⟩, ⟨57, true, (53131/200000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 5, 6, 7, 9, 11, 14, 15, 16, 26, 37, 42, 45, 48, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [16, 9, 34, 10, 41, 7, 38], ⟨16, true, (16009/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [17, 10, 35, 11, 19, 16], ⟨346, false, (692867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [0, 2, 30, 34, 13, 27, 23], ⟨179, true, (51801/500000)⟩⟩, ⟨.polynomial 35, [6, 2, 32], ⟨13, true, (188487/500000)⟩⟩, ⟨.polynomial 63, [3, 5, 26], ⟨17, true, (329973/1000000)⟩⟩, ⟨.polynomial 45, [45, 4, 1, 44, 25], ⟨36, true, (155903/1000000)⟩⟩, ⟨.polynomial 49, [15, 48, 40, 46, 11, 45, 25], ⟨236, true, (42249/250000)⟩⟩, ⟨.polynomial 64, [29, 13, 4, 46, 28, 21, 27], ⟨679, true, (10097/100000)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (10097/100000)⟩, ⟨236, true, (42249/250000)⟩, ⟨36, true, (155903/1000000)⟩, ⟨17, true, (329973/1000000)⟩, ⟨13, true, (188487/500000)⟩, ⟨179, true, (51801/500000)⟩, ⟨346, false, (692867/1000000)⟩, ⟨16, true, (16009/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [16, 19, 42, 38, 12, 37, 25], ⟨569, true, (32259/200000)⟩⟩, ⟨.polynomial 24, [3, 8, 38], ⟨13, true, (15079/40000)⟩⟩, ⟨.polynomial 25, [49, 47, 1], ⟨59, true, (69459/200000)⟩⟩, ⟨.polynomial 29, [19, 45, 2], ⟨259, true, (201713/500000)⟩⟩, ⟨.polynomial 65, [14, 46, 4], ⟨279, true, (6811/20000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [29, 22, 47, 6, 54, 3, 51], ⟨16, true, (128073/1000000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (128073/1000000)⟩, ⟨279, true, (6811/20000)⟩, ⟨259, true, (201713/500000)⟩, ⟨59, true, (69459/200000)⟩, ⟨13, true, (15079/40000)⟩, ⟨569, true, (32259/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-284953/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-15079/40000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-69459/200000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-201713/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-128073/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-329973/1000000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-24263/200000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-6811/20000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (284953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((284953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (15079/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((15079/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (69459/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((69459/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (201713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((201713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (128073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((128073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (329973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((329973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (24263/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((24263/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (6811/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((6811/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((28851/200000),(161303/1000000)), ((130711/1000000),(155191/1000000)), ((4791/6250),(386043/500000)), ((80459/100000),(814249/1000000)), ((4791/6250),(386043/500000)), ((185879/250000),(171149/200000)), ((220397/1000000),(234269/1000000)), ((240947/500000),(500889/1000000)), ((244133/500000),(770531/1000000)), ((28851/200000),(87221/250000)), ((919837/1000000),1), ((406201/1000000),(20793/50000)), ((130711/1000000),(19523/125000)), ((870199/1000000),1)]

def box0 : Box := [((31/251),(279/625)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((702049/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(473069/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(12467/100000)⟩, ⟨1,0,false,(279/625)⟩, ⟨2,12,false,(480263/1000000)⟩, ⟨3,1,false,(48971/125000)⟩, ⟨3,2,true,(76029/125000)⟩, ⟨3,11,true,(370523/1000000)⟩, ⟨4,12,false,(473069/1000000)⟩, ⟨5,2,false,(204049/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(279/625)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((295557/500000),(871191/1000000)), ((42823/250000),(378621/1000000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(473069/1000000)), ((369407/500000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(151977/250000)⟩, ⟨5,10,true,(879949/1000000)⟩, ⟨6,4,false,(1691/2000)⟩, ⟨7,5,false,(871191/1000000)⟩, ⟨7,13,true,(369407/500000)⟩, ⟨8,6,true,(42823/250000)⟩, ⟨9,5,true,(295557/500000)⟩, ⟨9,6,false,(378621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(6567/20000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((539213/1000000),(1691/2000)), ((295557/500000),(871191/1000000)), ((42823/250000),(16443/50000)), ((88279/250000),(114883/200000)), ((220663/500000),(204049/250000)), ((134259/1000000),(428933/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(473069/1000000)), ((369407/500000),1)]
def cutGroup2 : List Cut := [⟨9,7,false,(114883/200000)⟩, ⟨10,9,true,(134259/1000000)⟩, ⟨11,8,false,(204049/250000)⟩, ⟨12,8,true,(220663/500000)⟩, ⟨13,9,false,(428933/1000000)⟩, ⟨14,0,false,(6567/20000)⟩, ⟨14,4,true,(539213/1000000)⟩, ⟨14,6,false,(16443/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(6567/20000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(871191/1000000)), ((539213/1000000),(1691/2000)), ((151977/250000),(871191/1000000)), ((43301/200000),(16443/50000)), ((411071/1000000),(114883/200000)), ((92811/200000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(396827/1000000)), ((369407/500000),1)]
def cutGroup3 : List Cut := [⟨14,7,true,(411071/1000000)⟩, ⟨15,6,true,(43301/200000)⟩, ⟨15,12,false,(396827/1000000)⟩, ⟨16,8,true,(461527/1000000)⟩, ⟨16,9,false,(12629/31250)⟩, ⟨17,8,true,(92811/200000)⟩, ⟨18,3,false,(871191/1000000)⟩, ⟨18,5,true,(151977/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(6567/20000)), ((31801/250000),(48971/125000)), ((76029/125000),(814249/1000000)), ((151977/250000),(865363/1000000)), ((539213/1000000),(814249/1000000)), ((151977/250000),(865363/1000000)), ((43301/200000),(16443/50000)), ((411071/1000000),(114883/200000)), ((92811/200000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31801/250000),(396827/1000000)), ((369407/500000),1)]
def cutGroup4 : List Cut := [⟨19,4,false,(204049/250000)⟩, ⟨20,0,true,(134259/1000000)⟩, ⟨21,2,false,(814249/1000000)⟩, ⟨22,4,false,(814249/1000000)⟩, ⟨23,3,false,(865363/1000000)⟩, ⟨24,5,false,(865363/1000000)⟩, ⟨25,12,true,(31801/250000)⟩, ⟨26,1,true,(31801/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((67681/500000),(6567/20000)), ((127397/1000000),(329523/1000000)), ((76029/125000),(814249/1000000)), ((151977/250000),(814249/1000000)), ((151977/250000),(814249/1000000)), ((7791/12500),(865363/1000000)), ((43301/200000),(16443/50000)), ((411071/1000000),(114883/200000)), ((92811/200000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((127397/1000000),(396827/1000000)), ((369407/500000),1)]
def cutGroup5 : List Cut := [⟨27,5,true,(7791/12500)⟩, ⟨28,3,false,(814249/1000000)⟩, ⟨28,4,true,(151977/250000)⟩, ⟨29,1,false,(182023/500000)⟩, ⟨30,0,true,(67681/500000)⟩, ⟨31,1,true,(127397/1000000)⟩, ⟨32,12,true,(127397/1000000)⟩, ⟨3,1,false,(329523/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67681/500000),(6567/20000)), ((127397/1000000),(329523/1000000)), ((612123/1000000),(386043/500000)), ((645967/1000000),(814249/1000000)), ((151977/250000),(404289/500000)), ((7791/12500),(863473/1000000)), ((43301/200000),(16443/50000)), ((411071/1000000),(114883/200000)), ((92811/200000),(204049/250000)), ((134259/1000000),(12629/31250)), ((919837/1000000),1), ((406201/1000000),(574483/1000000)), ((127397/1000000),(396827/1000000)), ((369407/500000),1)]
def cutGroup6 : List Cut := [⟨3,2,true,(612123/1000000)⟩, ⟨3,11,true,(406201/1000000)⟩, ⟨5,2,false,(386043/500000)⟩, ⟨5,3,true,(645967/1000000)⟩, ⟨5,10,true,(919837/1000000)⟩, ⟨5,11,false,(574483/1000000)⟩, ⟨6,4,false,(404289/500000)⟩, ⟨7,5,false,(863473/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67681/500000),(6567/20000)), ((127397/1000000),(329523/1000000)), ((618799/1000000),(386043/500000)), ((645967/1000000),(814249/1000000)), ((151977/250000),(404289/500000)), ((369327/500000),(863473/1000000)), ((43301/200000),(296817/1000000)), ((411071/1000000),(500889/1000000)), ((92811/200000),(770531/1000000)), ((28851/200000),(398091/1000000)), ((919837/1000000),1), ((406201/1000000),(574483/1000000)), ((127397/1000000),(396827/1000000)), ((797651/1000000),1)]
def cutGroup7 : List Cut := [⟨7,13,true,(797651/1000000)⟩, ⟨9,2,true,(618799/1000000)⟩, ⟨9,5,true,(369327/500000)⟩, ⟨9,6,false,(296817/1000000)⟩, ⟨9,7,false,(500889/1000000)⟩, ⟨10,9,true,(28851/200000)⟩, ⟨33,8,false,(770531/1000000)⟩, ⟨13,9,false,(398091/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((67681/500000),(161303/1000000)), ((127397/1000000),(155191/1000000)), ((618799/1000000),(386043/500000)), ((645967/1000000),(814249/1000000)), ((4791/6250),(404289/500000)), ((369327/500000),(863473/1000000)), ((220397/1000000),(234269/1000000)), ((240947/500000),(500889/1000000)), ((92811/200000),(770531/1000000)), ((28851/200000),(398091/1000000)), ((919837/1000000),1), ((406201/1000000),(574483/1000000)), ((127397/1000000),(19523/125000)), ((797651/1000000),1)]
def cutGroup8 : List Cut := [⟨14,0,false,(161303/1000000)⟩, ⟨14,4,true,(4791/6250)⟩, ⟨14,6,false,(234269/1000000)⟩, ⟨14,7,true,(240947/500000)⟩, ⟨34,12,false,(161391/500000)⟩, ⟨15,1,false,(155191/1000000)⟩, ⟨15,6,true,(220397/1000000)⟩, ⟨15,12,false,(19523/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((28851/200000),(161303/1000000)), ((127397/1000000),(155191/1000000)), ((4791/6250),(386043/500000)), ((80459/100000),(814249/1000000)), ((4791/6250),(386043/500000)), ((369327/500000),(863473/1000000)), ((220397/1000000),(234269/1000000)), ((240947/500000),(500889/1000000)), ((244133/500000),(770531/1000000)), ((28851/200000),(87221/250000)), ((919837/1000000),1), ((406201/1000000),(20793/50000)), ((127397/1000000),(19523/125000)), ((870199/1000000),1)]
def cutGroup9 : List Cut := [⟨15,13,true,(870199/1000000)⟩, ⟨16,8,true,(244133/500000)⟩, ⟨16,9,false,(87221/250000)⟩, ⟨19,2,true,(4791/6250)⟩, ⟨19,4,false,(386043/500000)⟩, ⟨20,0,true,(28851/200000)⟩, ⟨21,3,true,(80459/100000)⟩, ⟨21,11,false,(20793/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨24,5,false,(171149/200000)⟩, ⟨25,5,true,(369853/500000)⟩, ⟨25,12,true,(130711/1000000)⟩, ⟨26,1,true,(130711/1000000)⟩, ⟨26,5,true,(185879/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor28.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor28 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_false p hbox hs hstate48


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmpp
