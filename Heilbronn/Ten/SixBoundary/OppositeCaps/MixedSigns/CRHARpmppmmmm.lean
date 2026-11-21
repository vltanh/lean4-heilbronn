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

/-! The scalar contradiction of the HA/CR route Rpmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmmm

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

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,9) true (10468752189/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10468752189/12600200000))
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
    cap_seed hs (0,2,8) true (2844888339049/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2844888339049/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (-1,[167, 28]), (1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 1 8 0 2 5 6
def clause : Clause := [[(-1,[25, 168]), (1,[256, 18]), (-1,[56, 128]), (-1,[26, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(1,[28, 578]), (-1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [[(-1,[12, 278]), (1,[27, 128]), (-1,[28, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨2,3,1,6,8⟩
def clause : Clause := [[(-1,[123, 268]), (1,[236, 128]), (-1,[238, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    signed_clause hs C25.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 53, 59, 58, 13], ⟨25, true, (41819/200000)⟩⟩, ⟨.polynomial 1, [44, 28, 39, 32, 9], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 2, [42, 29, 40, 30, 10], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 3, [50, 21, 38, 31, 8], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 4, [42, 29, 40, 31, 12], ⟨168, true, (68553/500000)⟩⟩, ⟨.polynomial 5, [48, 23, 40, 27, 10], ⟨149, true, (103437/1000000)⟩⟩, ⟨.polynomial 6, [57, 39, 55, 42, 21], ⟨178, true, (174941/1000000)⟩⟩, ⟨.polynomial 7, [48, 26, 43, 28, 11], ⟨148, true, (40299/250000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (40299/250000)⟩, ⟨178, true, (174941/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨168, true, (68553/500000)⟩, ⟨139, true, (210237/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨25, true, (41819/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 62, 35, 7, 46, 66, 19], ⟨236, true, (71707/500000)⟩⟩, ⟨.polynomial 9, [1, 8, 45, 65, 50, 64, 16], ⟨58, true, (1061/4000)⟩⟩, ⟨.polynomial 10, [54, 62, 32, 71, 53, 64, 15], ⟨46, true, (95183/1000000)⟩⟩, ⟨.polynomial 11, [30, 72, 47, 65, 50, 63, 16], ⟨68, true, (137203/1000000)⟩⟩, ⟨.polynomial 12, [50, 61, 28, 72, 49, 0, 22], ⟨267, true, (96781/1000000)⟩⟩, ⟨.polynomial 13, [45, 50, 35, 59, 41, 55, 15], ⟨257, true, (54309/500000)⟩⟩, ⟨.polynomial 14, [47, 71, 63, 61, 74, 40, 15], ⟨27, true, (112813/1000000)⟩⟩, ⟨.polynomial 15, [69, 11, 65, 43, 68, 42, 29], ⟨569, true, (5743/40000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (5743/40000)⟩, ⟨27, true, (112813/1000000)⟩, ⟨257, true, (54309/500000)⟩, ⟨267, true, (96781/1000000)⟩, ⟨68, true, (137203/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨58, true, (1061/4000)⟩, ⟨236, true, (71707/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 11, 70, 52, 77, 35, 26], ⟨256, true, (154181/1000000)⟩⟩, ⟨.polynomial 17, [49, 10, 39, 40, 45, 37, 19], ⟨578, true, (18791/200000)⟩⟩, ⟨.polynomial 18, [3, 67, 51], ⟨28, true, (298813/1000000)⟩⟩, ⟨.polynomial 19, [73, 69, 3], ⟨59, true, (13183/40000)⟩⟩, ⟨.polynomial 20, [72, 8, 15], ⟨18, true, (367309/1000000)⟩⟩, ⟨.polynomial 21, [12, 59, 48], ⟨123, true, (164707/500000)⟩⟩, ⟨.polynomial 22, [5, 60, 19], ⟨125, true, (46447/125000)⟩⟩, ⟨.polynomial 23, [9, 56, 5], ⟨258, true, (295573/1000000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (295573/1000000)⟩, ⟨125, true, (46447/125000)⟩, ⟨123, true, (164707/500000)⟩, ⟨18, true, (367309/1000000)⟩, ⟨59, true, (13183/40000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨578, true, (18791/200000)⟩, ⟨256, true, (154181/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 11, 40], ⟨127, true, (282781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [40, 58, 74, 10, 87, 28], ⟨127, false, (520793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [41, 59, 75, 11, 82, 70, 47], ⟨457, true, (30529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [42, 60, 76, 12, 17, 3], ⟨578, true, (100833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [43, 61, 77, 13, 7, 64], ⟨178, true, (190819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [41, 27, 81, 18, 92, 77, 7], ⟨236, true, (2279/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [41, 27, 82, 84, 15, 16, 5], ⟨267, true, (2679/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [42, 28, 83, 85, 12, 7, 67], ⟨268, true, (176163/500000)⟩⟩]
def state3 : List Endpoint := [⟨268, true, (176163/500000)⟩, ⟨267, true, (2679/20000)⟩, ⟨236, true, (2279/15625)⟩, ⟨178, true, (190819/1000000)⟩, ⟨578, true, (100833/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨127, true, (282781/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [43, 29, 84, 86, 81, 4, 3], ⟨678, true, (107887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [41, 60, 71, 3, 10, 61], ⟨156, true, (25399/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [40, 54, 67, 76, 95, 23, 22], ⟨67, true, (6221/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [9, 51, 4, 73, 79, 57, 8], ⟨456, true, (131679/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [10, 52, 5, 74, 72, 7], ⟨168, true, (31601/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [40, 0, 5, 75, 15, 82], ⟨236, true, (148583/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [41, 1, 6, 76, 41], ⟨168, false, (98501/250000)⟩⟩, ⟨.polynomial 25, [55, 6], ⟨128, true, (707737/1000000)⟩⟩]
def state4 : List Endpoint := [⟨128, true, (707737/1000000)⟩, ⟨168, false, (98501/250000)⟩, ⟨236, true, (148583/1000000)⟩, ⟨168, true, (31601/200000)⟩, ⟨456, true, (131679/1000000)⟩, ⟨67, true, (6221/62500)⟩, ⟨156, true, (25399/200000)⟩, ⟨678, true, (107887/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨128, true, (707737/1000000)⟩, ⟨168, false, (98501/250000)⟩, ⟨236, true, (148583/1000000)⟩, ⟨456, true, (131679/1000000)⟩, ⟨67, true, (6221/62500)⟩, ⟨156, true, (25399/200000)⟩, ⟨678, true, (107887/1000000)⟩, ⟨268, true, (176163/500000)⟩, ⟨267, true, (2679/20000)⟩, ⟨178, true, (190819/1000000)⟩, ⟨578, true, (100833/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨59, true, (13183/40000)⟩, ⟨256, true, (154181/1000000)⟩, ⟨257, true, (54309/500000)⟩, ⟨58, true, (1061/4000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 20, 23, 26, 30, 34, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 73, 74, 75, 78, 81, 82, 83, 84, 85, 86, 89, 90, 92, 94, 96, 98, 99, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [58, 57, 5], ⟨15, true, (62599/200000)⟩⟩, ⟨.polynomial 27, [58, 5, 32], ⟨17, true, (8923/31250)⟩⟩, ⟨.polynomial 28, [4, 50, 43], ⟨123, true, (334583/1000000)⟩⟩, ⟨.polynomial 29, [17, 51, 8], ⟨125, true, (11693/31250)⟩⟩, ⟨.polynomial 30, [19, 49, 14], ⟨258, true, (302451/1000000)⟩⟩, ⟨.polynomial 31, [53, 13, 36], ⟨127, true, (6399/20000)⟩⟩, ⟨.polynomial 32, [26, 0, 51], ⟨178, false, (21319/50000)⟩⟩, ⟨.polynomial 33, [46, 45, 13], ⟨368, true, (293887/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (293887/1000000)⟩, ⟨178, false, (21319/50000)⟩, ⟨127, true, (6399/20000)⟩, ⟨258, true, (302451/1000000)⟩, ⟨125, true, (11693/31250)⟩, ⟨123, true, (334583/1000000)⟩, ⟨17, true, (8923/31250)⟩, ⟨15, true, (62599/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [72, 21, 69, 68, 36], ⟨25, true, (53689/250000)⟩⟩, ⟨.polynomial 2, [5, 50, 57, 51, 34], ⟨156, true, (63681/500000)⟩⟩, ⟨.polynomial 3, [7, 43, 57, 52, 32], ⟨139, true, (54123/250000)⟩⟩, ⟨.polynomial 34, [59, 20, 11, 42, 23], ⟨168, true, (80229/500000)⟩⟩, ⟨.polynomial 35, [60, 4, 19, 53, 13], ⟨236, true, (15253/100000)⟩⟩, ⟨.polynomial 36, [11, 58, 68, 7, 6], ⟨27, true, (26413/200000)⟩⟩, ⟨.polynomial 37, [30, 59, 69, 9, 44], ⟨578, true, (10207/100000)⟩⟩, ⟨.polynomial 7, [64, 49, 15, 51, 36], ⟨148, true, (81371/500000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (81371/500000)⟩, ⟨578, true, (10207/100000)⟩, ⟨27, true, (26413/200000)⟩, ⟨236, true, (15253/100000)⟩, ⟨168, true, (80229/500000)⟩, ⟨139, true, (54123/250000)⟩, ⟨156, true, (63681/500000)⟩, ⟨25, true, (53689/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 9, [0, 7, 16, 75, 65, 15, 40], ⟨58, true, (140111/500000)⟩⟩, ⟨.polynomial 11, [51, 79, 17, 75, 12, 74, 39], ⟨68, true, (141389/1000000)⟩⟩, ⟨.polynomial 38, [77, 66, 21, 81, 76, 69, 40], ⟨46, true, (96171/1000000)⟩⟩, ⟨.polynomial 39, [2, 65, 51, 81, 32, 26, 45], ⟨256, true, (2151/12500)⟩⟩, ⟨.polynomial 15, [78, 9, 76, 62, 33, 61, 49], ⟨569, true, (151583/1000000)⟩⟩, ⟨.polynomial 40, [73, 61, 32, 18, 71, 63, 40], ⟨257, true, (60621/500000)⟩⟩, ⟨.polynomial 18, [8, 77, 67], ⟨28, true, (63613/200000)⟩⟩, ⟨.polynomial 19, [81, 79, 2], ⟨59, true, (337583/1000000)⟩⟩]
def state7 : List Endpoint := [⟨59, true, (337583/1000000)⟩, ⟨28, true, (63613/200000)⟩, ⟨257, true, (60621/500000)⟩, ⟨569, true, (151583/1000000)⟩, ⟨256, true, (2151/12500)⟩, ⟨46, true, (96171/1000000)⟩, ⟨68, true, (141389/1000000)⟩, ⟨58, true, (140111/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [81, 6, 12], ⟨18, true, (394847/1000000)⟩⟩, ⟨.polynomial 21, [12, 73, 66], ⟨123, true, (33853/100000)⟩⟩, ⟨.polynomial 22, [6, 74, 16], ⟨125, true, (196221/500000)⟩⟩, ⟨.polynomial 23, [5, 72, 12], ⟨258, true, (39539/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [58, 73, 83, 14, 11, 0], ⟨578, true, (53627/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [59, 74, 84, 15, 4, 29], ⟨178, true, (1239/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [57, 20, 87, 88, 16, 8, 24], ⟨267, true, (15133/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [58, 21, 88, 89, 8, 3, 31], ⟨268, true, (185903/500000)⟩⟩]
def state8 : List Endpoint := [⟨268, true, (185903/500000)⟩, ⟨267, true, (15133/100000)⟩, ⟨178, true, (1239/6250)⟩, ⟨578, true, (53627/500000)⟩, ⟨258, true, (39539/125000)⟩, ⟨125, true, (196221/500000)⟩, ⟨123, true, (33853/100000)⟩, ⟨18, true, (394847/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨268, true, (185903/500000)⟩, ⟨267, true, (15133/100000)⟩, ⟨178, true, (1239/6250)⟩, ⟨578, true, (53627/500000)⟩, ⟨125, true, (196221/500000)⟩, ⟨123, true, (33853/100000)⟩, ⟨59, true, (337583/1000000)⟩, ⟨257, true, (60621/500000)⟩, ⟨256, true, (2151/12500)⟩, ⟨46, true, (96171/1000000)⟩, ⟨68, true, (141389/1000000)⟩, ⟨58, true, (140111/500000)⟩, ⟨236, true, (15253/100000)⟩, ⟨156, true, (63681/500000)⟩, ⟨128, true, (707737/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 8, 10, 12, 13, 14, 15, 19, 22, 32, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [27, 13, 57, 58, 55, 3, 2], ⟨678, true, (54919/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [26, 42, 49, 13, 5, 43], ⟨156, true, (8121/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [25, 37, 47, 52, 64, 11, 12], ⟨67, true, (20053/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [19, 34, 4, 51, 55, 40, 18], ⟨456, true, (65863/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [20, 35, 5, 52, 18, 6], ⟨168, true, (161783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [25, 0, 5, 53, 10, 58], ⟨236, true, (80133/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [26, 1, 6, 54, 26], ⟨168, false, (93631/250000)⟩⟩, ⟨.polynomial 25, [38, 6], ⟨128, true, (88711/125000)⟩⟩]
def state9 : List Endpoint := [⟨128, true, (88711/125000)⟩, ⟨168, false, (93631/250000)⟩, ⟨236, true, (80133/500000)⟩, ⟨168, true, (161783/1000000)⟩, ⟨456, true, (65863/500000)⟩, ⟨67, true, (20053/200000)⟩, ⟨156, true, (8121/62500)⟩, ⟨678, true, (54919/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [66, 65, 6], ⟨15, true, (9873/31250)⟩⟩, ⟨.polynomial 27, [66, 6, 40], ⟨17, true, (57253/200000)⟩⟩, ⟨.polynomial 28, [4, 58, 51], ⟨123, true, (173133/500000)⟩⟩, ⟨.polynomial 29, [19, 59, 9], ⟨125, true, (49377/125000)⟩⟩, ⟨.polynomial 30, [19, 57, 15], ⟨258, true, (40187/125000)⟩⟩, ⟨.polynomial 31, [61, 14, 44], ⟨127, true, (33733/100000)⟩⟩, ⟨.polynomial 32, [34, 0, 59], ⟨178, false, (409/1000)⟩⟩, ⟨.polynomial 33, [54, 53, 14], ⟨368, true, (147919/500000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (147919/500000)⟩, ⟨178, false, (409/1000)⟩, ⟨127, true, (33733/100000)⟩, ⟨258, true, (40187/125000)⟩, ⟨125, true, (49377/125000)⟩, ⟨123, true, (173133/500000)⟩, ⟨17, true, (57253/200000)⟩, ⟨15, true, (9873/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [80, 22, 77, 76, 44], ⟨25, true, (215653/1000000)⟩⟩, ⟨.polynomial 2, [5, 58, 65, 59, 42], ⟨156, true, (65149/500000)⟩⟩, ⟨.polynomial 3, [7, 51, 65, 60, 40], ⟨139, true, (217807/1000000)⟩⟩, ⟨.polynomial 34, [67, 21, 11, 50, 35], ⟨168, true, (40533/250000)⟩⟩, ⟨.polynomial 35, [68, 4, 20, 61, 13], ⟨236, true, (82893/500000)⟩⟩, ⟨.polynomial 36, [11, 66, 76, 7, 6], ⟨27, true, (28359/200000)⟩⟩, ⟨.polynomial 37, [33, 67, 77, 9, 52], ⟨578, true, (54093/500000)⟩⟩, ⟨.polynomial 7, [72, 57, 15, 59, 44], ⟨148, true, (81481/500000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (81481/500000)⟩, ⟨578, true, (54093/500000)⟩, ⟨27, true, (28359/200000)⟩, ⟨236, true, (82893/500000)⟩, ⟨168, true, (40533/250000)⟩, ⟨139, true, (217807/1000000)⟩, ⟨156, true, (65149/500000)⟩, ⟨25, true, (215653/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [0, 7, 16, 83, 73, 15, 48], ⟨58, true, (281767/1000000)⟩⟩, ⟨.polynomial 11, [59, 87, 17, 83, 12, 82, 47], ⟨68, true, (17969/125000)⟩⟩, ⟨.polynomial 38, [85, 74, 22, 89, 84, 77, 48], ⟨46, true, (6011/62500)⟩⟩, ⟨.polynomial 39, [2, 73, 59, 89, 33, 27, 53], ⟨256, true, (91483/500000)⟩⟩, ⟨.polynomial 15, [86, 9, 84, 70, 34, 69, 57], ⟨569, true, (152897/1000000)⟩⟩, ⟨.polynomial 40, [81, 69, 44, 18, 79, 71, 48], ⟨257, true, (12287/100000)⟩⟩, ⟨.polynomial 18, [8, 85, 75], ⟨28, true, (65559/200000)⟩⟩, ⟨.polynomial 19, [89, 87, 2], ⟨59, true, (338897/1000000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (338897/1000000)⟩, ⟨28, true, (65559/200000)⟩, ⟨257, true, (12287/100000)⟩, ⟨569, true, (152897/1000000)⟩, ⟨256, true, (91483/500000)⟩, ⟨46, true, (6011/62500)⟩, ⟨68, true, (17969/125000)⟩, ⟨58, true, (281767/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨59, true, (338897/1000000)⟩, ⟨28, true, (65559/200000)⟩, ⟨257, true, (12287/100000)⟩, ⟨256, true, (91483/500000)⟩, ⟨46, true, (6011/62500)⟩, ⟨68, true, (17969/125000)⟩, ⟨58, true, (281767/1000000)⟩, ⟨578, true, (54093/500000)⟩, ⟨27, true, (28359/200000)⟩, ⟨236, true, (82893/500000)⟩, ⟨168, true, (40533/250000)⟩, ⟨156, true, (65149/500000)⟩, ⟨127, true, (33733/100000)⟩, ⟨128, true, (88711/125000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 18, 24, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [53, 5, 10], ⟨18, true, (99721/250000)⟩⟩, ⟨.polynomial 21, [10, 46, 39], ⟨123, true, (175893/500000)⟩⟩, ⟨.polynomial 22, [5, 47, 13], ⟨125, true, (50783/125000)⟩⟩, ⟨.polynomial 23, [5, 45, 10], ⟨258, true, (40507/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [32, 46, 55, 12, 10, 0], ⟨578, true, (27231/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [33, 47, 56, 13, 4, 18], ⟨178, true, (49829/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [32, 17, 59, 60, 14, 8, 18], ⟨267, true, (78413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [33, 18, 60, 61, 8, 3, 20], ⟨268, true, (189567/500000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (189567/500000)⟩, ⟨267, true, (78413/500000)⟩, ⟨178, true, (49829/250000)⟩, ⟨578, true, (27231/250000)⟩, ⟨258, true, (40507/125000)⟩, ⟨125, true, (50783/125000)⟩, ⟨123, true, (175893/500000)⟩, ⟨18, true, (99721/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [34, 19, 61, 62, 59, 3, 2], ⟨678, true, (4409/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [33, 47, 54, 18, 6, 48], ⟨156, true, (131883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [32, 43, 52, 57, 68, 14, 15], ⟨67, true, (100599/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [26, 40, 4, 56, 24, 5], ⟨168, true, (40581/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [31, 0, 4, 57, 10, 61], ⟨236, true, (16921/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [32, 1, 5, 58, 32], ⟨168, false, (91799/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [33, 8, 56, 26, 73, 15], ⟨27, true, (71023/500000)⟩⟩, ⟨.polynomial 25, [44, 6], ⟨128, true, (28403/40000)⟩⟩]
def state14 : List Endpoint := [⟨128, true, (28403/40000)⟩, ⟨27, true, (71023/500000)⟩, ⟨168, false, (91799/250000)⟩, ⟨236, true, (16921/100000)⟩, ⟨168, true, (40581/250000)⟩, ⟨67, true, (100599/1000000)⟩, ⟨156, true, (131883/1000000)⟩, ⟨678, true, (4409/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [1, 67, 58], ⟨28, true, (164023/500000)⟩⟩, ⟨.polynomial 26, [71, 70, 7], ⟨15, true, (317883/1000000)⟩⟩, ⟨.polynomial 27, [71, 7, 47], ⟨17, true, (286599/1000000)⟩⟩, ⟨.polynomial 28, [6, 64, 57], ⟨123, true, (35521/100000)⟩⟩, ⟨.polynomial 29, [23, 65, 10], ⟨125, true, (407849/1000000)⟩⟩, ⟨.polynomial 30, [23, 63, 16], ⟨258, true, (162397/500000)⟩⟩, ⟨.polynomial 31, [67, 15, 51], ⟨127, true, (171413/500000)⟩⟩, ⟨.polynomial 32, [42, 0, 65], ⟨178, false, (25219/62500)⟩⟩]
def state15 : List Endpoint := [⟨178, false, (25219/62500)⟩, ⟨127, true, (171413/500000)⟩, ⟨258, true, (162397/500000)⟩, ⟨125, true, (407849/1000000)⟩, ⟨123, true, (35521/100000)⟩, ⟨17, true, (286599/1000000)⟩, ⟨15, true, (317883/1000000)⟩, ⟨28, true, (164023/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [60, 59, 15], ⟨368, true, (11849/40000)⟩⟩, ⟨.polynomial 42, [8, 25, 82, 31, 50], ⟨25, true, (216529/1000000)⟩⟩, ⟨.polynomial 2, [5, 64, 71, 65, 50], ⟨156, true, (132107/1000000)⟩⟩, ⟨.polynomial 3, [7, 58, 71, 66, 48], ⟨139, true, (109407/500000)⟩⟩, ⟨.polynomial 34, [73, 22, 12, 57, 43], ⟨168, true, (162393/1000000)⟩⟩, ⟨.polynomial 35, [74, 4, 21, 67, 15], ⟨236, true, (21381/125000)⟩⟩, ⟨.polynomial 36, [11, 72, 81, 7, 6], ⟨27, true, (14507/100000)⟩⟩, ⟨.polynomial 37, [37, 73, 82, 9, 59], ⟨578, true, (109057/1000000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (109057/1000000)⟩, ⟨27, true, (14507/100000)⟩, ⟨236, true, (21381/125000)⟩, ⟨168, true, (162393/1000000)⟩, ⟨139, true, (109407/500000)⟩, ⟨156, true, (132107/1000000)⟩, ⟨25, true, (216529/1000000)⟩, ⟨368, true, (11849/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨578, true, (109057/1000000)⟩, ⟨27, true, (14507/100000)⟩, ⟨236, true, (21381/125000)⟩, ⟨168, true, (162393/1000000)⟩, ⟨139, true, (109407/500000)⟩, ⟨156, true, (132107/1000000)⟩, ⟨25, true, (216529/1000000)⟩, ⟨127, true, (171413/500000)⟩, ⟨258, true, (162397/500000)⟩, ⟨123, true, (35521/100000)⟩, ⟨15, true, (317883/1000000)⟩, ⟨128, true, (28403/40000)⟩, ⟨268, true, (189567/500000)⟩, ⟨59, true, (338897/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 14, 16, 24, 32, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [44, 31, 11, 32, 20], ⟨148, true, (32601/200000)⟩⟩, ⟨.polynomial 9, [0, 7, 12, 54, 45, 11, 23], ⟨58, true, (282637/1000000)⟩⟩, ⟨.polynomial 11, [33, 58, 13, 54, 10, 53, 23], ⟨68, true, (72083/500000)⟩⟩, ⟨.polynomial 39, [1, 44, 32, 59, 16, 15, 27], ⟨256, true, (186449/1000000)⟩⟩, ⟨.polynomial 15, [56, 8, 54, 41, 17, 40, 30], ⟨569, true, (19153/125000)⟩⟩, ⟨.polynomial 40, [51, 40, 19, 14, 50, 42, 23], ⟨257, true, (31029/250000)⟩⟩, ⟨.polynomial 18, [7, 55, 46], ⟨28, true, (33107/100000)⟩⟩, ⟨.polynomial 19, [59, 57, 2], ⟨59, true, (42403/125000)⟩⟩]
def state17 : List Endpoint := [⟨59, true, (42403/125000)⟩, ⟨28, true, (33107/100000)⟩, ⟨257, true, (31029/250000)⟩, ⟨569, true, (19153/125000)⟩, ⟨256, true, (186449/1000000)⟩, ⟨68, true, (72083/500000)⟩, ⟨58, true, (282637/1000000)⟩, ⟨148, true, (32601/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [59, 5, 11], ⟨18, true, (399559/1000000)⟩⟩, ⟨.polynomial 21, [11, 52, 45], ⟨123, true, (44631/125000)⟩⟩, ⟨.polynomial 22, [6, 53, 15], ⟨125, true, (102889/250000)⟩⟩, ⟨.polynomial 23, [5, 51, 11], ⟨258, true, (326173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [39, 52, 61, 13, 10, 0], ⟨578, true, (109461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [40, 53, 62, 14, 4, 24], ⟨178, true, (199507/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [39, 19, 65, 66, 15, 8, 21], ⟨267, true, (19891/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [40, 20, 66, 67, 8, 3, 26], ⟨268, true, (381249/1000000)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (381249/1000000)⟩, ⟨267, true, (19891/125000)⟩, ⟨178, true, (199507/1000000)⟩, ⟨578, true, (109461/1000000)⟩, ⟨258, true, (326173/1000000)⟩, ⟨125, true, (102889/250000)⟩, ⟨123, true, (44631/125000)⟩, ⟨18, true, (399559/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [41, 21, 67, 68, 65, 3, 2], ⟨678, true, (110327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [40, 53, 60, 19, 6, 54], ⟨156, true, (132629/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [33, 46, 3, 61, 29, 4], ⟨168, true, (162427/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [38, 0, 3, 62, 9, 66], ⟨236, true, (86243/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [39, 6, 60, 27, 77, 13], ⟨27, true, (14553/100000)⟩⟩, ⟨.polynomial 25, [49, 4], ⟨128, true, (710177/1000000)⟩⟩, ⟨.polynomial 41, [1, 71, 62], ⟨28, true, (33153/100000)⟩⟩, ⟨.polynomial 26, [75, 74, 5], ⟨15, true, (318629/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (318629/1000000)⟩, ⟨28, true, (33153/100000)⟩, ⟨128, true, (710177/1000000)⟩, ⟨27, true, (14553/100000)⟩, ⟨236, true, (86243/500000)⟩, ⟨168, true, (162427/1000000)⟩, ⟨156, true, (132629/1000000)⟩, ⟨678, true, (110327/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [4, 67, 60], ⟨123, true, (179243/500000)⟩⟩, ⟨.polynomial 29, [21, 68, 7], ⟨125, true, (206039/500000)⟩⟩, ⟨.polynomial 30, [20, 66, 13], ⟨258, true, (326577/1000000)⟩⟩, ⟨.polynomial 31, [70, 12, 55], ⟨127, true, (43141/125000)⟩⟩, ⟨.polynomial 42, [5, 20, 83, 26, 52], ⟨25, true, (218277/1000000)⟩⟩, ⟨.polynomial 43, [86, 69, 6, 1, 48], ⟨27, true, (36657/250000)⟩⟩, ⟨.polynomial 44, [5, 14, 77, 73, 49], ⟨236, true, (173139/1000000)⟩⟩, ⟨.polynomial 2, [5, 67, 74, 68, 54], ⟨156, true, (132703/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (132703/1000000)⟩, ⟨236, true, (173139/1000000)⟩, ⟨27, true, (36657/250000)⟩, ⟨25, true, (218277/1000000)⟩, ⟨127, true, (43141/125000)⟩, ⟨258, true, (326577/1000000)⟩, ⟨125, true, (206039/500000)⟩, ⟨123, true, (179243/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨156, true, (132703/1000000)⟩, ⟨236, true, (173139/1000000)⟩, ⟨27, true, (36657/250000)⟩, ⟨25, true, (218277/1000000)⟩, ⟨127, true, (43141/125000)⟩, ⟨258, true, (326577/1000000)⟩, ⟨123, true, (179243/500000)⟩, ⟨15, true, (318629/1000000)⟩, ⟨128, true, (710177/1000000)⟩, ⟨268, true, (381249/1000000)⟩, ⟨178, true, (199507/1000000)⟩, ⟨59, true, (42403/125000)⟩, ⟨58, true, (282637/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 10, 16, 18, 24, 30, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [6, 29, 41, 36, 20], ⟨139, true, (109591/500000)⟩⟩, ⟨.polynomial 34, [43, 11, 9, 28, 15], ⟨168, true, (32489/200000)⟩⟩, ⟨.polynomial 37, [14, 41, 50, 7, 28], ⟨578, true, (54767/500000)⟩⟩, ⟨.polynomial 7, [46, 33, 11, 34, 22], ⟨148, true, (163017/1000000)⟩⟩, ⟨.polynomial 9, [0, 7, 12, 56, 47, 11, 25], ⟨58, true, (283223/1000000)⟩⟩, ⟨.polynomial 11, [35, 60, 13, 56, 10, 55, 25], ⟨68, true, (72189/500000)⟩⟩, ⟨.polynomial 39, [1, 46, 34, 61, 17, 15, 29], ⟨256, true, (187471/1000000)⟩⟩, ⟨.polynomial 15, [58, 6, 56, 43, 18, 42, 32], ⟨569, true, (76661/500000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (76661/500000)⟩, ⟨256, true, (187471/1000000)⟩, ⟨68, true, (72189/500000)⟩, ⟨58, true, (283223/1000000)⟩, ⟨148, true, (163017/1000000)⟩, ⟨578, true, (54767/500000)⟩, ⟨168, true, (32489/200000)⟩, ⟨139, true, (109591/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [53, 42, 21, 14, 52, 44, 25], ⟨257, true, (124573/1000000)⟩⟩, ⟨.polynomial 18, [11, 57, 48], ⟨28, true, (83157/250000)⟩⟩, ⟨.polynomial 19, [61, 59, 2], ⟨59, true, (169661/500000)⟩⟩, ⟨.polynomial 20, [61, 5, 9], ⟨18, true, (399823/1000000)⟩⟩, ⟨.polynomial 21, [13, 54, 47], ⟨123, true, (359139/1000000)⟩⟩, ⟨.polynomial 22, [6, 55, 13], ⟨125, true, (206587/500000)⟩⟩, ⟨.polynomial 23, [5, 53, 11], ⟨258, true, (327107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [41, 54, 63, 17, 10, 0], ⟨578, true, (54867/500000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (54867/500000)⟩, ⟨258, true, (327107/1000000)⟩, ⟨125, true, (206587/500000)⟩, ⟨123, true, (359139/1000000)⟩, ⟨18, true, (399823/1000000)⟩, ⟨59, true, (169661/500000)⟩, ⟨28, true, (83157/250000)⟩, ⟨257, true, (124573/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [42, 55, 64, 18, 4, 24], ⟨178, true, (199573/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [41, 17, 67, 68, 19, 8, 21], ⟨267, true, (80043/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [42, 18, 68, 69, 8, 3, 26], ⟨268, true, (95549/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [43, 19, 69, 70, 67, 3, 2], ⟨678, true, (883/8000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [42, 55, 62, 21, 6, 56], ⟨156, true, (132857/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [35, 48, 3, 63, 29, 4], ⟨168, true, (162457/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [40, 0, 3, 64, 9, 68], ⟨236, true, (173841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [41, 6, 62, 27, 79, 13], ⟨27, true, (147079/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (147079/1000000)⟩, ⟨236, true, (173841/1000000)⟩, ⟨168, true, (162457/1000000)⟩, ⟨156, true, (132857/1000000)⟩, ⟨678, true, (883/8000)⟩, ⟨268, true, (95549/250000)⟩, ⟨267, true, (80043/500000)⟩, ⟨178, true, (199573/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [51, 4], ⟨128, true, (28409/40000)⟩⟩, ⟨.polynomial 41, [1, 73, 64], ⟨28, true, (333079/1000000)⟩⟩, ⟨.polynomial 26, [77, 76, 5], ⟨15, true, (318857/1000000)⟩⟩, ⟨.polynomial 28, [4, 69, 62], ⟨123, true, (359841/1000000)⟩⟩, ⟨.polynomial 29, [21, 70, 7], ⟨125, true, (25833/62500)⟩⟩, ⟨.polynomial 30, [20, 68, 13], ⟨258, true, (327307/1000000)⟩⟩, ⟨.polynomial 31, [72, 12, 57], ⟨127, true, (173043/500000)⟩⟩, ⟨.polynomial 42, [5, 20, 85, 26, 54], ⟨25, true, (2191/10000)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (2191/10000)⟩, ⟨127, true, (173043/500000)⟩, ⟨258, true, (327307/1000000)⟩, ⟨125, true, (25833/62500)⟩, ⟨123, true, (359841/1000000)⟩, ⟨15, true, (318857/1000000)⟩, ⟨28, true, (333079/1000000)⟩, ⟨128, true, (28409/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨25, true, (2191/10000)⟩, ⟨127, true, (173043/500000)⟩, ⟨258, true, (327307/1000000)⟩, ⟨125, true, (25833/62500)⟩, ⟨123, true, (359841/1000000)⟩, ⟨15, true, (318857/1000000)⟩, ⟨28, true, (333079/1000000)⟩, ⟨128, true, (28409/40000)⟩, ⟨268, true, (95549/250000)⟩, ⟨178, true, (199573/1000000)⟩, ⟨59, true, (169661/500000)⟩, ⟨58, true, (283223/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 13, 15, 21, 27, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [55, 38, 6, 1, 17], ⟨27, true, (29529/200000)⟩⟩, ⟨.polynomial 44, [5, 9, 46, 42, 18], ⟨236, true, (174161/1000000)⟩⟩, ⟨.polynomial 2, [5, 36, 43, 37, 23], ⟨156, true, (132879/1000000)⟩⟩, ⟨.polynomial 3, [7, 31, 43, 38, 22], ⟨139, true, (43867/200000)⟩⟩, ⟨.polynomial 34, [45, 13, 11, 30, 17], ⟨168, true, (81233/500000)⟩⟩, ⟨.polynomial 37, [16, 43, 52, 7, 30], ⟨578, true, (10977/100000)⟩⟩, ⟨.polynomial 7, [48, 35, 13, 36, 24], ⟨148, true, (81511/500000)⟩⟩, ⟨.polynomial 9, [0, 7, 14, 58, 49, 12, 27], ⟨58, true, (14173/50000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (14173/50000)⟩, ⟨148, true, (81511/500000)⟩, ⟨578, true, (10977/100000)⟩, ⟨168, true, (81233/500000)⟩, ⟨139, true, (43867/200000)⟩, ⟨156, true, (132879/1000000)⟩, ⟨236, true, (174161/1000000)⟩, ⟨27, true, (29529/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [37, 62, 15, 58, 10, 57, 27], ⟨68, true, (72233/500000)⟩⟩, ⟨.polynomial 39, [1, 48, 36, 63, 19, 17, 31], ⟨256, true, (37581/200000)⟩⟩, ⟨.polynomial 15, [60, 6, 58, 45, 20, 44, 34], ⟨569, true, (153357/1000000)⟩⟩, ⟨.polynomial 40, [55, 44, 23, 15, 54, 46, 27], ⟨257, true, (124761/1000000)⟩⟩, ⟨.polynomial 18, [11, 59, 50], ⟨28, true, (66729/200000)⟩⟩, ⟨.polynomial 19, [63, 61, 2], ⟨59, true, (339357/1000000)⟩⟩, ⟨.polynomial 20, [63, 5, 9], ⟨18, true, (99983/250000)⟩⟩, ⟨.polynomial 21, [13, 56, 49], ⟨123, true, (360161/1000000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (360161/1000000)⟩, ⟨18, true, (99983/250000)⟩, ⟨59, true, (339357/1000000)⟩, ⟨28, true, (66729/200000)⟩, ⟨257, true, (124761/1000000)⟩, ⟨569, true, (153357/1000000)⟩, ⟨256, true, (37581/200000)⟩, ⟨68, true, (72233/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 22, [6, 57, 13], ⟨125, true, (51723/125000)⟩⟩, ⟨.polynomial 23, [5, 55, 11], ⟨258, true, (327531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [43, 56, 65, 17, 10, 0], ⟨578, true, (109853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [44, 57, 66, 18, 4, 26], ⟨178, true, (199601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [43, 17, 69, 70, 19, 8, 21], ⟨267, true, (32111/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [44, 18, 70, 71, 8, 3, 28], ⟨268, true, (382687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [45, 19, 71, 72, 69, 3, 2], ⟨678, true, (27599/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [44, 57, 64, 21, 6, 58], ⟨156, true, (132943/1000000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (132943/1000000)⟩, ⟨678, true, (27599/250000)⟩, ⟨268, true, (382687/1000000)⟩, ⟨267, true, (32111/200000)⟩, ⟨178, true, (199601/1000000)⟩, ⟨578, true, (109853/1000000)⟩, ⟨258, true, (327531/1000000)⟩, ⟨125, true, (51723/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [37, 50, 3, 65, 31, 4], ⟨168, true, (162471/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [42, 0, 3, 66, 9, 70], ⟨236, true, (174517/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [43, 6, 64, 27, 81, 13], ⟨27, true, (73939/500000)⟩⟩, ⟨.polynomial 25, [53, 4], ⟨128, true, (355123/500000)⟩⟩, ⟨.polynomial 41, [1, 75, 66], ⟨28, true, (166939/500000)⟩⟩, ⟨.polynomial 26, [79, 78, 5], ⟨15, true, (318943/1000000)⟩⟩, ⟨.polynomial 28, [4, 71, 64], ⟨123, true, (360517/1000000)⟩⟩, ⟨.polynomial 29, [21, 72, 7], ⟨125, true, (51731/125000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (51731/125000)⟩, ⟨123, true, (360517/1000000)⟩, ⟨15, true, (318943/1000000)⟩, ⟨28, true, (166939/500000)⟩, ⟨128, true, (355123/500000)⟩, ⟨27, true, (73939/500000)⟩, ⟨236, true, (174517/1000000)⟩, ⟨168, true, (162471/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨125, true, (51731/125000)⟩, ⟨123, true, (360517/1000000)⟩, ⟨15, true, (318943/1000000)⟩, ⟨28, true, (166939/500000)⟩, ⟨128, true, (355123/500000)⟩, ⟨268, true, (382687/1000000)⟩, ⟨267, true, (32111/200000)⟩, ⟨178, true, (199601/1000000)⟩, ⟨578, true, (109853/1000000)⟩, ⟨59, true, (339357/1000000)⟩, ⟨257, true, (124761/1000000)⟩, ⟨58, true, (14173/50000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 10, 11, 12, 13, 18, 20, 24, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [10, 38, 8], ⟨258, true, (163807/500000)⟩⟩, ⟨.polynomial 31, [42, 7, 27], ⟨127, true, (69311/200000)⟩⟩, ⟨.polynomial 42, [5, 11, 55, 13, 24], ⟨25, true, (109749/500000)⟩⟩, ⟨.polynomial 43, [58, 41, 6, 1, 20], ⟨27, true, (148161/1000000)⟩⟩, ⟨.polynomial 44, [5, 9, 49, 45, 21], ⟨236, true, (4367/25000)⟩⟩, ⟨.polynomial 2, [5, 39, 46, 40, 26], ⟨156, true, (16619/125000)⟩⟩, ⟨.polynomial 3, [7, 34, 46, 41, 25], ⟨139, true, (219411/1000000)⟩⟩, ⟨.polynomial 34, [48, 14, 11, 33, 20], ⟨168, true, (81237/500000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (81237/500000)⟩, ⟨139, true, (219411/1000000)⟩, ⟨156, true, (16619/125000)⟩, ⟨236, true, (4367/25000)⟩, ⟨27, true, (148161/1000000)⟩, ⟨25, true, (109749/500000)⟩, ⟨127, true, (69311/200000)⟩, ⟨258, true, (163807/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [19, 46, 55, 7, 33], ⟨578, true, (27467/250000)⟩⟩, ⟨.polynomial 7, [51, 38, 13, 39, 27], ⟨148, true, (10189/62500)⟩⟩, ⟨.polynomial 9, [0, 7, 14, 61, 52, 12, 30], ⟨58, true, (141783/500000)⟩⟩, ⟨.polynomial 11, [40, 65, 15, 61, 10, 60, 30], ⟨68, true, (144503/1000000)⟩⟩, ⟨.polynomial 39, [1, 51, 39, 66, 21, 17, 34], ⟨256, true, (94061/500000)⟩⟩, ⟨.polynomial 15, [63, 6, 61, 48, 22, 47, 37], ⟨569, true, (153373/1000000)⟩⟩, ⟨.polynomial 40, [58, 47, 26, 15, 57, 49, 30], ⟨257, true, (15607/125000)⟩⟩, ⟨.polynomial 18, [11, 62, 53], ⟨28, true, (334161/1000000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (334161/1000000)⟩, ⟨257, true, (15607/125000)⟩, ⟨569, true, (153373/1000000)⟩, ⟨256, true, (94061/500000)⟩, ⟨68, true, (144503/1000000)⟩, ⟨58, true, (141783/500000)⟩, ⟨148, true, (10189/62500)⟩, ⟨578, true, (27467/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [66, 64, 2], ⟨59, true, (339373/1000000)⟩⟩, ⟨.polynomial 20, [66, 5, 9], ⟨18, true, (399977/1000000)⟩⟩, ⟨.polynomial 21, [13, 59, 52], ⟨123, true, (9017/25000)⟩⟩, ⟨.polynomial 22, [6, 60, 13], ⟨125, true, (207037/500000)⟩⟩, ⟨.polynomial 23, [5, 58, 11], ⟨258, true, (81931/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [46, 59, 68, 17, 10, 0], ⟨578, true, (109907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [47, 60, 69, 18, 4, 26], ⟨178, true, (199613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [46, 17, 72, 73, 19, 8, 21], ⟨267, true, (16079/100000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (16079/100000)⟩, ⟨178, true, (199613/1000000)⟩, ⟨578, true, (109907/1000000)⟩, ⟨258, true, (81931/250000)⟩, ⟨125, true, (207037/500000)⟩, ⟨123, true, (9017/25000)⟩, ⟨18, true, (399977/1000000)⟩, ⟨59, true, (339373/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [47, 18, 73, 74, 8, 3, 28], ⟨268, true, (191461/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [48, 19, 74, 75, 72, 3, 2], ⟨678, true, (22081/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [47, 60, 67, 21, 6, 61], ⟨156, true, (16623/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [40, 53, 3, 68, 31, 4], ⟨168, true, (162477/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [45, 0, 3, 69, 9, 73], ⟨236, true, (34971/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [46, 6, 67, 27, 84, 13], ⟨27, true, (74139/500000)⟩⟩, ⟨.polynomial 25, [56, 4], ⟨128, true, (142051/200000)⟩⟩, ⟨.polynomial 41, [1, 78, 69], ⟨28, true, (167139/500000)⟩⟩]
def state32 : List Endpoint := [⟨28, true, (167139/500000)⟩, ⟨128, true, (142051/200000)⟩, ⟨27, true, (74139/500000)⟩, ⟨236, true, (34971/200000)⟩, ⟨168, true, (162477/1000000)⟩, ⟨156, true, (16623/125000)⟩, ⟨678, true, (22081/200000)⟩, ⟨268, true, (191461/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨28, true, (167139/500000)⟩, ⟨128, true, (142051/200000)⟩, ⟨236, true, (34971/200000)⟩, ⟨156, true, (16623/125000)⟩, ⟨268, true, (191461/500000)⟩, ⟨267, true, (16079/100000)⟩, ⟨178, true, (199613/1000000)⟩, ⟨578, true, (109907/1000000)⟩, ⟨59, true, (339373/1000000)⟩, ⟨257, true, (15607/125000)⟩, ⟨256, true, (94061/500000)⟩, ⟨58, true, (141783/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 5, 7, 8, 9, 10, 15, 17, 19, 21, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [50, 49, 3], ⟨15, true, (39873/125000)⟩⟩, ⟨.polynomial 28, [3, 42, 35], ⟨123, true, (72171/200000)⟩⟩, ⟨.polynomial 29, [12, 43, 5], ⟨125, true, (207053/500000)⟩⟩, ⟨.polynomial 30, [12, 41, 10], ⟨258, true, (327763/1000000)⟩⟩, ⟨.polynomial 31, [45, 9, 30], ⟨127, true, (34679/100000)⟩⟩, ⟨.polynomial 42, [5, 13, 58, 16, 27], ⟨25, true, (219693/1000000)⟩⟩, ⟨.polynomial 43, [61, 44, 6, 1, 23], ⟨27, true, (148419/1000000)⟩⟩, ⟨.polynomial 44, [5, 11, 52, 48, 24], ⟨236, true, (34987/200000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (34987/200000)⟩, ⟨27, true, (148419/1000000)⟩, ⟨25, true, (219693/1000000)⟩, ⟨127, true, (34679/100000)⟩, ⟨258, true, (327763/1000000)⟩, ⟨125, true, (207053/500000)⟩, ⟨123, true, (72171/200000)⟩, ⟨15, true, (39873/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [5, 42, 49, 43, 29], ⟨156, true, (33247/250000)⟩⟩, ⟨.polynomial 3, [7, 37, 49, 44, 28], ⟨139, true, (219449/1000000)⟩⟩, ⟨.polynomial 34, [51, 16, 11, 36, 23], ⟨168, true, (81239/500000)⟩⟩, ⟨.polynomial 37, [22, 49, 58, 7, 36], ⟨578, true, (54957/500000)⟩⟩, ⟨.polynomial 7, [54, 41, 13, 42, 30], ⟨148, true, (6521/40000)⟩⟩, ⟨.polynomial 9, [0, 7, 14, 64, 55, 12, 33], ⟨58, true, (283617/1000000)⟩⟩, ⟨.polynomial 11, [43, 68, 15, 64, 10, 63, 33], ⟨68, true, (144521/1000000)⟩⟩, ⟨.polynomial 39, [1, 54, 42, 69, 23, 19, 37], ⟨256, true, (7529/40000)⟩⟩]
def state34 : List Endpoint := [⟨256, true, (7529/40000)⟩, ⟨68, true, (144521/1000000)⟩, ⟨58, true, (283617/1000000)⟩, ⟨148, true, (6521/40000)⟩, ⟨578, true, (54957/500000)⟩, ⟨168, true, (81239/500000)⟩, ⟨139, true, (219449/1000000)⟩, ⟨156, true, (33247/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [51, 20, 7, 61, 50, 12, 33], ⟨356, true, (2927/10000)⟩⟩, ⟨.polynomial 15, [67, 7, 65, 52, 25, 51, 41], ⟨569, true, (7669/50000)⟩⟩, ⟨.polynomial 40, [62, 51, 30, 16, 61, 53, 34], ⟨257, true, (124903/1000000)⟩⟩, ⟨.polynomial 18, [12, 66, 57], ⟨28, true, (334419/1000000)⟩⟩, ⟨.polynomial 19, [70, 68, 2], ⟨59, true, (16969/50000)⟩⟩, ⟨.polynomial 20, [70, 6, 10], ⟨18, true, (399999/1000000)⟩⟩, ⟨.polynomial 21, [14, 63, 56], ⟨123, true, (72187/200000)⟩⟩, ⟨.polynomial 22, [7, 64, 14], ⟨125, true, (414213/1000000)⟩⟩]
def state35 : List Endpoint := [⟨125, true, (414213/1000000)⟩, ⟨123, true, (72187/200000)⟩, ⟨18, true, (399999/1000000)⟩, ⟨59, true, (16969/50000)⟩, ⟨28, true, (334419/1000000)⟩, ⟨257, true, (124903/1000000)⟩, ⟨569, true, (7669/50000)⟩, ⟨356, true, (2927/10000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [5, 62, 12], ⟨258, true, (327817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [50, 63, 72, 18, 11, 0], ⟨578, true, (109933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [51, 64, 73, 19, 4, 27], ⟨178, true, (199619/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 18, 76, 77, 20, 8, 22], ⟨267, true, (160907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [51, 19, 77, 78, 8, 3, 29], ⟨268, true, (383037/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [52, 20, 78, 79, 76, 3, 2], ⟨678, true, (110409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [51, 64, 71, 22, 6, 65], ⟨156, true, (133003/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [44, 57, 3, 72, 32, 4], ⟨168, true, (162479/1000000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (162479/1000000)⟩, ⟨156, true, (133003/1000000)⟩, ⟨678, true, (110409/1000000)⟩, ⟨268, true, (383037/1000000)⟩, ⟨267, true, (160907/1000000)⟩, ⟨178, true, (199619/1000000)⟩, ⟨578, true, (109933/1000000)⟩, ⟨258, true, (327817/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [49, 0, 3, 73, 9, 77], ⟨236, true, (175021/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [50, 6, 71, 28, 88, 13], ⟨27, true, (74239/500000)⟩⟩, ⟨.polynomial 25, [60, 4], ⟨128, true, (710259/1000000)⟩⟩, ⟨.polynomial 41, [1, 82, 73], ⟨28, true, (167239/500000)⟩⟩, ⟨.polynomial 26, [86, 85, 5], ⟨15, true, (319003/1000000)⟩⟩, ⟨.polynomial 28, [4, 78, 71], ⟨123, true, (361021/1000000)⟩⟩, ⟨.polynomial 29, [22, 79, 7], ⟨125, true, (103557/250000)⟩⟩, ⟨.polynomial 30, [20, 77, 13], ⟨258, true, (81959/250000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (81959/250000)⟩, ⟨125, true, (103557/250000)⟩, ⟨123, true, (361021/1000000)⟩, ⟨15, true, (319003/1000000)⟩, ⟨28, true, (167239/500000)⟩, ⟨128, true, (710259/1000000)⟩, ⟨27, true, (74239/500000)⟩, ⟨236, true, (175021/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨258, true, (81959/250000)⟩, ⟨125, true, (103557/250000)⟩, ⟨123, true, (361021/1000000)⟩, ⟨15, true, (319003/1000000)⟩, ⟨28, true, (167239/500000)⟩, ⟨128, true, (710259/1000000)⟩, ⟨268, true, (383037/1000000)⟩, ⟨267, true, (160907/1000000)⟩, ⟨178, true, (199619/1000000)⟩, ⟨59, true, (16969/50000)⟩, ⟨356, true, (2927/10000)⟩, ⟨58, true, (283617/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 11, 12, 13, 19, 23, 26, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [41, 7, 26], ⟨127, true, (346907/1000000)⟩⟩, ⟨.polynomial 42, [5, 10, 54, 12, 23], ⟨25, true, (219789/1000000)⟩⟩, ⟨.polynomial 43, [57, 40, 6, 1, 19], ⟨27, true, (148549/1000000)⟩⟩, ⟨.polynomial 44, [5, 9, 48, 44, 20], ⟨236, true, (8753/50000)⟩⟩, ⟨.polynomial 2, [5, 38, 45, 39, 25], ⟨156, true, (66503/500000)⟩⟩, ⟨.polynomial 3, [7, 33, 45, 40, 24], ⟨139, true, (54867/250000)⟩⟩, ⟨.polynomial 34, [47, 14, 11, 32, 19], ⟨168, true, (2031/12500)⟩⟩, ⟨.polynomial 37, [18, 45, 54, 7, 32], ⟨578, true, (6871/62500)⟩⟩]
def state38 : List Endpoint := [⟨578, true, (6871/62500)⟩, ⟨168, true, (2031/12500)⟩, ⟨139, true, (54867/250000)⟩, ⟨156, true, (66503/500000)⟩, ⟨236, true, (8753/50000)⟩, ⟨27, true, (148549/1000000)⟩, ⟨25, true, (219789/1000000)⟩, ⟨127, true, (346907/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [50, 37, 13, 38, 26], ⟨148, true, (81513/500000)⟩⟩, ⟨.polynomial 9, [0, 7, 14, 60, 51, 12, 29], ⟨58, true, (141821/500000)⟩⟩, ⟨.polynomial 11, [39, 64, 15, 60, 10, 59, 29], ⟨68, true, (144529/1000000)⟩⟩, ⟨.polynomial 46, [63, 52, 21, 66, 61, 13, 30], ⟨36, true, (26637/200000)⟩⟩, ⟨.polynomial 39, [2, 51, 39, 66, 21, 18, 34], ⟨256, true, (47069/250000)⟩⟩, ⟨.polynomial 15, [63, 7, 61, 48, 22, 47, 37], ⟨569, true, (19173/125000)⟩⟩, ⟨.polynomial 40, [58, 47, 26, 16, 57, 49, 30], ⟨257, true, (62463/500000)⟩⟩, ⟨.polynomial 18, [12, 62, 53], ⟨28, true, (334549/1000000)⟩⟩]
def state39 : List Endpoint := [⟨28, true, (334549/1000000)⟩, ⟨257, true, (62463/500000)⟩, ⟨569, true, (19173/125000)⟩, ⟨256, true, (47069/250000)⟩, ⟨36, true, (26637/200000)⟩, ⟨68, true, (144529/1000000)⟩, ⟨58, true, (141821/500000)⟩, ⟨148, true, (81513/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [4, 65, 50], ⟨13, true, (63837/200000)⟩⟩, ⟨.polynomial 19, [67, 65, 3], ⟨59, true, (42423/125000)⟩⟩, ⟨.polynomial 20, [67, 7, 11], ⟨18, true, (400009/1000000)⟩⟩, ⟨.polynomial 21, [15, 60, 53], ⟨123, true, (18053/50000)⟩⟩, ⟨.polynomial 22, [7, 61, 15], ⟨125, true, (207141/500000)⟩⟩, ⟨.polynomial 23, [6, 59, 13], ⟨258, true, (163931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [47, 60, 69, 19, 12, 0], ⟨578, true, (54973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [48, 61, 70, 20, 4, 28], ⟨178, true, (199621/1000000)⟩⟩]
def state40 : List Endpoint := [⟨178, true, (199621/1000000)⟩, ⟨578, true, (54973/500000)⟩, ⟨258, true, (163931/500000)⟩, ⟨125, true, (207141/500000)⟩, ⟨123, true, (18053/50000)⟩, ⟨18, true, (400009/1000000)⟩, ⟨59, true, (42423/125000)⟩, ⟨13, true, (63837/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [47, 19, 73, 74, 21, 9, 23], ⟨267, true, (80483/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [48, 20, 74, 75, 9, 3, 30], ⟨268, true, (383093/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [49, 21, 75, 76, 73, 3, 2], ⟨678, true, (110411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [48, 61, 68, 23, 6, 62], ⟨156, true, (133013/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [46, 5, 66, 13, 82, 78, 17], ⟨67, true, (10079/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [46, 22, 3, 70, 9, 74], ⟨236, true, (87551/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [47, 6, 68, 29, 85, 14], ⟨27, true, (74289/500000)⟩⟩, ⟨.polynomial 25, [57, 4], ⟨128, true, (710261/1000000)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (710261/1000000)⟩, ⟨27, true, (74289/500000)⟩, ⟨236, true, (87551/500000)⟩, ⟨67, true, (10079/100000)⟩, ⟨156, true, (133013/1000000)⟩, ⟨678, true, (110411/1000000)⟩, ⟨268, true, (383093/1000000)⟩, ⟨267, true, (80483/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨128, true, (710261/1000000)⟩, ⟨27, true, (74289/500000)⟩, ⟨236, true, (87551/500000)⟩, ⟨67, true, (10079/100000)⟩, ⟨156, true, (133013/1000000)⟩, ⟨678, true, (110411/1000000)⟩, ⟨268, true, (383093/1000000)⟩, ⟨267, true, (80483/500000)⟩, ⟨178, true, (199621/1000000)⟩, ⟨578, true, (54973/500000)⟩, ⟨59, true, (42423/125000)⟩, ⟨13, true, (63837/200000)⟩, ⟨257, true, (62463/500000)⟩, ⟨256, true, (47069/250000)⟩, ⟨58, true, (141821/500000)⟩, ⟨148, true, (81513/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 19, 22, 23, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [1, 48, 39], ⟨28, true, (167289/500000)⟩⟩, ⟨.polynomial 26, [52, 51, 5], ⟨15, true, (319013/1000000)⟩⟩, ⟨.polynomial 27, [52, 5, 31], ⟨17, true, (28679/100000)⟩⟩, ⟨.polynomial 28, [5, 45, 38], ⟨123, true, (180551/500000)⟩⟩, ⟨.polynomial 29, [17, 46, 8], ⟨125, true, (414289/1000000)⟩⟩, ⟨.polynomial 30, [17, 44, 14], ⟨258, true, (5123/15625)⟩⟩, ⟨.polynomial 31, [48, 13, 35], ⟨127, true, (173483/500000)⟩⟩, ⟨.polynomial 33, [40, 39, 12], ⟨368, true, (296411/1000000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (296411/1000000)⟩, ⟨127, true, (173483/500000)⟩, ⟨258, true, (5123/15625)⟩, ⟨125, true, (414289/1000000)⟩, ⟨123, true, (180551/500000)⟩, ⟨17, true, (28679/100000)⟩, ⟨15, true, (319013/1000000)⟩, ⟨28, true, (167289/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 42, [7, 18, 61, 22, 33], ⟨25, true, (219837/1000000)⟩⟩, ⟨.polynomial 43, [64, 48, 8, 2, 30], ⟨27, true, (74307/500000)⟩⟩, ⟨.polynomial 44, [6, 16, 56, 52, 31], ⟨236, true, (175121/1000000)⟩⟩, ⟨.polynomial 2, [6, 46, 53, 47, 35], ⟨156, true, (66507/500000)⟩⟩, ⟨.polynomial 3, [8, 42, 53, 48, 34], ⟨139, true, (219477/1000000)⟩⟩, ⟨.polynomial 34, [55, 21, 13, 42, 30], ⟨168, true, (162481/1000000)⟩⟩, ⟨.polynomial 37, [28, 53, 62, 8, 42], ⟨578, true, (109947/1000000)⟩⟩, ⟨.polynomial 9, [30, 6, 15, 67, 58, 13, 38], ⟨58, true, (56731/200000)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (56731/200000)⟩, ⟨578, true, (109947/1000000)⟩, ⟨168, true, (162481/1000000)⟩, ⟨139, true, (219477/1000000)⟩, ⟨156, true, (66507/500000)⟩, ⟨236, true, (175121/1000000)⟩, ⟨27, true, (74307/500000)⟩, ⟨25, true, (219837/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 11, [47, 70, 16, 67, 10, 66, 38], ⟨68, true, (72267/500000)⟩⟩, ⟨.polynomial 48, [28, 56, 51, 16, 14, 63, 38], ⟨37, true, (20843/200000)⟩⟩, ⟨.polynomial 15, [69, 5, 67, 54, 28, 53, 45], ⟨569, true, (76693/500000)⟩⟩, ⟨.polynomial 40, [64, 53, 35, 15, 63, 55, 39], ⟨257, true, (124937/1000000)⟩⟩, ⟨.polynomial 18, [10, 68, 59], ⟨28, true, (167307/500000)⟩⟩, ⟨.polynomial 49, [3, 69, 53], ⟨38, true, (58043/200000)⟩⟩, ⟨.polynomial 19, [73, 71, 3], ⟨59, true, (169693/500000)⟩⟩, ⟨.polynomial 20, [73, 6, 9], ⟨18, true, (80003/200000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (80003/200000)⟩, ⟨59, true, (169693/500000)⟩, ⟨38, true, (58043/200000)⟩, ⟨28, true, (167307/500000)⟩, ⟨257, true, (124937/1000000)⟩, ⟨569, true, (76693/500000)⟩, ⟨37, true, (20843/200000)⟩, ⟨68, true, (72267/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨18, true, (80003/200000)⟩, ⟨59, true, (169693/500000)⟩, ⟨38, true, (58043/200000)⟩, ⟨28, true, (167307/500000)⟩, ⟨257, true, (124937/1000000)⟩, ⟨58, true, (56731/200000)⟩, ⟨578, true, (109947/1000000)⟩, ⟨168, true, (162481/1000000)⟩, ⟨156, true, (66507/500000)⟩, ⟨236, true, (175121/1000000)⟩, ⟨27, true, (74307/500000)⟩, ⟨368, true, (296411/1000000)⟩, ⟨127, true, (173483/500000)⟩, ⟨17, true, (28679/100000)⟩, ⟨128, true, (710261/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 14, 16, 17, 21, 24, 42, 43, 45, 47, 50, 52, 54, 59, 61, 62, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 77, 79, 80] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 21, [9, 28, 22], ⟨123, true, (361121/1000000)⟩⟩, ⟨.polynomial 23, [5, 26, 7], ⟨258, true, (81971/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [22, 27, 33, 12, 7, 0], ⟨578, true, (1718/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [23, 28, 34, 13, 3, 17], ⟨178, true, (199623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [23, 12, 37, 38, 7, 2, 18], ⟨268, true, (383121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [24, 13, 38, 39, 36, 2, 1], ⟨678, true, (110413/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,1, true⟩, [23, 13, 1, 34, 24, 22], ⟨146, false, (18509/40000)⟩⟩]
def state45 : List Endpoint := [⟨146, false, (18509/40000)⟩, ⟨678, true, (110413/1000000)⟩, ⟨268, true, (383121/1000000)⟩, ⟨178, true, (199623/1000000)⟩, ⟨578, true, (1718/15625)⟩, ⟨258, true, (81971/250000)⟩, ⟨123, true, (361121/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-58043/200000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-169693/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-361121/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-710261/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-103437/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-28679/100000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-110413/1000000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-173483/500000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-383121/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-167307/500000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-93/1000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (33304441/25000000)
end CoordinateRelation35
def factor35 : Polynomial := [((-18509/40000),[11]), ((5434079/6250000),[5, 10]), ((-5434079/6250000),[5]), ((18509/40000),[3, 10]), ((33304441/25000000),[7]), ((-33304441/25000000),[3, 6]), ((33304441/25000000),[6, 11]), ((-33304441/25000000),[7, 10])]
def factor36 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (58043/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((58043/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (169693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((169693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (361121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((361121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (710261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((710261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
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
  · have he := hb (⟨149, true, (103437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((103437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (28679/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((28679/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (110413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((110413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (173483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((173483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (383121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((383121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := hb (⟨28, true, (167307/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((167307/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (1361/2500) (3049/10000) (33304441/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (1361/2500) (296411/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (296411/1000000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (18509/40000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((18509/40000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((168383/1000000),(195143/500000)), ((144391/1000000),(87457/200000)), ((625209/1000000),(85493/100000)), ((561133/1000000),(213301/250000)), ((625209/1000000),(85493/100000)), ((370307/500000),(213301/250000)), ((40489/250000),(10559/31250)), ((105029/250000),(120139/200000)), ((479943/1000000),(409223/500000)), ((177413/1000000),(414797/1000000)), ((221063/250000),1), ((214457/1000000),(530397/1000000)), ((110699/500000),(114249/250000)), ((457249/500000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(58061/125000)), ((66939/125000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((73169/100000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((213799/250000),1), ((26921/200000),(558181/1000000)), ((210981/1000000),(244643/500000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(26921/200000)⟩, ⟨1,12,false,(244643/500000)⟩, ⟨2,1,false,(58061/125000)⟩, ⟨2,2,true,(66939/125000)⟩, ⟨3,11,false,(558181/1000000)⟩, ⟨4,5,true,(73169/100000)⟩, ⟨4,10,true,(213799/250000)⟩, ⟨5,12,true,(210981/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(58061/125000)), ((66939/125000),(174929/200000)), ((529671/1000000),(220/251)), ((278797/500000),(220/251)), ((73169/100000),(860259/1000000)), ((126229/1000000),(407517/1000000)), ((88279/250000),(314889/500000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((213799/250000),1), ((26921/200000),(558181/1000000)), ((210981/1000000),(244643/500000)), ((902379/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(174929/200000)⟩, ⟨7,13,true,(736281/1000000)⟩, ⟨8,4,true,(278797/500000)⟩, ⟨8,5,false,(860259/1000000)⟩, ⟨8,13,true,(902379/1000000)⟩, ⟨9,6,true,(126229/1000000)⟩, ⟨10,6,false,(407517/1000000)⟩, ⟨10,7,false,(314889/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(221767/500000)), ((31/251),(58061/125000)), ((66939/125000),(174929/200000)), ((529671/1000000),(220/251)), ((278797/500000),(220/251)), ((73169/100000),(860259/1000000)), ((126229/1000000),(50021/125000)), ((355839/1000000),(314889/500000)), ((194631/500000),(421043/500000)), ((123811/1000000),(447677/1000000)), ((213799/250000),1), ((26921/200000),(558181/1000000)), ((210981/1000000),(244643/500000)), ((902379/1000000),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(123811/1000000)⟩, ⟨12,8,true,(194631/500000)⟩, ⟨13,8,false,(421043/500000)⟩, ⟨14,9,false,(240931/500000)⟩, ⟨15,0,false,(221767/500000)⟩, ⟨15,6,false,(50021/125000)⟩, ⟨15,7,true,(355839/1000000)⟩, ⟨16,9,false,(447677/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123811/1000000),(221767/500000)), ((31/251),(58061/125000)), ((278797/500000),(174929/200000)), ((529671/1000000),(860259/1000000)), ((278797/500000),(174929/200000)), ((73169/100000),(860259/1000000)), ((35299/250000),(193553/500000)), ((378451/1000000),(314889/500000)), ((462561/1000000),(421043/500000)), ((123811/1000000),(447677/1000000)), ((213799/250000),1), ((26921/200000),(558181/1000000)), ((210981/1000000),(244643/500000)), ((902379/1000000),1)]
def cutGroup3 : List Cut := [⟨17,6,true,(35299/250000)⟩, ⟨18,6,false,(193553/500000)⟩, ⟨19,8,true,(462561/1000000)⟩, ⟨20,7,true,(378451/1000000)⟩, ⟨21,3,false,(860259/1000000)⟩, ⟨22,2,true,(278797/500000)⟩, ⟨22,4,false,(174929/200000)⟩, ⟨23,0,true,(123811/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62383/500000),(221767/500000)), ((2529/20000),(457391/1000000)), ((278797/500000),(5449/6250)), ((266871/500000),(34371/40000)), ((278797/500000),(5449/6250)), ((73169/100000),(34371/40000)), ((35299/250000),(193553/500000)), ((378451/1000000),(314889/500000)), ((462561/1000000),(421043/500000)), ((123811/1000000),(447677/1000000)), ((213799/250000),1), ((26921/200000),(558181/1000000)), ((210981/1000000),(244643/500000)), ((902379/1000000),1)]
def cutGroup4 : List Cut := [⟨24,2,false,(5449/6250)⟩, ⟨25,4,false,(5449/6250)⟩, ⟨26,3,false,(34371/40000)⟩, ⟨27,5,false,(34371/40000)⟩, ⟨28,1,true,(2529/20000)⟩, ⟨29,1,false,(457391/1000000)⟩, ⟨29,3,true,(266871/500000)⟩, ⟨30,0,true,(62383/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((73079/500000),(221767/500000)), ((130413/1000000),(225789/500000)), ((278797/500000),(5449/6250)), ((266871/500000),(34371/40000)), ((304231/500000),(5449/6250)), ((73603/100000),(34371/40000)), ((35299/250000),(193553/500000)), ((378451/1000000),(314889/500000)), ((462561/1000000),(421043/500000)), ((123811/1000000),(447677/1000000)), ((213799/250000),1), ((21071/125000),(269217/500000)), ((210981/1000000),(474359/1000000)), ((902379/1000000),1)]
def cutGroup5 : List Cut := [⟨31,0,true,(73079/500000)⟩, ⟨32,1,true,(130413/1000000)⟩, ⟨0,11,true,(21071/125000)⟩, ⟨1,4,true,(304231/500000)⟩, ⟨1,12,false,(474359/1000000)⟩, ⟨2,1,false,(225789/500000)⟩, ⟨3,11,false,(269217/500000)⟩, ⟨4,5,true,(73603/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((73079/500000),(221767/500000)), ((130413/1000000),(225789/500000)), ((278797/500000),(216339/250000)), ((266871/500000),(34371/40000)), ((304231/500000),(5449/6250)), ((73603/100000),(428979/500000)), ((35299/250000),(75049/200000)), ((378451/1000000),(610499/1000000)), ((462561/1000000),(421043/500000)), ((6327/50000),(447677/1000000)), ((218819/250000),1), ((21071/125000),(269217/500000)), ((108553/500000),(474359/1000000)), ((454217/500000),1)]
def cutGroup6 : List Cut := [⟨4,10,true,(218819/250000)⟩, ⟨5,12,true,(108553/500000)⟩, ⟨6,2,false,(216339/250000)⟩, ⟨8,5,false,(428979/500000)⟩, ⟨8,13,true,(454217/500000)⟩, ⟨10,6,false,(75049/200000)⟩, ⟨10,7,false,(610499/1000000)⟩, ⟨11,9,true,(6327/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((73079/500000),(50993/125000)), ((130413/1000000),(225789/500000)), ((278797/500000),(216339/250000)), ((266871/500000),(34371/40000)), ((304231/500000),(5449/6250)), ((73603/100000),(428979/500000)), ((146011/1000000),(36521/100000)), ((39111/100000),(610499/1000000)), ((462561/1000000),(413637/500000)), ((171333/1000000),(212513/500000)), ((218819/250000),1), ((21071/125000),(269217/500000)), ((108553/500000),(474359/1000000)), ((454217/500000),1)]
def cutGroup7 : List Cut := [⟨13,8,false,(413637/500000)⟩, ⟨15,0,false,(50993/125000)⟩, ⟨15,6,false,(36521/100000)⟩, ⟨15,7,true,(39111/100000)⟩, ⟨33,6,true,(17949/125000)⟩, ⟨16,9,false,(212513/500000)⟩, ⟨17,6,true,(146011/1000000)⟩, ⟨34,9,true,(171333/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((73079/500000),(50993/125000)), ((130413/1000000),(225789/500000)), ((304231/500000),(865099/1000000)), ((266871/500000),(5353/6250)), ((304231/500000),(865099/1000000)), ((73603/100000),(428979/500000)), ((146011/1000000),(36521/100000)), ((199293/500000),(610499/1000000)), ((58777/125000),(413637/500000)), ((171333/1000000),(212513/500000)), ((218819/250000),1), ((21071/125000),(269217/500000)), ((108553/500000),(474359/1000000)), ((454217/500000),1)]
def cutGroup8 : List Cut := [⟨19,8,true,(58777/125000)⟩, ⟨20,7,true,(199293/500000)⟩, ⟨21,3,false,(428979/500000)⟩, ⟨22,2,true,(304231/500000)⟩, ⟨22,4,false,(216339/250000)⟩, ⟨24,2,false,(865099/1000000)⟩, ⟨25,4,false,(865099/1000000)⟩, ⟨26,3,false,(5353/6250)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((168383/1000000),(50993/125000)), ((144391/1000000),(449211/1000000)), ((304231/500000),(865099/1000000)), ((542807/1000000),(5353/6250)), ((304231/500000),(865099/1000000)), ((73603/100000),(5353/6250)), ((146011/1000000),(69469/200000)), ((199293/500000),(610499/1000000)), ((58777/125000),(413637/500000)), ((171333/1000000),(212513/500000)), ((218819/250000),1), ((214457/1000000),(269217/500000)), ((108553/500000),(474359/1000000)), ((454217/500000),1)]
def cutGroup9 : List Cut := [⟨27,5,false,(5353/6250)⟩, ⟨28,1,true,(65463/500000)⟩, ⟨29,1,false,(449211/1000000)⟩, ⟨29,3,true,(542807/1000000)⟩, ⟨35,6,false,(69469/200000)⟩, ⟨31,0,true,(168383/1000000)⟩, ⟨36,1,true,(144391/1000000)⟩, ⟨0,11,true,(214457/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((168383/1000000),(50993/125000)), ((144391/1000000),(221733/500000)), ((304231/500000),(427573/500000)), ((542807/1000000),(5353/6250)), ((625209/1000000),(865099/1000000)), ((370307/500000),(5353/6250)), ((146011/1000000),(69469/200000)), ((199293/500000),(610499/1000000)), ((58777/125000),(413637/500000)), ((171333/1000000),(212513/500000)), ((221063/250000),1), ((214457/1000000),(530397/1000000)), ((110699/500000),(114249/250000)), ((454217/500000),1)]
def cutGroup10 : List Cut := [⟨1,4,true,(625209/1000000)⟩, ⟨1,12,false,(114249/250000)⟩, ⟨2,1,false,(221733/500000)⟩, ⟨3,11,false,(530397/1000000)⟩, ⟨4,5,true,(370307/500000)⟩, ⟨4,10,true,(221063/250000)⟩, ⟨5,12,true,(110699/500000)⟩, ⟨6,2,false,(427573/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((168383/1000000),(195143/500000)), ((144391/1000000),(221733/500000)), ((304231/500000),(427573/500000)), ((542807/1000000),(5353/6250)), ((625209/1000000),(865099/1000000)), ((370307/500000),(855523/1000000)), ((40489/250000),(10559/31250)), ((83249/200000),(120139/200000)), ((58777/125000),(409223/500000)), ((171333/1000000),(212513/500000)), ((221063/250000),1), ((214457/1000000),(530397/1000000)), ((110699/500000),(114249/250000)), ((457249/500000),1)]
def cutGroup11 : List Cut := [⟨8,5,false,(855523/1000000)⟩, ⟨8,13,true,(457249/500000)⟩, ⟨10,7,false,(120139/200000)⟩, ⟨13,8,false,(409223/500000)⟩, ⟨15,0,false,(195143/500000)⟩, ⟨15,6,false,(10559/31250)⟩, ⟨15,7,true,(83249/200000)⟩, ⟨33,6,true,(40489/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((168383/1000000),(195143/500000)), ((144391/1000000),(221733/500000)), ((625209/1000000),(85493/100000)), ((542807/1000000),(855523/1000000)), ((625209/1000000),(427573/500000)), ((370307/500000),(855523/1000000)), ((40489/250000),(10559/31250)), ((105029/250000),(120139/200000)), ((479943/1000000),(409223/500000)), ((177413/1000000),(414797/1000000)), ((221063/250000),1), ((214457/1000000),(530397/1000000)), ((110699/500000),(114249/250000)), ((457249/500000),1)]
def cutGroup12 : List Cut := [⟨16,9,false,(414797/1000000)⟩, ⟨34,9,true,(177413/1000000)⟩, ⟨19,8,true,(479943/1000000)⟩, ⟨20,7,true,(105029/250000)⟩, ⟨21,3,false,(855523/1000000)⟩, ⟨22,2,true,(625209/1000000)⟩, ⟨22,4,false,(427573/500000)⟩, ⟨24,2,false,(85493/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨25,4,false,(85493/100000)⟩, ⟨26,3,false,(213301/250000)⟩, ⟨27,5,false,(213301/250000)⟩, ⟨29,1,false,(87457/200000)⟩, ⟨29,3,true,(561133/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact coordinate_bounds p hbox hs hstate45


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-188462036811/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((2620573551/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3004880637/12500000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-3036915879/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-1062791861/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-109173155717/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-208197215567/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-30834592017/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-287321/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-20187231213/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2477328871/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-89460746737/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-44424222491/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-71807931277/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-119181984339/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((101615981/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-15807224709/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((43364636157/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (7,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨189, false, (124959411093/250000000000)⟩, ⟨368, false, (235421540593/500000000000)⟩, ⟨138, false, (651382158337/1000000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨123, false, (151558679239/250000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨45, false, (2344264661/4000000000)⟩, ⟨39, false, (393962339639/500000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨12, false, (59892390197/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨156, true, (129487737087/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (58717030867/100000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (125122885563/250000000000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (10697575713/50000000000)⟩, ⟨39, true, (51768825017/125000000000)⟩, ⟨35, true, (625209/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (124959411093/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((124959411093/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (235421540593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((235421540593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (651382158337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((651382158337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (213301/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((213301/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (839094309801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((839094309801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (10203862221/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((10203862221/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (113525626011/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((113525626011/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (806593574463/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((806593574463/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (376247107087/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((376247107087/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (39681069229/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((39681069229/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (213301/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((213301/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (292903076603/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((292903076603/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (151558679239/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((151558679239/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (151558679239/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((151558679239/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (205354077137/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((205354077137/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (684821/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((684821/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (131713995311/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((131713995311/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (58547401753/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((58547401753/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (1489325871/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1489325871/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2344264661/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2344264661/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (393962339639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((393962339639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (51007109723/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((51007109723/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (58547401753/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((58547401753/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (90310887727/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((90310887727/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (59892390197/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((59892390197/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (66325299651/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-66325299651/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (129487737087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-129487737087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (36699/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-36699/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (625209/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-625209/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (58717030867/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-58717030867/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (14507/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-14507/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (125122885563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-125122885563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (248892119013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-248892119013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (132425930183/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-132425930183/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10318930771/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10318930771/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (209677863349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-209677863349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10697575713/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10697575713/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (51768825017/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-51768825017/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (625209/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-625209/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,7,8⟩
def clause : Clause := [[(-1,[15, 78]), (1,[57, 18]), (-1,[58, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [[(-1,[245, 128]), (1,[124, 258]), (-1,[248, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,8,9⟩
def clause : Clause := [[(1,[124, 289]), (-1,[248, 129]), (-1,[249, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,4,7⟩
def clause : Clause := [[(1,[28, 478]), (-1,[48, 278]), (-1,[78, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(1,[28, 578]), (-1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (-1,[67, 238]), (1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 7 8
def clause : Clause := [[(1,[57, 138]), (-1,[578, 13]), (-1,[78, 135]), (-1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 2 7 8
def clause : Clause := [[(1,[27, 368]), (-1,[278, 36]), (-1,[78, 236]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 2 7 8
def clause : Clause := [[(1,[27, 168]), (-1,[278, 16]), (-1,[78, 126]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(1,[128, 679]), (-1,[189, 267]), (-1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 2 5 1 8
def clause : Clause := [[(1,[125, 689]), (-1,[158, 269]), (-1,[128, 569]), (-1,[258, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(1,[124, 279]), (-1,[247, 129]), (-1,[249, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [[(1,[125, 179]), (-1,[127, 159]), (-1,[129, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨8,0,2,7,9⟩
def clause : Clause := [[(1,[28, 789]), (-1,[78, 289]), (-1,[89, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 5 8 9
def clause : Clause := [[(-1,[258, 69]), (-1,[589, 26]), (-1,[289, 56]), (1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 6 2 3 7 8
def clause : Clause := [[(1,[237, 168]), (-1,[378, 126]), (-1,[278, 136]), (-1,[238, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (9,5,4,8,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(1,[67]), (-1,[78]), (-1,[68]), (1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(-1,[127, 189]), (1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,0,2,5,1⟩
def clause : Clause := [[(-1,[28, 158]), (1,[58, 128]), (-1,[18, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,3,1,8)
def clause : Clause := [[(-1,[123]), (1,[128]), (1,[238]), (-1,[138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(-1,[26, 468]), (-1,[46, 268]), (1,[68, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (1,[589, 46]), (-1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (-1,[189]), (1,[169]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,2,3,8,9⟩
def clause : Clause := [[(-1,[123, 189]), (1,[128, 139]), (-1,[129, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (1,[128, 169]), (-1,[129, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,2,6,7⟩
def clause : Clause := [[(1,[28, 678]), (-1,[68, 278]), (-1,[78, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,2,4,1,7⟩
def clause : Clause := [[(-1,[248, 178]), (1,[128, 478]), (-1,[278, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (-1,[378]), (1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (1,[267, 378]), (-1,[278, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 1 3 6 7 8
def clause : Clause := [[(-1,[367, 128]), (-1,[678, 123]), (-1,[378, 126]), (1,[368, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 1 7 0 5 6 9
def clause : Clause := [[(-1,[56, 179]), (1,[569, 17]), (-1,[69, 157]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 58, 43], ⟨27, false, (53111/200000)⟩⟩, ⟨.polynomial 1, [66, 63, 31], ⟨15, true, (315487/1000000)⟩⟩, ⟨.polynomial 2, [18, 67, 61], ⟨569, false, (42607/125000)⟩⟩, ⟨.polynomial 3, [75, 66, 72, 71, 23], ⟨25, true, (127157/500000)⟩⟩, ⟨.polynomial 4, [0, 63, 73, 69, 20], ⟨26, true, (94139/1000000)⟩⟩, ⟨.polynomial 5, [73, 64, 72, 70, 21], ⟨36, true, (91733/500000)⟩⟩, ⟨.polynomial 6, [4, 64, 70, 67, 21], ⟨57, true, (213691/1000000)⟩⟩, ⟨.polynomial 7, [61, 53, 58, 56, 17], ⟨258, true, (331531/1000000)⟩⟩]
def state0 : List Endpoint := [⟨258, true, (331531/1000000)⟩, ⟨57, true, (213691/1000000)⟩, ⟨36, true, (91733/500000)⟩, ⟨26, true, (94139/1000000)⟩, ⟨25, true, (127157/500000)⟩, ⟨569, false, (42607/125000)⟩, ⟨15, true, (315487/1000000)⟩, ⟨27, false, (53111/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 53, 58, 54, 18], ⟨289, true, (496133/1000000)⟩⟩, ⟨.polynomial 9, [73, 40, 72, 41, 28], ⟨589, true, (55409/500000)⟩⟩, ⟨.polynomial 10, [63, 48, 58, 51, 22], ⟨146, true, (3833/20000)⟩⟩, ⟨.polynomial 11, [60, 49, 59, 50, 23], ⟨156, true, (172689/1000000)⟩⟩, ⟨.polynomial 12, [69, 40, 57, 51, 21], ⟨139, true, (31561/125000)⟩⟩, ⟨.polynomial 13, [59, 41, 58, 42, 22], ⟨189, true, (19791/100000)⟩⟩, ⟨.polynomial 14, [84, 46, 78, 65, 22], ⟨48, true, (47491/250000)⟩⟩, ⟨.polynomial 15, [0, 58, 73, 66, 38], ⟨478, true, (19317/200000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (19317/200000)⟩, ⟨48, true, (47491/250000)⟩, ⟨189, true, (19791/100000)⟩, ⟨139, true, (31561/125000)⟩, ⟨156, true, (172689/1000000)⟩, ⟨146, true, (3833/20000)⟩, ⟨589, true, (55409/500000)⟩, ⟨289, true, (496133/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 59, 74, 8, 39], ⟨578, true, (154649/1000000)⟩⟩, ⟨.polynomial 17, [68, 46, 63, 49, 25], ⟨148, true, (104363/500000)⟩⟩, ⟨.polynomial 18, [75, 83, 56, 14, 66, 86, 35], ⟨236, true, (92013/500000)⟩⟩, ⟨.polynomial 19, [67, 12, 46, 15, 66, 84, 36], ⟨267, true, (59329/500000)⟩⟩, ⟨.polynomial 20, [74, 82, 53, 15, 73, 85, 29], ⟨46, true, (29797/250000)⟩⟩, ⟨.polynomial 21, [50, 16, 67, 86, 13, 83, 30], ⟨68, true, (159513/1000000)⟩⟩, ⟨.polynomial 22, [64, 69, 55, 78, 61, 74, 25], ⟨257, true, (131587/1000000)⟩⟩, ⟨.polynomial 23, [17, 66, 59, 93, 83, 78, 28], ⟨37, true, (25313/250000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (25313/250000)⟩, ⟨257, true, (131587/1000000)⟩, ⟨68, true, (159513/1000000)⟩, ⟨46, true, (29797/250000)⟩, ⟨267, true, (59329/500000)⟩, ⟨236, true, (92013/500000)⟩, ⟨148, true, (104363/500000)⟩, ⟨578, true, (154649/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 70, 57, 79, 63, 75, 27], ⟨258, true, (169223/500000)⟩⟩, ⟨.polynomial 25, [90, 12, 84, 64, 88, 63, 47], ⟨569, true, (22967/125000)⟩⟩, ⟨.polynomial 25, [91, 13, 85, 65, 89, 64, 23], ⟨13, true, (78899/250000)⟩⟩, ⟨.polynomial 26, [10, 0, 85, 66, 91, 64, 29], ⟨57, true, (224063/1000000)⟩⟩, ⟨.polynomial 27, [71, 22, 86, 9, 98, 64, 29], ⟨27, true, (127693/1000000)⟩⟩, ⟨.polynomial 28, [15, 10, 20, 67, 74, 64, 36], ⟨369, true, (198863/1000000)⟩⟩, ⟨.polynomial 29, [73, 92, 88, 78, 100, 57, 29], ⟨168, true, (162847/1000000)⟩⟩, ⟨.polynomial 30, [17, 11, 22, 58, 76, 56, 38], ⟨679, true, (118487/1000000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (118487/1000000)⟩, ⟨168, true, (162847/1000000)⟩, ⟨369, true, (198863/1000000)⟩, ⟨27, true, (127693/1000000)⟩, ⟨57, true, (224063/1000000)⟩, ⟨13, true, (78899/250000)⟩, ⟨569, true, (22967/125000)⟩, ⟨258, true, (169223/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [61, 76, 78, 6, 7, 58, 41], ⟨689, true, (119597/500000)⟩⟩, ⟨.polynomial 32, [28, 92, 77], ⟨29, true, (280139/1000000)⟩⟩, ⟨.polynomial 33, [5, 92, 77], ⟨28, true, (313693/1000000)⟩⟩, ⟨.polynomial 34, [29, 94, 5], ⟨39, true, (475329/1000000)⟩⟩, ⟨.polynomial 35, [15, 98, 25], ⟨14, true, (201919/500000)⟩⟩, ⟨.polynomial 36, [102, 99, 25], ⟨15, true, (358689/1000000)⟩⟩, ⟨.polynomial 37, [103, 97, 12], ⟨59, true, (46217/125000)⟩⟩, ⟨.polynomial 38, [101, 17, 8], ⟨18, true, (1298/3125)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (1298/3125)⟩, ⟨59, true, (46217/125000)⟩, ⟨15, true, (358689/1000000)⟩, ⟨14, true, (201919/500000)⟩, ⟨39, true, (475329/1000000)⟩, ⟨28, true, (313693/1000000)⟩, ⟨29, true, (280139/1000000)⟩, ⟨689, true, (119597/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [100, 99, 8], ⟨79, true, (304487/1000000)⟩⟩, ⟨.polynomial 40, [19, 100, 8], ⟨89, true, (491707/1000000)⟩⟩, ⟨.polynomial 41, [23, 90, 80], ⟨123, true, (185013/500000)⟩⟩, ⟨.polynomial 42, [95, 86, 27], ⟨248, true, (56517/200000)⟩⟩, ⟨.polynomial 43, [21, 87, 27], ⟨258, true, (94809/250000)⟩⟩, ⟨.polynomial 44, [93, 25, 72], ⟨127, true, (152329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [69, 89, 104, 17, 70, 61], ⟨17, false, (116103/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [70, 90, 105, 18, 118, 54], ⟨127, false, (113799/250000)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (113799/250000)⟩, ⟨17, false, (116103/250000)⟩, ⟨127, true, (152329/500000)⟩, ⟨258, true, (94809/250000)⟩, ⟨248, true, (56517/200000)⟩, ⟨123, true, (185013/500000)⟩, ⟨89, true, (491707/1000000)⟩, ⟨79, true, (304487/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨127, false, (113799/250000)⟩, ⟨17, false, (116103/250000)⟩, ⟨127, true, (152329/500000)⟩, ⟨258, true, (94809/250000)⟩, ⟨248, true, (56517/200000)⟩, ⟨123, true, (185013/500000)⟩, ⟨89, true, (491707/1000000)⟩, ⟨79, true, (304487/1000000)⟩, ⟨18, true, (1298/3125)⟩, ⟨59, true, (46217/125000)⟩, ⟨15, true, (358689/1000000)⟩, ⟨14, true, (201919/500000)⟩, ⟨39, true, (475329/1000000)⟩, ⟨28, true, (313693/1000000)⟩, ⟨29, true, (280139/1000000)⟩, ⟨369, true, (198863/1000000)⟩, ⟨27, true, (127693/1000000)⟩, ⟨57, true, (224063/1000000)⟩, ⟨569, true, (22967/125000)⟩, ⟨37, true, (25313/250000)⟩, ⟨257, true, (131587/1000000)⟩, ⟨46, true, (29797/250000)⟩, ⟨148, true, (104363/500000)⟩, ⟨189, true, (19791/100000)⟩, ⟨156, true, (172689/1000000)⟩, ⟨589, true, (55409/500000)⟩, ⟨289, true, (496133/1000000)⟩, ⟨25, true, (127157/500000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨368, false, (235421540593/500000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨12, false, (59892390197/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (125122885563/250000000000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (10697575713/50000000000)⟩, ⟨35, true, (625209/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 25, 27, 30, 34, 36, 38, 39, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 106, 107, 110, 112, 113, 114, 116, 119, 120] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [48, 62, 74, 16, 79, 71, 54], ⟨457, true, (141261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [49, 63, 75, 17, 12, 71, 23], ⟨147, true, (342291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [50, 64, 76, 18, 79, 5], ⟨578, true, (82237/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [51, 65, 77, 19, 11, 68], ⟨178, true, (114239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [52, 66, 78, 20, 10, 30], ⟨789, true, (4069/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [51, 61, 79, 24, 15, 65, 57], ⟨157, true, (48761/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 30, 82, 84, 22, 26, 8], ⟨267, true, (156421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [51, 31, 83, 85, 20, 10, 72], ⟨268, true, (192257/500000)⟩⟩]
def state6 : List Endpoint := [⟨268, true, (192257/500000)⟩, ⟨267, true, (156421/1000000)⟩, ⟨157, true, (48761/125000)⟩, ⟨789, true, (4069/20000)⟩, ⟨178, true, (114239/500000)⟩, ⟨578, true, (82237/500000)⟩, ⟨147, true, (342291/1000000)⟩, ⟨457, true, (141261/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [52, 32, 84, 86, 82, 5, 4], ⟨678, true, (125873/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [52, 27, 84, 87, 36, 23], ⟨26, true, (94341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [53, 28, 85, 88, 90, 22], ⟨36, true, (38853/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,7, false⟩, [54, 29, 86, 89, 28, 18], ⟨67, true, (93299/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [55, 30, 87, 90, 89, 18], ⟨68, true, (160819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [56, 31, 88, 91, 54, 38], ⟨689, false, (63983/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [15, 64, 2, 90, 93, 69, 13], ⟨456, true, (156929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [55, 76, 84, 88, 5, 4, 36], ⟨67, true, (113481/1000000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (113481/1000000)⟩, ⟨456, true, (156929/1000000)⟩, ⟨689, false, (63983/125000)⟩, ⟨68, true, (160819/1000000)⟩, ⟨67, true, (93299/1000000)⟩, ⟨36, true, (38853/200000)⟩, ⟨26, true, (94341/1000000)⟩, ⟨678, true, (125873/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 0,2, true⟩, [16, 66, 9, 82, 65, 44], ⟨26, false, (231353/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [17, 67, 10, 83, 55, 86], ⟨246, false, (121393/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [18, 68, 11, 84, 88, 16], ⟨146, true, (20521/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [19, 69, 12, 85, 86, 13], ⟨156, true, (2843/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [20, 70, 13, 86, 85, 16], ⟨168, true, (188469/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [21, 71, 14, 87, 47, 44, 16], ⟨689, true, (259971/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [57, 1, 14, 88, 27, 94], ⟨236, true, (187119/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,8, true⟩, [58, 19, 85, 25, 27, 45], ⟨478, true, (104111/1000000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (104111/1000000)⟩, ⟨236, true, (187119/1000000)⟩, ⟨689, true, (259971/1000000)⟩, ⟨168, true, (188469/1000000)⟩, ⟨156, true, (2843/15625)⟩, ⟨146, true, (20521/100000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [54, 15, 80, 81, 106, 14, 37], ⟨27, true, (27371/200000)⟩⟩, ⟨.polynomial 45, [75, 16], ⟨128, true, (725723/1000000)⟩⟩, ⟨.polynomial 0, [1, 100, 88], ⟨28, true, (64571/200000)⟩⟩, ⟨.polynomial 46, [17, 102, 90], ⟨29, true, (280341/1000000)⟩⟩, ⟨.polynomial 47, [17, 104, 87], ⟨13, true, (76053/200000)⟩⟩, ⟨.polynomial 48, [18, 104, 44], ⟨39, true, (30383/62500)⟩⟩, ⟨.polynomial 1, [108, 106, 10], ⟨15, true, (22997/62500)⟩⟩, ⟨.polynomial 49, [107, 15, 81], ⟨17, true, (299481/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (299481/1000000)⟩, ⟨15, true, (22997/62500)⟩, ⟨39, true, (30383/62500)⟩, ⟨13, true, (76053/200000)⟩, ⟨29, true, (280341/1000000)⟩, ⟨28, true, (64571/200000)⟩, ⟨128, true, (725723/1000000)⟩, ⟨27, true, (27371/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (299481/1000000)⟩, ⟨15, true, (22997/62500)⟩, ⟨39, true, (30383/62500)⟩, ⟨13, true, (76053/200000)⟩, ⟨29, true, (280341/1000000)⟩, ⟨28, true, (64571/200000)⟩, ⟨128, true, (725723/1000000)⟩, ⟨478, true, (104111/1000000)⟩, ⟨236, true, (187119/1000000)⟩, ⟨689, true, (259971/1000000)⟩, ⟨156, true, (2843/15625)⟩, ⟨146, true, (20521/100000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨456, true, (156929/1000000)⟩, ⟨689, false, (63983/125000)⟩, ⟨68, true, (160819/1000000)⟩, ⟨678, true, (125873/1000000)⟩, ⟨268, true, (192257/500000)⟩, ⟨267, true, (156421/1000000)⟩, ⟨157, true, (48761/125000)⟩, ⟨178, true, (114239/500000)⟩, ⟨578, true, (82237/500000)⟩, ⟨147, true, (342291/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨59, true, (46217/125000)⟩, ⟨257, true, (131587/1000000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (10697575713/50000000000)⟩, ⟨35, true, (625209/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 23, 24, 25, 26, 28, 29, 30, 31, 32, 41, 52, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [16, 71, 9], ⟨89, true, (51379/100000)⟩⟩, ⟨.polynomial 51, [9, 64, 58], ⟨123, true, (373119/1000000)⟩⟩, ⟨.polynomial 52, [67, 62, 9], ⟨248, true, (290111/1000000)⟩⟩, ⟨.polynomial 53, [30, 63, 25], ⟨258, true, (389061/1000000)⟩⟩, ⟨.polynomial 54, [67, 23, 52], ⟨127, true, (342421/1000000)⟩⟩, ⟨.polynomial 55, [39, 0, 65], ⟨178, false, (371173/1000000)⟩⟩, ⟨.polynomial 56, [61, 60, 23], ⟨368, true, (311873/1000000)⟩⟩, ⟨.polynomial 57, [12, 33, 11, 80, 47], ⟨25, true, (57689/200000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (57689/200000)⟩, ⟨368, true, (311873/1000000)⟩, ⟨178, false, (371173/1000000)⟩, ⟨127, true, (342421/1000000)⟩, ⟨258, true, (389061/1000000)⟩, ⟨248, true, (290111/1000000)⟩, ⟨123, true, (373119/1000000)⟩, ⟨89, true, (51379/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [84, 79, 10, 82, 50], ⟨36, true, (196171/1000000)⟩⟩, ⟨.polynomial 58, [83, 8, 82, 80, 51], ⟨68, true, (164717/1000000)⟩⟩, ⟨.polynomial 59, [75, 72, 74, 5, 47], ⟨279, true, (230189/1000000)⟩⟩, ⟨.polynomial 8, [8, 73, 75, 17, 48], ⟨289, true, (20731/40000)⟩⟩, ⟨.polynomial 60, [9, 63, 76, 64, 50], ⟨489, true, (62541/500000)⟩⟩, ⟨.polynomial 12, [11, 62, 75, 71, 49], ⟨139, true, (263517/1000000)⟩⟩, ⟨.polynomial 61, [9, 63, 76, 34, 50], ⟨179, true, (88631/500000)⟩⟩, ⟨.polynomial 13, [21, 64, 77, 65, 51], ⟨189, true, (201627/1000000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (201627/1000000)⟩, ⟨179, true, (88631/500000)⟩, ⟨139, true, (263517/1000000)⟩, ⟨489, true, (62541/500000)⟩, ⟨289, true, (20731/40000)⟩, ⟨279, true, (230189/1000000)⟩, ⟨68, true, (164717/1000000)⟩, ⟨36, true, (196171/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [79, 37, 22, 64, 41], ⟨168, true, (3899/20000)⟩⟩, ⟨.polynomial 63, [80, 2, 79, 65, 42], ⟨169, true, (93217/1000000)⟩⟩, ⟨.polynomial 64, [8, 79, 89, 36, 33], ⟨26, true, (99789/1000000)⟩⟩, ⟨.polynomial 65, [19, 79, 89, 14, 13], ⟨27, true, (160833/1000000)⟩⟩, ⟨.polynomial 66, [85, 41, 80, 43, 45], ⟨478, true, (29153/250000)⟩⟩, ⟨.polynomial 16, [94, 81, 91, 17, 68], ⟨578, true, (166497/1000000)⟩⟩, ⟨.polynomial 67, [92, 10, 21, 82, 69], ⟨789, true, (212559/1000000)⟩⟩, ⟨.polynomial 17, [20, 73, 29, 75, 58], ⟨148, true, (27193/125000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (27193/125000)⟩, ⟨789, true, (212559/1000000)⟩, ⟨578, true, (166497/1000000)⟩, ⟨478, true, (29153/250000)⟩, ⟨27, true, (160833/1000000)⟩, ⟨26, true, (99789/1000000)⟩, ⟨169, true, (93217/1000000)⟩, ⟨168, true, (3899/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [50, 11, 23, 75, 68], ⟨589, true, (126271/1000000)⟩⟩, ⟨.polynomial 18, [23, 99, 82, 17, 88, 101, 68], ⟨236, true, (102199/500000)⟩⟩, ⟨.polynomial 21, [76, 7, 32, 100, 22, 98, 62], ⟨68, true, (172333/1000000)⟩⟩, ⟨.polynomial 69, [102, 90, 41, 104, 101, 93, 63], ⟨46, true, (30263/250000)⟩⟩, ⟨.polynomial 70, [101, 89, 3, 9, 54, 46, 68], ⟨256, true, (29487/125000)⟩⟩, ⟨.polynomial 71, [32, 89, 85, 34, 29, 97, 63], ⟨37, true, (115599/1000000)⟩⟩, ⟨.polynomial 25, [104, 16, 101, 88, 56, 87, 76], ⟨569, true, (199901/1000000)⟩⟩, ⟨.polynomial 72, [98, 87, 55, 29, 96, 89, 61], ⟨257, true, (152419/1000000)⟩⟩]
def state13 : List Endpoint := [⟨257, true, (152419/1000000)⟩, ⟨569, true, (199901/1000000)⟩, ⟨37, true, (115599/1000000)⟩, ⟨256, true, (29487/125000)⟩, ⟨46, true, (30263/250000)⟩, ⟨68, true, (172333/1000000)⟩, ⟨236, true, (102199/500000)⟩, ⟨589, true, (126271/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [16, 6, 20, 89, 94, 25, 66], ⟨369, true, (218727/1000000)⟩⟩, ⟨.polynomial 31, [83, 94, 39, 2, 29, 15, 69], ⟨689, true, (133679/500000)⟩⟩, ⟨.polynomial 32, [15, 105, 95], ⟨29, true, (285789/1000000)⟩⟩, ⟨.polynomial 33, [15, 105, 95], ⟨28, true, (346833/1000000)⟩⟩, ⟨.polynomial 34, [27, 107, 3], ⟨39, true, (253949/500000)⟩⟩, ⟨.polynomial 35, [9, 109, 48], ⟨14, true, (209631/500000)⟩⟩, ⟨.polynomial 37, [112, 109, 7], ⟨59, true, (385901/1000000)⟩⟩, ⟨.polynomial 38, [111, 12, 22], ⟨18, true, (460283/1000000)⟩⟩]
def state14 : List Endpoint := [⟨18, true, (460283/1000000)⟩, ⟨59, true, (385901/1000000)⟩, ⟨14, true, (209631/500000)⟩, ⟨39, true, (253949/500000)⟩, ⟨28, true, (346833/1000000)⟩, ⟨29, true, (285789/1000000)⟩, ⟨689, true, (133679/500000)⟩, ⟨369, true, (218727/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨18, true, (460283/1000000)⟩, ⟨59, true, (385901/1000000)⟩, ⟨14, true, (209631/500000)⟩, ⟨39, true, (253949/500000)⟩, ⟨28, true, (346833/1000000)⟩, ⟨29, true, (285789/1000000)⟩, ⟨689, true, (133679/500000)⟩, ⟨369, true, (218727/1000000)⟩, ⟨257, true, (152419/1000000)⟩, ⟨569, true, (199901/1000000)⟩, ⟨37, true, (115599/1000000)⟩, ⟨256, true, (29487/125000)⟩, ⟨46, true, (30263/250000)⟩, ⟨68, true, (172333/1000000)⟩, ⟨236, true, (102199/500000)⟩, ⟨589, true, (126271/1000000)⟩, ⟨148, true, (27193/125000)⟩, ⟨789, true, (212559/1000000)⟩, ⟨578, true, (166497/1000000)⟩, ⟨478, true, (29153/250000)⟩, ⟨27, true, (160833/1000000)⟩, ⟨169, true, (93217/1000000)⟩, ⟨189, true, (201627/1000000)⟩, ⟨179, true, (88631/500000)⟩, ⟨279, true, (230189/1000000)⟩, ⟨25, true, (57689/200000)⟩, ⟨127, true, (342421/1000000)⟩, ⟨15, true, (22997/62500)⟩, ⟨128, true, (725723/1000000)⟩, ⟨156, true, (2843/15625)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 29, 32, 35, 41, 46, 50, 52, 53, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [13, 76, 6], ⟨89, true, (532691/1000000)⟩⟩, ⟨.polynomial 41, [15, 69, 64], ⟨123, true, (195199/500000)⟩⟩, ⟨.polynomial 42, [72, 68, 21], ⟨248, true, (75653/250000)⟩⟩, ⟨.polynomial 73, [14, 71, 32], ⟨125, true, (7982/15625)⟩⟩, ⟨.polynomial 43, [12, 70, 22], ⟨258, true, (102979/250000)⟩⟩, ⟨.polynomial 74, [73, 72, 26], ⟨129, true, (279217/1000000)⟩⟩, ⟨.polynomial 75, [72, 30, 23], ⟨289, true, (133937/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [60, 73, 82, 27, 9, 78, 23], ⟨147, true, (350653/1000000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (350653/1000000)⟩, ⟨289, true, (133937/250000)⟩, ⟨129, true, (279217/1000000)⟩, ⟨258, true, (102979/250000)⟩, ⟨125, true, (7982/15625)⟩, ⟨248, true, (75653/250000)⟩, ⟨123, true, (195199/500000)⟩, ⟨89, true, (532691/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [61, 74, 83, 28, 86, 3], ⟨578, true, (42801/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [62, 75, 84, 29, 9, 37], ⟨178, true, (30533/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [63, 76, 85, 30, 9, 3], ⟨789, true, (4401/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [62, 71, 86, 21, 38, 75, 67], ⟨157, true, (391777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [61, 41, 89, 91, 32, 20, 38], ⟨267, true, (92607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [62, 42, 90, 92, 17, 8, 41], ⟨268, true, (104339/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [63, 43, 91, 93, 89, 5, 4], ⟨678, true, (129449/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [63, 24, 91, 94, 40, 20], ⟨26, true, (101363/1000000)⟩⟩]
def state16 : List Endpoint := [⟨26, true, (101363/1000000)⟩, ⟨678, true, (129449/1000000)⟩, ⟨268, true, (104339/250000)⟩, ⟨267, true, (92607/500000)⟩, ⟨157, true, (391777/1000000)⟩, ⟨789, true, (4401/20000)⟩, ⟨178, true, (30533/125000)⟩, ⟨578, true, (42801/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 25, 92, 95, 96, 19], ⟨36, true, (100007/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [65, 26, 93, 96, 63, 32], ⟨689, false, (509137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [63, 83, 88, 92, 2, 1, 30], ⟨67, true, (119517/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [52, 73, 6, 87, 90, 11], ⟨146, true, (206919/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [53, 74, 7, 88, 16, 8], ⟨156, true, (184413/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [54, 75, 8, 89, 49, 11], ⟨168, true, (7927/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [55, 76, 9, 90, 16, 45], ⟨169, true, (46631/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [56, 77, 10, 91, 16, 45, 12], ⟨689, true, (136827/500000)⟩⟩]
def state17 : List Endpoint := [⟨689, true, (136827/500000)⟩, ⟨169, true, (46631/500000)⟩, ⟨168, true, (7927/40000)⟩, ⟨156, true, (184413/1000000)⟩, ⟨146, true, (206919/1000000)⟩, ⟨67, true, (119517/1000000)⟩, ⟨689, false, (509137/1000000)⟩, ⟨36, true, (100007/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [64, 2, 10, 92, 22, 97], ⟨236, true, (106363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [65, 3, 11, 93, 65], ⟨168, false, (148119/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,8, true⟩, [66, 16, 92, 52, 23, 42], ⟨478, true, (116723/1000000)⟩⟩, ⟨.polynomial 45, [81, 12], ⟨128, true, (729299/1000000)⟩⟩, ⟨.polynomial 48, [11, 104, 35], ⟨39, true, (511741/1000000)⟩⟩, ⟨.polynomial 49, [106, 10, 83], ⟨17, true, (305517/1000000)⟩⟩, ⟨.polynomial 50, [43, 106, 6], ⟨89, true, (538987/1000000)⟩⟩, ⟨.polynomial 51, [6, 99, 94], ⟨123, true, (199363/500000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (199363/500000)⟩, ⟨89, true, (538987/1000000)⟩, ⟨17, true, (305517/1000000)⟩, ⟨39, true, (511741/1000000)⟩, ⟨128, true, (729299/1000000)⟩, ⟨478, true, (116723/1000000)⟩, ⟨168, false, (148119/500000)⟩, ⟨236, true, (106363/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨123, true, (199363/500000)⟩, ⟨89, true, (538987/1000000)⟩, ⟨17, true, (305517/1000000)⟩, ⟨39, true, (511741/1000000)⟩, ⟨128, true, (729299/1000000)⟩, ⟨478, true, (116723/1000000)⟩, ⟨168, false, (148119/500000)⟩, ⟨169, true, (46631/500000)⟩, ⟨156, true, (184413/1000000)⟩, ⟨146, true, (206919/1000000)⟩, ⟨67, true, (119517/1000000)⟩, ⟨689, false, (509137/1000000)⟩, ⟨678, true, (129449/1000000)⟩, ⟨268, true, (104339/250000)⟩, ⟨267, true, (92607/500000)⟩, ⟨157, true, (391777/1000000)⟩, ⟨789, true, (4401/20000)⟩, ⟨178, true, (30533/125000)⟩, ⟨578, true, (42801/250000)⟩, ⟨147, true, (350653/1000000)⟩, ⟨59, true, (385901/1000000)⟩, ⟨28, true, (346833/1000000)⟩, ⟨257, true, (152419/1000000)⟩, ⟨256, true, (29487/125000)⟩, ⟨68, true, (172333/1000000)⟩, ⟨279, true, (230189/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 33, 36, 40, 43, 45, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [66, 62, 5], ⟨248, true, (302723/1000000)⟩⟩, ⟨.polynomial 76, [24, 65, 9], ⟨125, true, (513309/1000000)⟩⟩, ⟨.polynomial 53, [24, 64, 20], ⟨258, true, (416623/1000000)⟩⟩, ⟨.polynomial 54, [67, 17, 53], ⟨127, true, (185607/500000)⟩⟩, ⟨.polynomial 55, [40, 0, 66], ⟨178, false, (17119/50000)⟩⟩, ⟨.polynomial 77, [69, 68, 12], ⟨129, true, (139631/500000)⟩⟩, ⟨.polynomial 78, [68, 31, 22], ⟨289, true, (543239/1000000)⟩⟩, ⟨.polynomial 56, [64, 63, 19], ⟨368, true, (315449/1000000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (315449/1000000)⟩, ⟨289, true, (543239/1000000)⟩, ⟨129, true, (139631/500000)⟩, ⟨178, false, (17119/50000)⟩, ⟨127, true, (185607/500000)⟩, ⟨258, true, (416623/1000000)⟩, ⟨125, true, (513309/1000000)⟩, ⟨248, true, (302723/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [84, 80, 11, 83, 52], ⟨36, true, (200693/1000000)⟩⟩, ⟨.polynomial 59, [75, 3, 74, 5, 48], ⟨279, true, (30877/125000)⟩⟩, ⟨.polynomial 60, [9, 63, 75, 64, 50], ⟨489, true, (31771/250000)⟩⟩, ⟨.polynomial 12, [11, 62, 5, 71, 49], ⟨139, true, (66681/250000)⟩⟩, ⟨.polynomial 79, [10, 62, 76, 27, 41], ⟨156, true, (36983/200000)⟩⟩, ⟨.polynomial 61, [9, 64, 7, 28, 51], ⟨179, true, (2267/12500)⟩⟩, ⟨.polynomial 13, [18, 65, 8, 66, 52], ⟨189, true, (50539/250000)⟩⟩, ⟨.polynomial 62, [79, 32, 19, 65, 44], ⟨168, true, (99453/500000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (99453/500000)⟩, ⟨189, true, (50539/250000)⟩, ⟨179, true, (2267/12500)⟩, ⟨156, true, (36983/200000)⟩, ⟨139, true, (66681/250000)⟩, ⟨489, true, (31771/250000)⟩, ⟨279, true, (30877/125000)⟩, ⟨36, true, (200693/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [80, 2, 10, 66, 45], ⟨169, true, (23527/250000)⟩⟩, ⟨.polynomial 64, [41, 80, 89, 30, 28], ⟨26, true, (107713/1000000)⟩⟩, ⟨.polynomial 80, [82, 10, 31, 77, 24], ⟨236, true, (115027/500000)⟩⟩, ⟨.polynomial 65, [21, 81, 90, 15, 14], ⟨27, true, (183819/1000000)⟩⟩, ⟨.polynomial 66, [86, 37, 82, 39, 49], ⟨478, true, (60773/500000)⟩⟩, ⟨.polynomial 16, [95, 83, 92, 18, 70], ⟨578, true, (86087/500000)⟩⟩, ⟨.polynomial 67, [93, 15, 23, 84, 71], ⟨789, true, (22289/100000)⟩⟩, ⟨.polynomial 17, [22, 75, 27, 77, 60], ⟨148, true, (27943/125000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (27943/125000)⟩, ⟨789, true, (22289/100000)⟩, ⟨578, true, (86087/500000)⟩, ⟨478, true, (60773/500000)⟩, ⟨27, true, (183819/1000000)⟩, ⟨236, true, (115027/500000)⟩, ⟨26, true, (107713/1000000)⟩, ⟨169, true, (23527/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [44, 13, 25, 77, 70], ⟨589, true, (133171/1000000)⟩⟩, ⟨.polynomial 20, [93, 98, 80, 7, 92, 100, 63], ⟨46, true, (121699/1000000)⟩⟩, ⟨.polynomial 21, [78, 8, 30, 101, 23, 99, 64], ⟨68, true, (179293/1000000)⟩⟩, ⟨.polynomial 70, [101, 90, 2, 9, 47, 40, 69], ⟨256, true, (52203/200000)⟩⟩, ⟨.polynomial 23, [19, 90, 85, 49, 38, 97, 62], ⟨37, true, (121591/1000000)⟩⟩, ⟨.polynomial 25, [104, 17, 101, 89, 49, 88, 77], ⟨569, true, (101489/500000)⟩⟩, ⟨.polynomial 72, [98, 88, 58, 30, 96, 90, 62], ⟨257, true, (78329/500000)⟩⟩, ⟨.polynomial 28, [16, 12, 24, 90, 25, 23, 67], ⟨369, true, (229509/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (229509/1000000)⟩, ⟨257, true, (78329/500000)⟩, ⟨569, true, (101489/500000)⟩, ⟨37, true, (121591/1000000)⟩, ⟨256, true, (52203/200000)⟩, ⟨68, true, (179293/1000000)⟩, ⟨46, true, (121699/1000000)⟩, ⟨589, true, (133171/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨369, true, (229509/1000000)⟩, ⟨257, true, (78329/500000)⟩, ⟨569, true, (101489/500000)⟩, ⟨37, true, (121591/1000000)⟩, ⟨256, true, (52203/200000)⟩, ⟨68, true, (179293/1000000)⟩, ⟨46, true, (121699/1000000)⟩, ⟨589, true, (133171/1000000)⟩, ⟨148, true, (27943/125000)⟩, ⟨789, true, (22289/100000)⟩, ⟨578, true, (86087/500000)⟩, ⟨478, true, (60773/500000)⟩, ⟨27, true, (183819/1000000)⟩, ⟨236, true, (115027/500000)⟩, ⟨26, true, (107713/1000000)⟩, ⟨169, true, (23527/250000)⟩, ⟨168, true, (99453/500000)⟩, ⟨189, true, (50539/250000)⟩, ⟨179, true, (2267/12500)⟩, ⟨156, true, (36983/200000)⟩, ⟨279, true, (30877/125000)⟩, ⟨36, true, (200693/1000000)⟩, ⟨127, true, (185607/500000)⟩, ⟨258, true, (416623/1000000)⟩, ⟨128, true, (729299/1000000)⟩, ⟨146, true, (206919/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 28, 29, 36, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [52, 63, 24, 2, 23, 15, 38], ⟨689, true, (274791/1000000)⟩⟩, ⟨.polynomial 33, [13, 72, 63], ⟨28, true, (369819/1000000)⟩⟩, ⟨.polynomial 34, [23, 74, 2], ⟨39, true, (261601/500000)⟩⟩, ⟨.polynomial 35, [9, 76, 28], ⟨14, true, (210809/500000)⟩⟩, ⟨.polynomial 36, [79, 77, 23], ⟨15, true, (74183/200000)⟩⟩, ⟨.polynomial 37, [80, 77, 7], ⟨59, true, (194489/500000)⟩⟩, ⟨.polynomial 38, [79, 11, 22], ⟨18, true, (471199/1000000)⟩⟩, ⟨.polynomial 40, [12, 79, 6], ⟨89, true, (136771/250000)⟩⟩]
def state23 : List Endpoint := [⟨89, true, (136771/250000)⟩, ⟨18, true, (471199/1000000)⟩, ⟨59, true, (194489/500000)⟩, ⟨15, true, (74183/200000)⟩, ⟨14, true, (210809/500000)⟩, ⟨39, true, (261601/500000)⟩, ⟨28, true, (369819/1000000)⟩, ⟨689, true, (274791/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [21, 72, 67], ⟨123, true, (208027/500000)⟩⟩, ⟨.polynomial 42, [75, 71, 20], ⟨248, true, (153773/500000)⟩⟩, ⟨.polynomial 73, [14, 74, 29], ⟨125, true, (53893/100000)⟩⟩, ⟨.polynomial 43, [12, 73, 21], ⟨258, true, (52729/125000)⟩⟩, ⟨.polynomial 74, [76, 75, 27], ⟨129, true, (70027/250000)⟩⟩, ⟨.polynomial 75, [75, 33, 22], ⟨289, true, (281453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [63, 76, 85, 26, 10, 81, 22], ⟨147, true, (354667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [64, 77, 86, 27, 89, 3], ⟨578, true, (173247/1000000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (173247/1000000)⟩, ⟨147, true, (354667/1000000)⟩, ⟨289, true, (281453/500000)⟩, ⟨129, true, (70027/250000)⟩, ⟨258, true, (52729/125000)⟩, ⟨125, true, (53893/100000)⟩, ⟨248, true, (153773/500000)⟩, ⟨123, true, (208027/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [65, 78, 87, 28, 9, 40], ⟨178, true, (15453/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [66, 79, 88, 29, 9, 3], ⟨789, true, (3572/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [65, 74, 89, 21, 13, 78, 70], ⟨157, true, (196159/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [64, 38, 92, 94, 31, 20, 41], ⟨267, true, (199317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [65, 39, 93, 95, 18, 8, 44], ⟨268, true, (217591/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [65, 23, 93, 96, 97, 18], ⟨36, true, (50679/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [66, 24, 94, 97, 93, 6, 4], ⟨678, true, (65551/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [67, 25, 95, 98, 65, 30], ⟨689, false, (507919/1000000)⟩⟩]
def state25 : List Endpoint := [⟨689, false, (507919/1000000)⟩, ⟨678, true, (65551/500000)⟩, ⟨36, true, (50679/250000)⟩, ⟨268, true, (217591/500000)⟩, ⟨267, true, (199317/1000000)⟩, ⟨157, true, (196159/500000)⟩, ⟨789, true, (3572/15625)⟩, ⟨178, true, (15453/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [65, 85, 90, 94, 38, 2, 30], ⟨67, true, (7777/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,8, true⟩, [54, 75, 5, 89, 23, 68, 96], ⟨68, false, (77609/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [55, 76, 6, 90, 93, 11], ⟨146, true, (207739/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [56, 77, 7, 91, 16, 8], ⟨156, true, (190261/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [57, 78, 8, 92, 52, 11], ⟨168, true, (39903/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [58, 79, 9, 93, 16, 47], ⟨169, true, (94281/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [59, 80, 10, 94, 16, 47, 12], ⟨689, true, (17579/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [67, 2, 10, 95, 22, 100], ⟨236, true, (58799/250000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (58799/250000)⟩, ⟨689, true, (17579/62500)⟩, ⟨169, true, (94281/1000000)⟩, ⟨168, true, (39903/200000)⟩, ⟨156, true, (190261/1000000)⟩, ⟨146, true, (207739/1000000)⟩, ⟨68, false, (77609/250000)⟩, ⟨67, true, (7777/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [68, 3, 11, 96, 68], ⟨168, false, (69603/250000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 1,9, true⟩, [67, 10, 95, 13, 20, 3, 50], ⟨179, true, (7367/40000)⟩⟩, ⟨.polynomial 45, [84, 11], ⟨128, true, (91369/125000)⟩⟩, ⟨.polynomial 48, [13, 107, 35], ⟨39, true, (21009/40000)⟩⟩, ⟨.polynomial 49, [109, 11, 86], ⟨17, true, (9701/31250)⟩⟩, ⟨.polynomial 50, [42, 109, 6], ⟨89, true, (553557/1000000)⟩⟩, ⟨.polynomial 51, [6, 102, 97], ⟨123, true, (105299/250000)⟩⟩, ⟨.polynomial 76, [43, 103, 11], ⟨125, true, (136069/250000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (136069/250000)⟩, ⟨123, true, (105299/250000)⟩, ⟨89, true, (553557/1000000)⟩, ⟨17, true, (9701/31250)⟩, ⟨39, true, (21009/40000)⟩, ⟨128, true, (91369/125000)⟩, ⟨179, true, (7367/40000)⟩, ⟨168, false, (69603/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨125, true, (136069/250000)⟩, ⟨123, true, (105299/250000)⟩, ⟨89, true, (553557/1000000)⟩, ⟨17, true, (9701/31250)⟩, ⟨39, true, (21009/40000)⟩, ⟨128, true, (91369/125000)⟩, ⟨179, true, (7367/40000)⟩, ⟨168, false, (69603/250000)⟩, ⟨689, true, (17579/62500)⟩, ⟨169, true, (94281/1000000)⟩, ⟨146, true, (207739/1000000)⟩, ⟨68, false, (77609/250000)⟩, ⟨67, true, (7777/62500)⟩, ⟨689, false, (507919/1000000)⟩, ⟨678, true, (65551/500000)⟩, ⟨268, true, (217591/500000)⟩, ⟨267, true, (199317/1000000)⟩, ⟨157, true, (196159/500000)⟩, ⟨789, true, (3572/15625)⟩, ⟨178, true, (15453/62500)⟩, ⟨578, true, (173247/1000000)⟩, ⟨147, true, (354667/1000000)⟩, ⟨248, true, (153773/500000)⟩, ⟨59, true, (194489/500000)⟩, ⟨28, true, (369819/1000000)⟩, ⟨257, true, (78329/500000)⟩, ⟨68, true, (179293/1000000)⟩, ⟨279, true, (30877/125000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨268, false, (10203862221/20000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 34, 38, 41, 45, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [25, 64, 20], ⟨258, true, (84581/200000)⟩⟩, ⟨.polynomial 54, [67, 17, 53], ⟨127, true, (385317/1000000)⟩⟩, ⟨.polynomial 55, [40, 0, 66], ⟨178, false, (328277/1000000)⟩⟩, ⟨.polynomial 77, [69, 68, 12], ⟨129, true, (280281/1000000)⟩⟩, ⟨.polynomial 78, [68, 31, 22], ⟨289, true, (35539/62500)⟩⟩, ⟨.polynomial 56, [64, 63, 19], ⟨368, true, (158551/500000)⟩⟩, ⟨.polynomial 5, [83, 79, 10, 82, 52], ⟨36, true, (203073/1000000)⟩⟩, ⟨.polynomial 59, [75, 3, 74, 5, 48], ⟨279, true, (63839/250000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (63839/250000)⟩, ⟨36, true, (203073/1000000)⟩, ⟨368, true, (158551/500000)⟩, ⟨289, true, (35539/62500)⟩, ⟨129, true, (280281/1000000)⟩, ⟨178, false, (328277/1000000)⟩, ⟨127, true, (385317/1000000)⟩, ⟨258, true, (84581/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [30, 63, 75, 64, 50], ⟨489, true, (2557/20000)⟩⟩, ⟨.polynomial 12, [10, 62, 5, 71, 49], ⟨139, true, (3377/12500)⟩⟩, ⟨.polynomial 79, [10, 62, 76, 27, 41], ⟨156, true, (191353/1000000)⟩⟩, ⟨.polynomial 13, [16, 64, 7, 65, 51], ⟨189, true, (8111/40000)⟩⟩, ⟨.polynomial 62, [78, 31, 17, 64, 43], ⟨168, true, (199853/1000000)⟩⟩, ⟨.polynomial 63, [79, 19, 9, 65, 44], ⟨169, true, (94891/1000000)⟩⟩, ⟨.polynomial 64, [40, 79, 87, 29, 27], ⟨26, true, (11251/100000)⟩⟩, ⟨.polynomial 80, [81, 9, 30, 76, 22], ⟨236, true, (25129/100000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (25129/100000)⟩, ⟨26, true, (11251/100000)⟩, ⟨169, true, (94891/1000000)⟩, ⟨168, true, (199853/1000000)⟩, ⟨189, true, (8111/40000)⟩, ⟨156, true, (191353/1000000)⟩, ⟨139, true, (3377/12500)⟩, ⟨489, true, (2557/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [19, 80, 88, 14, 13], ⟨27, true, (197103/1000000)⟩⟩, ⟨.polynomial 66, [85, 36, 81, 38, 48], ⟨478, true, (4919/40000)⟩⟩, ⟨.polynomial 16, [93, 82, 90, 17, 69], ⟨578, true, (43367/250000)⟩⟩, ⟨.polynomial 67, [91, 14, 21, 83, 70], ⟨789, true, (231119/1000000)⟩⟩, ⟨.polynomial 17, [42, 74, 25, 76, 59], ⟨148, true, (112937/500000)⟩⟩, ⟨.polynomial 68, [44, 12, 23, 76, 69], ⟨589, true, (33979/250000)⟩⟩, ⟨.polynomial 20, [92, 96, 79, 7, 91, 98, 62], ⟨46, true, (61293/500000)⟩⟩, ⟨.polynomial 21, [77, 8, 28, 99, 22, 97, 63], ⟨68, true, (182227/1000000)⟩⟩]
def state30 : List Endpoint := [⟨68, true, (182227/1000000)⟩, ⟨46, true, (61293/500000)⟩, ⟨589, true, (33979/250000)⟩, ⟨148, true, (112937/500000)⟩, ⟨789, true, (231119/1000000)⟩, ⟨578, true, (43367/250000)⟩, ⟨478, true, (4919/40000)⟩, ⟨27, true, (197103/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 81, [23, 97, 2, 9, 19, 100, 35], ⟨259, true, (3463/10000)⟩⟩, ⟨.polynomial 70, [100, 90, 3, 10, 48, 40, 69], ⟨256, true, (136087/500000)⟩⟩, ⟨.polynomial 23, [19, 90, 85, 50, 38, 97, 62], ⟨37, true, (12711/100000)⟩⟩, ⟨.polynomial 25, [103, 17, 100, 89, 50, 88, 77], ⟨569, true, (51003/250000)⟩⟩, ⟨.polynomial 72, [98, 88, 58, 29, 96, 90, 62], ⟨257, true, (160379/1000000)⟩⟩, ⟨.polynomial 28, [17, 13, 24, 90, 25, 23, 67], ⟨369, true, (59731/250000)⟩⟩, ⟨.polynomial 82, [88, 96, 94, 91, 101, 82, 37], ⟨237, true, (23299/250000)⟩⟩, ⟨.polynomial 33, [14, 103, 95], ⟨28, true, (383103/1000000)⟩⟩]
def state31 : List Endpoint := [⟨28, true, (383103/1000000)⟩, ⟨237, true, (23299/250000)⟩, ⟨369, true, (59731/250000)⟩, ⟨257, true, (160379/1000000)⟩, ⟨569, true, (51003/250000)⟩, ⟨37, true, (12711/100000)⟩, ⟨256, true, (136087/500000)⟩, ⟨259, true, (3463/10000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨28, true, (383103/1000000)⟩, ⟨237, true, (23299/250000)⟩, ⟨369, true, (59731/250000)⟩, ⟨257, true, (160379/1000000)⟩, ⟨569, true, (51003/250000)⟩, ⟨37, true, (12711/100000)⟩, ⟨256, true, (136087/500000)⟩, ⟨259, true, (3463/10000)⟩, ⟨68, true, (182227/1000000)⟩, ⟨46, true, (61293/500000)⟩, ⟨589, true, (33979/250000)⟩, ⟨148, true, (112937/500000)⟩, ⟨789, true, (231119/1000000)⟩, ⟨578, true, (43367/250000)⟩, ⟨478, true, (4919/40000)⟩, ⟨27, true, (197103/1000000)⟩, ⟨236, true, (25129/100000)⟩, ⟨26, true, (11251/100000)⟩, ⟨169, true, (94891/1000000)⟩, ⟨168, true, (199853/1000000)⟩, ⟨189, true, (8111/40000)⟩, ⟨156, true, (191353/1000000)⟩, ⟨279, true, (63839/250000)⟩, ⟨36, true, (203073/1000000)⟩, ⟨127, true, (385317/1000000)⟩, ⟨128, true, (91369/125000)⟩, ⟨179, true, (7367/40000)⟩, ⟨689, true, (17579/62500)⟩, ⟨146, true, (207739/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 30, 37, 38, 40, 42, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [15, 51, 72], ⟨278, false, (40363/250000)⟩⟩, ⟨.polynomial 34, [24, 74, 3], ⟨39, true, (534997/1000000)⟩⟩, ⟨.polynomial 35, [11, 76, 30], ⟨14, true, (16933/40000)⟩⟩, ⟨.polynomial 36, [79, 77, 24], ⟨15, true, (377353/1000000)⟩⟩, ⟨.polynomial 37, [80, 77, 8], ⟨59, true, (97503/250000)⟩⟩, ⟨.polynomial 38, [79, 13, 24], ⟨18, true, (11877/25000)⟩⟩, ⟨.polynomial 40, [14, 79, 33], ⟨89, true, (556491/1000000)⟩⟩, ⟨.polynomial 41, [23, 73, 68], ⟨123, true, (43729/100000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (43729/100000)⟩, ⟨89, true, (556491/1000000)⟩, ⟨18, true, (11877/25000)⟩, ⟨59, true, (97503/250000)⟩, ⟨15, true, (377353/1000000)⟩, ⟨14, true, (16933/40000)⟩, ⟨39, true, (534997/1000000)⟩, ⟨278, false, (40363/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [76, 72, 22], ⟨248, true, (12359/40000)⟩⟩, ⟨.polynomial 73, [15, 75, 30], ⟨125, true, (556527/1000000)⟩⟩, ⟨.polynomial 43, [13, 74, 23], ⟨258, true, (426847/1000000)⟩⟩, ⟨.polynomial 74, [77, 76, 29], ⟨129, true, (280891/1000000)⟩⟩, ⟨.polynomial 75, [76, 34, 24], ⟨289, true, (23179/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [64, 77, 85, 28, 10, 82, 24], ⟨147, true, (356389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [65, 78, 86, 29, 89, 3], ⟨578, true, (174279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [66, 79, 87, 30, 10, 22, 25], ⟨579, true, (115789/500000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (115789/500000)⟩, ⟨578, true, (174279/1000000)⟩, ⟨147, true, (356389/1000000)⟩, ⟨289, true, (23179/40000)⟩, ⟨129, true, (280891/1000000)⟩, ⟨258, true, (426847/1000000)⟩, ⟨125, true, (556527/1000000)⟩, ⟨248, true, (12359/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [67, 80, 88, 31, 10, 41], ⟨178, true, (62097/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [68, 81, 89, 32, 10, 4], ⟨789, true, (116979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [67, 76, 90, 23, 14, 80, 72], ⟨157, true, (393491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 40, 93, 95, 34, 22, 43], ⟨267, true, (13007/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [67, 41, 94, 96, 20, 9, 45], ⟨268, true, (89061/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [67, 25, 94, 97, 98, 19], ⟨36, true, (102399/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [68, 26, 95, 98, 94, 7, 4], ⟨678, true, (132229/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [69, 27, 96, 99, 67, 33], ⟨689, false, (253717/500000)⟩⟩]
def state34 : List Endpoint := [⟨689, false, (253717/500000)⟩, ⟨678, true, (132229/1000000)⟩, ⟨36, true, (102399/500000)⟩, ⟨268, true, (89061/200000)⟩, ⟨267, true, (13007/62500)⟩, ⟨157, true, (393491/1000000)⟩, ⟨789, true, (116979/500000)⟩, ⟨178, true, (62097/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [67, 87, 92, 25, 41, 2, 33], ⟨67, true, (16027/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,8, true⟩, [57, 77, 5, 91, 25, 70, 97], ⟨68, false, (153861/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, true⟩, [58, 78, 6, 92, 64, 25], ⟨268, false, (254997/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [59, 79, 7, 93, 17, 8], ⟨156, true, (38819/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [60, 80, 8, 94, 53, 11], ⟨168, true, (100043/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [61, 81, 9, 95, 17, 55], ⟨169, true, (11877/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [62, 82, 10, 96, 17, 50, 12], ⟨689, true, (71527/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [69, 2, 10, 97, 23, 102], ⟨236, true, (126071/500000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (126071/500000)⟩, ⟨689, true, (71527/250000)⟩, ⟨169, true, (11877/125000)⟩, ⟨168, true, (100043/500000)⟩, ⟨156, true, (38819/200000)⟩, ⟨268, false, (254997/500000)⟩, ⟨68, false, (153861/500000)⟩, ⟨67, true, (16027/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [70, 3, 11, 98, 70], ⟨168, false, (268289/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, true⟩, [71, 16, 97, 57, 69, 67], ⟨789, false, (12473/31250)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 1,9, true⟩, [7, 11, 98, 14, 22, 4, 54], ⟨179, true, (187181/1000000)⟩⟩, ⟨.polynomial 48, [13, 108, 37], ⟨39, true, (268361/500000)⟩⟩, ⟨.polynomial 49, [110, 11, 88], ⟨17, true, (39277/125000)⟩⟩, ⟨.polynomial 50, [45, 110, 6], ⟨89, true, (112267/200000)⟩⟩, ⟨.polynomial 51, [6, 104, 99], ⟨123, true, (219071/500000)⟩⟩, ⟨.polynomial 76, [45, 105, 11], ⟨125, true, (559269/1000000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (559269/1000000)⟩, ⟨123, true, (219071/500000)⟩, ⟨89, true, (112267/200000)⟩, ⟨17, true, (39277/125000)⟩, ⟨39, true, (268361/500000)⟩, ⟨179, true, (187181/1000000)⟩, ⟨789, false, (12473/31250)⟩, ⟨168, false, (268289/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨125, true, (559269/1000000)⟩, ⟨123, true, (219071/500000)⟩, ⟨89, true, (112267/200000)⟩, ⟨17, true, (39277/125000)⟩, ⟨39, true, (268361/500000)⟩, ⟨179, true, (187181/1000000)⟩, ⟨789, false, (12473/31250)⟩, ⟨168, false, (268289/1000000)⟩, ⟨689, true, (71527/250000)⟩, ⟨169, true, (11877/125000)⟩, ⟨168, true, (100043/500000)⟩, ⟨268, false, (254997/500000)⟩, ⟨68, false, (153861/500000)⟩, ⟨67, true, (16027/125000)⟩, ⟨689, false, (253717/500000)⟩, ⟨678, true, (132229/1000000)⟩, ⟨268, true, (89061/200000)⟩, ⟨267, true, (13007/62500)⟩, ⟨157, true, (393491/1000000)⟩, ⟨789, true, (116979/500000)⟩, ⟨178, true, (62097/250000)⟩, ⟨579, true, (115789/500000)⟩, ⟨578, true, (174279/1000000)⟩, ⟨147, true, (356389/1000000)⟩, ⟨248, true, (12359/40000)⟩, ⟨59, true, (97503/250000)⟩, ⟨28, true, (383103/1000000)⟩, ⟨257, true, (160379/1000000)⟩, ⟨68, true, (182227/1000000)⟩, ⟨279, true, (63839/250000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨245, false, (292903076603/500000000000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨49, false, (1489325871/2000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 31, 35, 40, 43, 48, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 53, [27, 65, 22], ⟨258, true, (213829/500000)⟩⟩, ⟨.polynomial 54, [68, 18, 54], ⟨127, true, (6158/15625)⟩⟩, ⟨.polynomial 83, [69, 18, 12], ⟨128, true, (738391/1000000)⟩⟩, ⟨.polynomial 55, [42, 1, 68], ⟨178, false, (159741/500000)⟩⟩, ⟨.polynomial 77, [71, 70, 13], ⟨129, true, (35127/125000)⟩⟩, ⟨.polynomial 78, [70, 34, 24], ⟨289, true, (291157/500000)⟩⟩, ⟨.polynomial 56, [66, 65, 21], ⟨368, true, (318229/1000000)⟩⟩, ⟨.polynomial 5, [85, 81, 11, 84, 54], ⟨36, true, (102551/500000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (102551/500000)⟩, ⟨368, true, (318229/1000000)⟩, ⟨289, true, (291157/500000)⟩, ⟨129, true, (35127/125000)⟩, ⟨178, false, (159741/500000)⟩, ⟨128, true, (738391/1000000)⟩, ⟨127, true, (6158/15625)⟩, ⟨258, true, (213829/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [77, 3, 76, 6, 50], ⟨279, true, (260567/1000000)⟩⟩, ⟨.polynomial 60, [33, 65, 77, 66, 52], ⟨489, true, (128077/1000000)⟩⟩, ⟨.polynomial 12, [11, 64, 5, 73, 51], ⟨139, true, (10909/40000)⟩⟩, ⟨.polynomial 79, [11, 64, 78, 29, 44], ⟨156, true, (6083/31250)⟩⟩, ⟨.polynomial 13, [9, 66, 7, 67, 53], ⟨189, true, (101977/500000)⟩⟩, ⟨.polynomial 62, [80, 33, 10, 66, 46], ⟨168, true, (100803/500000)⟩⟩, ⟨.polynomial 63, [81, 19, 9, 67, 47], ⟨169, true, (11957/125000)⟩⟩, ⟨.polynomial 64, [43, 81, 89, 31, 29], ⟨26, true, (11501/100000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (11501/100000)⟩, ⟨169, true, (11957/125000)⟩, ⟨168, true, (100803/500000)⟩, ⟨189, true, (101977/500000)⟩, ⟨156, true, (6083/31250)⟩, ⟨139, true, (10909/40000)⟩, ⟨489, true, (128077/1000000)⟩, ⟨279, true, (260567/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 80, [83, 9, 32, 78, 23], ⟨236, true, (8271/31250)⟩⟩, ⟨.polynomial 65, [20, 82, 90, 15, 13], ⟨27, true, (206191/1000000)⟩⟩, ⟨.polynomial 66, [87, 38, 83, 41, 51], ⟨478, true, (3089/25000)⟩⟩, ⟨.polynomial 16, [95, 84, 92, 18, 71], ⟨578, true, (87223/500000)⟩⟩, ⟨.polynomial 67, [93, 14, 22, 85, 72], ⟨789, true, (11777/50000)⟩⟩, ⟨.polynomial 17, [45, 76, 18, 78, 61], ⟨148, true, (227423/1000000)⟩⟩, ⟨.polynomial 68, [47, 12, 24, 78, 71], ⟨589, true, (137183/1000000)⟩⟩, ⟨.polynomial 20, [94, 98, 81, 7, 93, 100, 64], ⟨46, true, (15381/125000)⟩⟩]
def state39 : List Endpoint := [⟨46, true, (15381/125000)⟩, ⟨589, true, (137183/1000000)⟩, ⟨148, true, (227423/1000000)⟩, ⟨789, true, (11777/50000)⟩, ⟨578, true, (87223/500000)⟩, ⟨478, true, (3089/25000)⟩, ⟨27, true, (206191/1000000)⟩, ⟨236, true, (8271/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 21, [79, 8, 21, 101, 23, 99, 65], ⟨68, true, (184701/1000000)⟩⟩, ⟨.polynomial 81, [24, 99, 2, 9, 19, 102, 37], ⟨259, true, (178253/500000)⟩⟩, ⟨.polynomial 70, [102, 92, 3, 10, 51, 42, 71], ⟨256, true, (278119/1000000)⟩⟩, ⟨.polynomial 23, [19, 92, 87, 53, 40, 99, 38], ⟨37, true, (130643/1000000)⟩⟩, ⟨.polynomial 25, [105, 17, 102, 91, 53, 90, 79], ⟨569, true, (25573/125000)⟩⟩, ⟨.polynomial 72, [100, 90, 61, 30, 98, 92, 65], ⟨257, true, (10199/62500)⟩⟩, ⟨.polynomial 28, [17, 13, 24, 92, 25, 23, 69], ⟨369, true, (48987/200000)⟩⟩, ⟨.polynomial 82, [90, 98, 96, 93, 103, 84, 38], ⟨237, true, (12089/125000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (12089/125000)⟩, ⟨369, true, (48987/200000)⟩, ⟨257, true, (10199/62500)⟩, ⟨569, true, (25573/125000)⟩, ⟨37, true, (130643/1000000)⟩, ⟨256, true, (278119/1000000)⟩, ⟨259, true, (178253/500000)⟩, ⟨68, true, (184701/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨237, true, (12089/125000)⟩, ⟨369, true, (48987/200000)⟩, ⟨257, true, (10199/62500)⟩, ⟨569, true, (25573/125000)⟩, ⟨37, true, (130643/1000000)⟩, ⟨256, true, (278119/1000000)⟩, ⟨259, true, (178253/500000)⟩, ⟨68, true, (184701/1000000)⟩, ⟨46, true, (15381/125000)⟩, ⟨148, true, (227423/1000000)⟩, ⟨789, true, (11777/50000)⟩, ⟨578, true, (87223/500000)⟩, ⟨478, true, (3089/25000)⟩, ⟨27, true, (206191/1000000)⟩, ⟨236, true, (8271/31250)⟩, ⟨26, true, (11501/100000)⟩, ⟨169, true, (11957/125000)⟩, ⟨168, true, (100803/500000)⟩, ⟨189, true, (101977/500000)⟩, ⟨156, true, (6083/31250)⟩, ⟨279, true, (260567/1000000)⟩, ⟨36, true, (102551/500000)⟩, ⟨178, false, (159741/500000)⟩, ⟨127, true, (6158/15625)⟩, ⟨179, true, (187181/1000000)⟩, ⟨789, false, (12473/31250)⟩, ⟨689, true, (71527/250000)⟩, ⟨68, false, (153861/500000)⟩, ⟨268, true, (89061/200000)⟩, ⟨579, true, (115789/500000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 30, 37, 38, 40, 44, 48, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 33, [13, 71, 63], ⟨28, true, (392191/1000000)⟩⟩, ⟨.polynomial 33, [14, 51, 72], ⟨278, false, (38091/250000)⟩⟩, ⟨.polynomial 34, [23, 74, 3], ⟨39, true, (543037/1000000)⟩⟩, ⟨.polynomial 36, [78, 76, 22], ⟨15, true, (23791/62500)⟩⟩, ⟨.polynomial 37, [79, 76, 7], ⟨59, true, (48823/125000)⟩⟩, ⟨.polynomial 38, [78, 12, 22], ⟨18, true, (479307/1000000)⟩⟩, ⟨.polynomial 40, [13, 78, 32], ⟨89, true, (563809/1000000)⟩⟩, ⟨.polynomial 41, [21, 72, 67], ⟨123, true, (28167/62500)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (28167/62500)⟩, ⟨89, true, (563809/1000000)⟩, ⟨18, true, (479307/1000000)⟩, ⟨59, true, (48823/125000)⟩, ⟨15, true, (23791/62500)⟩, ⟨39, true, (543037/1000000)⟩, ⟨278, false, (38091/250000)⟩, ⟨28, true, (392191/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [75, 71, 20], ⟨248, true, (7739/25000)⟩⟩, ⟨.polynomial 73, [14, 74, 28], ⟨125, true, (22631/40000)⟩⟩, ⟨.polynomial 43, [12, 73, 21], ⟨258, true, (43063/100000)⟩⟩, ⟨.polynomial 84, [76, 39, 28], ⟨128, true, (739911/1000000)⟩⟩, ⟨.polynomial 74, [77, 76, 28], ⟨129, true, (35207/125000)⟩⟩, ⟨.polynomial 75, [76, 33, 23], ⟨289, true, (589107/1000000)⟩⟩, ⟨.polynomial 85, [43, 39], ⟨589, true, (5649/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,6, false⟩, [65, 78, 86, 28, 46, 42], ⟨67, false, (228617/1000000)⟩⟩]
def state42 : List Endpoint := [⟨67, false, (228617/1000000)⟩, ⟨589, true, (5649/40000)⟩, ⟨289, true, (589107/1000000)⟩, ⟨129, true, (35207/125000)⟩, ⟨128, true, (739911/1000000)⟩, ⟨258, true, (43063/100000)⟩, ⟨125, true, (22631/40000)⟩, ⟨248, true, (7739/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [66, 79, 87, 29, 90, 5], ⟨578, true, (175059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [67, 80, 88, 30, 12, 23, 2], ⟨579, true, (5923/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [68, 81, 89, 31, 12, 6], ⟨178, true, (7847/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [69, 82, 90, 32, 12, 5], ⟨789, true, (237449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [68, 77, 91, 24, 16, 81, 73], ⟨157, true, (197047/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [68, 40, 94, 96, 34, 23, 44], ⟨267, true, (53541/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [69, 41, 95, 97, 21, 11, 10], ⟨268, true, (45353/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [69, 26, 95, 98, 99, 20], ⟨36, true, (206217/1000000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (206217/1000000)⟩, ⟨268, true, (45353/100000)⟩, ⟨267, true, (53541/250000)⟩, ⟨157, true, (197047/500000)⟩, ⟨789, true, (237449/1000000)⟩, ⟨178, true, (7847/31250)⟩, ⟨579, true, (5923/25000)⟩, ⟨578, true, (175059/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [70, 27, 96, 99, 95, 7, 4], ⟨678, true, (66491/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [71, 28, 97, 100, 69, 10], ⟨689, false, (506497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [69, 88, 93, 26, 41, 2, 34], ⟨67, true, (130283/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,8, true⟩, [60, 78, 5, 92, 26, 72, 98], ⟨68, false, (61173/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, true⟩, [61, 79, 6, 93, 67, 26], ⟨268, false, (508137/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [62, 80, 7, 94, 19, 8], ⟨156, true, (49027/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [63, 81, 8, 95, 18, 11], ⟨168, true, (202471/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [64, 82, 9, 96, 18, 55], ⟨169, true, (47893/500000)⟩⟩]
def state44 : List Endpoint := [⟨169, true, (47893/500000)⟩, ⟨168, true, (202471/1000000)⟩, ⟨156, true, (49027/250000)⟩, ⟨268, false, (508137/1000000)⟩, ⟨68, false, (61173/200000)⟩, ⟨67, true, (130283/1000000)⟩, ⟨689, false, (506497/1000000)⟩, ⟨678, true, (66491/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 7,8, true⟩, [65, 83, 10, 97, 95, 54], ⟨678, false, (169937/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [66, 84, 11, 98, 19, 51, 13], ⟨689, true, (144743/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [73, 3, 11, 99, 73], ⟨168, false, (8127/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, true⟩, [74, 16, 98, 58, 72, 70], ⟨789, false, (194993/500000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 1,9, true⟩, [7, 11, 99, 14, 23, 4, 54], ⟨179, true, (95009/500000)⟩⟩, ⟨.polynomial 48, [13, 109, 38], ⟨39, true, (68019/125000)⟩⟩, ⟨.polynomial 49, [111, 11, 89], ⟨17, true, (316283/1000000)⟩⟩, ⟨.polynomial 86, [112, 46, 8], ⟨18, true, (120043/250000)⟩⟩]
def state45 : List Endpoint := [⟨18, true, (120043/250000)⟩, ⟨17, true, (316283/1000000)⟩, ⟨39, true, (68019/125000)⟩, ⟨179, true, (95009/500000)⟩, ⟨789, false, (194993/500000)⟩, ⟨168, false, (8127/31250)⟩, ⟨689, true, (144743/500000)⟩, ⟨678, false, (169937/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨18, true, (120043/250000)⟩, ⟨17, true, (316283/1000000)⟩, ⟨39, true, (68019/125000)⟩, ⟨179, true, (95009/500000)⟩, ⟨789, false, (194993/500000)⟩, ⟨168, false, (8127/31250)⟩, ⟨689, true, (144743/500000)⟩, ⟨678, false, (169937/1000000)⟩, ⟨169, true, (47893/500000)⟩, ⟨168, true, (202471/1000000)⟩, ⟨156, true, (49027/250000)⟩, ⟨268, false, (508137/1000000)⟩, ⟨68, false, (61173/200000)⟩, ⟨67, true, (130283/1000000)⟩, ⟨689, false, (506497/1000000)⟩, ⟨678, true, (66491/500000)⟩, ⟨268, true, (45353/100000)⟩, ⟨267, true, (53541/250000)⟩, ⟨157, true, (197047/500000)⟩, ⟨789, true, (237449/1000000)⟩, ⟨178, true, (7847/31250)⟩, ⟨579, true, (5923/25000)⟩, ⟨578, true, (175059/1000000)⟩, ⟨67, false, (228617/1000000)⟩, ⟨589, true, (5649/40000)⟩, ⟨248, true, (7739/25000)⟩, ⟨123, true, (28167/62500)⟩, ⟨59, true, (48823/125000)⟩, ⟨28, true, (392191/1000000)⟩, ⟨257, true, (10199/62500)⟩, ⟨256, true, (278119/1000000)⟩, ⟨68, true, (184701/1000000)⟩, ⟨148, true, (227423/1000000)⟩, ⟨279, true, (260567/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 35, 39, 42, 45, 47, 49, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [31, 76, 6], ⟨89, true, (567187/1000000)⟩⟩, ⟨.polynomial 76, [31, 70, 11], ⟨125, true, (567227/1000000)⟩⟩, ⟨.polynomial 53, [31, 69, 24], ⟨258, true, (431243/1000000)⟩⟩, ⟨.polynomial 54, [72, 20, 58], ⟨127, true, (100041/250000)⟩⟩, ⟨.polynomial 83, [73, 20, 13], ⟨128, true, (749001/1000000)⟩⟩, ⟨.polynomial 55, [48, 1, 72], ⟨178, false, (31343/100000)⟩⟩, ⟨.polynomial 77, [75, 74, 14], ⟨129, true, (140893/500000)⟩⟩, ⟨.polynomial 78, [74, 40, 26], ⟨289, true, (73877/125000)⟩⟩]
def state46 : List Endpoint := [⟨289, true, (73877/125000)⟩, ⟨129, true, (140893/500000)⟩, ⟨178, false, (31343/100000)⟩, ⟨128, true, (749001/1000000)⟩, ⟨127, true, (100041/250000)⟩, ⟨258, true, (431243/1000000)⟩, ⟨125, true, (567227/1000000)⟩, ⟨89, true, (567187/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [70, 69, 23], ⟨368, true, (159491/500000)⟩⟩, ⟨.polynomial 5, [89, 85, 11, 88, 59], ⟨36, true, (103207/500000)⟩⟩, ⟨.polynomial 59, [81, 3, 80, 6, 56], ⟨279, true, (132091/500000)⟩⟩, ⟨.polynomial 12, [37, 67, 4, 76, 56], ⟨139, true, (687/2500)⟩⟩, ⟨.polynomial 79, [10, 67, 81, 30, 49], ⟨156, true, (39281/200000)⟩⟩, ⟨.polynomial 13, [8, 69, 6, 70, 58], ⟨189, true, (205519/1000000)⟩⟩, ⟨.polynomial 62, [83, 34, 9, 69, 51], ⟨168, true, (204329/1000000)⟩⟩, ⟨.polynomial 63, [84, 18, 8, 70, 52], ⟨169, true, (96393/1000000)⟩⟩]
def state47 : List Endpoint := [⟨169, true, (96393/1000000)⟩, ⟨168, true, (204329/1000000)⟩, ⟨189, true, (205519/1000000)⟩, ⟨156, true, (39281/200000)⟩, ⟨139, true, (687/2500)⟩, ⟨279, true, (132091/500000)⟩, ⟨36, true, (103207/500000)⟩, ⟨368, true, (159491/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [47, 84, 92, 32, 30], ⟨26, true, (29297/250000)⟩⟩, ⟨.polynomial 80, [86, 8, 33, 81, 22], ⟨236, true, (276253/1000000)⟩⟩, ⟨.polynomial 65, [19, 85, 93, 14, 12], ⟨27, true, (212581/1000000)⟩⟩, ⟨.polynomial 65, [57, 13, 94, 15, 20], ⟨278, false, (18187/125000)⟩⟩, ⟨.polynomial 87, [48, 52, 20, 45, 63], ⟨48, true, (294863/1000000)⟩⟩, ⟨.polynomial 15, [0, 88, 96, 46, 75], ⟨478, true, (31121/250000)⟩⟩, ⟨.polynomial 16, [100, 89, 97, 19, 76], ⟨578, true, (35037/200000)⟩⟩, ⟨.polynomial 67, [98, 15, 22, 90, 77], ⟨789, true, (238537/1000000)⟩⟩]
def state48 : List Endpoint := [⟨789, true, (238537/1000000)⟩, ⟨578, true, (35037/200000)⟩, ⟨478, true, (31121/250000)⟩, ⟨48, true, (294863/1000000)⟩, ⟨278, false, (18187/125000)⟩, ⟨27, true, (212581/1000000)⟩, ⟨236, true, (276253/1000000)⟩, ⟨26, true, (29297/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 17, [49, 81, 19, 83, 68], ⟨148, true, (3578/15625)⟩⟩, ⟨.polynomial 20, [98, 102, 85, 8, 97, 104, 70], ⟨46, true, (123451/1000000)⟩⟩, ⟨.polynomial 21, [83, 9, 21, 105, 23, 103, 71], ⟨68, true, (93637/500000)⟩⟩, ⟨.polynomial 81, [24, 103, 51, 10, 19, 106, 39], ⟨259, true, (91233/250000)⟩⟩, ⟨.polynomial 70, [106, 96, 52, 11, 55, 44, 76], ⟨256, true, (3541/12500)⟩⟩, ⟨.polynomial 23, [19, 96, 91, 57, 42, 103, 40], ⟨37, true, (66701/500000)⟩⟩, ⟨.polynomial 25, [109, 18, 106, 95, 57, 94, 83], ⟨569, true, (41001/200000)⟩⟩, ⟨.polynomial 72, [104, 94, 67, 57, 102, 96, 71], ⟨257, true, (165259/1000000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (165259/1000000)⟩, ⟨569, true, (41001/200000)⟩, ⟨37, true, (66701/500000)⟩, ⟨256, true, (3541/12500)⟩, ⟨259, true, (91233/250000)⟩, ⟨68, true, (93637/500000)⟩, ⟨46, true, (123451/1000000)⟩, ⟨148, true, (3578/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨257, true, (165259/1000000)⟩, ⟨569, true, (41001/200000)⟩, ⟨37, true, (66701/500000)⟩, ⟨256, true, (3541/12500)⟩, ⟨259, true, (91233/250000)⟩, ⟨68, true, (93637/500000)⟩, ⟨46, true, (123451/1000000)⟩, ⟨148, true, (3578/15625)⟩, ⟨789, true, (238537/1000000)⟩, ⟨578, true, (35037/200000)⟩, ⟨478, true, (31121/250000)⟩, ⟨48, true, (294863/1000000)⟩, ⟨278, false, (18187/125000)⟩, ⟨27, true, (212581/1000000)⟩, ⟨236, true, (276253/1000000)⟩, ⟨26, true, (29297/250000)⟩, ⟨169, true, (96393/1000000)⟩, ⟨168, true, (204329/1000000)⟩, ⟨189, true, (205519/1000000)⟩, ⟨156, true, (39281/200000)⟩, ⟨279, true, (132091/500000)⟩, ⟨36, true, (103207/500000)⟩, ⟨368, true, (159491/500000)⟩, ⟨289, true, (73877/125000)⟩, ⟨129, true, (140893/500000)⟩, ⟨178, false, (31343/100000)⟩, ⟨127, true, (100041/250000)⟩, ⟨179, true, (95009/500000)⟩, ⟨789, false, (194993/500000)⟩, ⟨689, true, (144743/500000)⟩, ⟨678, false, (169937/1000000)⟩, ⟨268, true, (45353/100000)⟩, ⟨579, true, (5923/25000)⟩, ⟨67, false, (228617/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨18, false, (684821/1000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209677863349/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 35, 36, 38, 39, 48, 53, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 28, [18, 14, 23, 64, 24, 22, 43], ⟨369, true, (24997/100000)⟩⟩, ⟨.polynomial 33, [14, 76, 68], ⟨28, true, (398581/1000000)⟩⟩, ⟨.polynomial 34, [23, 78, 1], ⟨39, true, (68673/125000)⟩⟩, ⟨.polynomial 36, [82, 80, 22], ⟨15, true, (76481/200000)⟩⟩, ⟨.polynomial 37, [83, 80, 5], ⟨59, true, (78201/200000)⟩⟩, ⟨.polynomial 38, [82, 10, 22], ⟨18, true, (484603/1000000)⟩⟩, ⟨.polynomial 88, [39, 81, 36], ⟨68, false, (152777/500000)⟩⟩, ⟨.polynomial 40, [12, 83, 36], ⟨89, true, (3561/6250)⟩⟩]
def state50 : List Endpoint := [⟨89, true, (3561/6250)⟩, ⟨68, false, (152777/500000)⟩, ⟨18, true, (484603/1000000)⟩, ⟨59, true, (78201/200000)⟩, ⟨15, true, (76481/200000)⟩, ⟨39, true, (68673/125000)⟩, ⟨28, true, (398581/1000000)⟩, ⟨369, true, (24997/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [22, 77, 72], ⟨123, true, (462253/1000000)⟩⟩, ⟨.polynomial 89, [0, 46, 72], ⟨237, true, (100057/1000000)⟩⟩, ⟨.polynomial 42, [81, 77, 20], ⟨248, true, (77621/250000)⟩⟩, ⟨.polynomial 73, [14, 80, 30], ⟨125, true, (114537/200000)⟩⟩, ⟨.polynomial 43, [12, 79, 21], ⟨258, true, (108361/250000)⟩⟩, ⟨.polynomial 84, [82, 44, 30], ⟨128, true, (750859/1000000)⟩⟩, ⟨.polynomial 74, [83, 82, 30], ⟨129, true, (282393/1000000)⟩⟩, ⟨.polynomial 75, [82, 35, 23], ⟨289, true, (595719/1000000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (595719/1000000)⟩, ⟨129, true, (282393/1000000)⟩, ⟨128, true, (750859/1000000)⟩, ⟨258, true, (108361/250000)⟩, ⟨125, true, (114537/200000)⟩, ⟨248, true, (77621/250000)⟩, ⟨237, true, (100057/1000000)⟩, ⟨123, true, (462253/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 85, [48, 44], ⟨589, true, (146601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,6, false⟩, [71, 84, 92, 30, 52, 10], ⟨67, false, (113671/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [72, 85, 93, 31, 29, 7], ⟨478, true, (62337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [73, 86, 94, 32, 97, 6], ⟨578, true, (87819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [74, 87, 95, 33, 15, 24, 3], ⟨579, true, (241903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [75, 88, 96, 34, 15, 7], ⟨178, true, (254449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [76, 89, 97, 35, 14, 6], ⟨789, true, (60009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [75, 84, 98, 25, 19, 88, 80], ⟨157, true, (98603/250000)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (98603/250000)⟩, ⟨789, true, (60009/250000)⟩, ⟨178, true, (254449/1000000)⟩, ⟨579, true, (241903/1000000)⟩, ⟨578, true, (87819/500000)⟩, ⟨478, true, (62337/500000)⟩, ⟨67, false, (113671/500000)⟩, ⟨589, true, (146601/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [75, 43, 101, 103, 37, 24, 50], ⟨267, true, (218447/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [76, 44, 102, 104, 23, 12, 11], ⟨268, true, (115019/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [76, 27, 102, 105, 106, 23], ⟨36, true, (207337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [77, 28, 103, 106, 102, 7, 4], ⟨678, true, (133541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [78, 29, 104, 107, 76, 11], ⟨689, false, (126387/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [76, 95, 100, 19, 44, 2, 35], ⟨67, true, (132051/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,8, true⟩, [67, 85, 5, 99, 28, 79, 105], ⟨68, false, (3807/12500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, true⟩, [68, 86, 6, 100, 74, 43], ⟨268, false, (253367/500000)⟩⟩]
def state53 : List Endpoint := [⟨268, false, (253367/500000)⟩, ⟨68, false, (3807/12500)⟩, ⟨67, true, (132051/1000000)⟩, ⟨689, false, (126387/250000)⟩, ⟨678, true, (133541/1000000)⟩, ⟨36, true, (207337/1000000)⟩, ⟨268, true, (115019/250000)⟩, ⟨267, true, (218447/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨268, false, (253367/500000)⟩, ⟨68, false, (3807/12500)⟩, ⟨67, true, (132051/1000000)⟩, ⟨689, false, (126387/250000)⟩, ⟨678, true, (133541/1000000)⟩, ⟨36, true, (207337/1000000)⟩, ⟨268, true, (115019/250000)⟩, ⟨267, true, (218447/1000000)⟩, ⟨157, true, (98603/250000)⟩, ⟨789, true, (60009/250000)⟩, ⟨178, true, (254449/1000000)⟩, ⟨579, true, (241903/1000000)⟩, ⟨578, true, (87819/500000)⟩, ⟨478, true, (62337/500000)⟩, ⟨67, false, (113671/500000)⟩, ⟨589, true, (146601/1000000)⟩, ⟨289, true, (595719/1000000)⟩, ⟨129, true, (282393/1000000)⟩, ⟨128, true, (750859/1000000)⟩, ⟨125, true, (114537/200000)⟩, ⟨123, true, (462253/1000000)⟩, ⟨59, true, (78201/200000)⟩, ⟨28, true, (398581/1000000)⟩, ⟨369, true, (24997/100000)⟩, ⟨257, true, (165259/1000000)⟩, ⟨256, true, (3541/12500)⟩, ⟨68, true, (93637/500000)⟩, ⟨148, true, (3578/15625)⟩, ⟨189, true, (205519/1000000)⟩, ⟨279, true, (132091/500000)⟩, ⟨178, false, (31343/100000)⟩, ⟨127, true, (100041/250000)⟩, ⟨179, true, (95009/500000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 27, 30, 31, 32, 35, 37, 39, 50, 52, 57, 58, 59, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [36, 53, 7, 67, 19, 8], ⟨156, true, (39517/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [37, 54, 8, 68, 19, 11], ⟨168, true, (12837/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [38, 55, 9, 69, 19, 34], ⟨169, true, (96517/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, true⟩, [39, 56, 10, 70, 68, 33], ⟨678, false, (83179/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [40, 57, 11, 71, 20, 32, 13], ⟨689, true, (292291/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [47, 3, 11, 72, 47], ⟨168, false, (126759/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, true⟩, [48, 16, 71, 37, 46, 44], ⟨789, false, (38369/100000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 1,9, true⟩, [7, 11, 72, 14, 24, 4, 35], ⟨179, true, (19249/100000)⟩⟩]
def state54 : List Endpoint := [⟨179, true, (19249/100000)⟩, ⟨789, false, (38369/100000)⟩, ⟨168, false, (126759/500000)⟩, ⟨689, true, (292291/1000000)⟩, ⟨678, false, (83179/500000)⟩, ⟨169, true, (96517/1000000)⟩, ⟨168, true, (12837/62500)⟩, ⟨156, true, (39517/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [13, 82, 31], ⟨39, true, (550307/1000000)⟩⟩, ⟨.polynomial 49, [84, 11, 62], ⟨17, true, (318051/1000000)⟩⟩, ⟨.polynomial 86, [85, 36, 8], ⟨18, true, (242833/500000)⟩⟩, ⟨.polynomial 50, [37, 85, 6], ⟨89, true, (114513/200000)⟩⟩, ⟨.polynomial 52, [81, 77, 25], ⟨248, true, (155337/500000)⟩⟩, ⟨.polynomial 76, [38, 80, 12], ⟨125, true, (114773/200000)⟩⟩, ⟨.polynomial 53, [38, 79, 26], ⟨258, true, (433897/1000000)⟩⟩, ⟨.polynomial 54, [82, 22, 68], ⟨127, true, (404447/1000000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (404447/1000000)⟩, ⟨258, true, (433897/1000000)⟩, ⟨125, true, (114773/200000)⟩, ⟨248, true, (155337/500000)⟩, ⟨89, true, (114513/200000)⟩, ⟨18, true, (242833/500000)⟩, ⟨17, true, (318051/1000000)⟩, ⟨39, true, (550307/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 83, [83, 22, 14], ⟨128, true, (189617/250000)⟩⟩, ⟨.polynomial 55, [59, 1, 82], ⟨178, false, (309147/1000000)⟩⟩, ⟨.polynomial 77, [85, 84, 15], ⟨129, true, (282517/1000000)⟩⟩, ⟨.polynomial 78, [84, 48, 28], ⟨289, true, (298609/500000)⟩⟩, ⟨.polynomial 90, [81, 79, 30], ⟨138, true, (440449/1000000)⟩⟩, ⟨.polynomial 56, [81, 80, 25], ⟨368, true, (319541/1000000)⟩⟩, ⟨.polynomial 5, [99, 96, 13, 98, 70], ⟨36, true, (83/400)⟩⟩, ⟨.polynomial 59, [92, 4, 91, 7, 68], ⟨279, true, (6669/25000)⟩⟩]
def state56 : List Endpoint := [⟨279, true, (6669/25000)⟩, ⟨36, true, (83/400)⟩, ⟨368, true, (319541/1000000)⟩, ⟨138, true, (440449/1000000)⟩, ⟨289, true, (298609/500000)⟩, ⟨129, true, (282517/1000000)⟩, ⟨178, false, (309147/1000000)⟩, ⟨128, true, (189617/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 12, [44, 78, 5, 87, 68], ⟨139, true, (276733/1000000)⟩⟩, ⟨.polynomial 79, [11, 78, 92, 33, 61], ⟨156, true, (98913/500000)⟩⟩, ⟨.polynomial 13, [9, 80, 7, 81, 70], ⟨189, true, (103467/500000)⟩⟩, ⟨.polynomial 62, [94, 37, 10, 80, 63], ⟨168, true, (103473/500000)⟩⟩, ⟨.polynomial 63, [95, 20, 9, 81, 64], ⟨169, true, (97047/1000000)⟩⟩, ⟨.polynomial 91, [13, 2, 10, 39, 71], ⟨179, true, (38577/200000)⟩⟩, ⟨.polynomial 64, [56, 96, 104, 36, 33], ⟨26, true, (23817/200000)⟩⟩, ⟨.polynomial 80, [98, 9, 37, 93, 25], ⟨236, true, (285993/1000000)⟩⟩]
def state57 : List Endpoint := [⟨236, true, (285993/1000000)⟩, ⟨26, true, (23817/200000)⟩, ⟨179, true, (38577/200000)⟩, ⟨169, true, (97047/1000000)⟩, ⟨168, true, (103473/500000)⟩, ⟨189, true, (103467/500000)⟩, ⟨156, true, (98913/500000)⟩, ⟨139, true, (276733/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [22, 97, 105, 16, 14], ⟨27, true, (217347/1000000)⟩⟩, ⟨.polynomial 65, [70, 15, 106, 17, 23], ⟨278, false, (69929/500000)⟩⟩, ⟨.polynomial 87, [56, 61, 23, 21, 76], ⟨48, true, (15011/50000)⟩⟩, ⟨.polynomial 15, [0, 100, 108, 22, 87], ⟨478, true, (15727/125000)⟩⟩, ⟨.polynomial 92, [58, 91, 25, 21, 78], ⟨58, true, (106283/250000)⟩⟩, ⟨.polynomial 16, [0, 102, 110, 22, 89], ⟨578, true, (176921/1000000)⟩⟩, ⟨.polynomial 67, [111, 18, 26, 103, 90], ⟨789, true, (120461/500000)⟩⟩, ⟨.polynomial 17, [26, 94, 22, 96, 82], ⟨148, true, (230653/1000000)⟩⟩]
def state58 : List Endpoint := [⟨148, true, (230653/1000000)⟩, ⟨789, true, (120461/500000)⟩, ⟨578, true, (176921/1000000)⟩, ⟨58, true, (106283/250000)⟩, ⟨478, true, (15727/125000)⟩, ⟨48, true, (15011/50000)⟩, ⟨278, false, (69929/500000)⟩, ⟨27, true, (217347/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨148, true, (230653/1000000)⟩, ⟨789, true, (120461/500000)⟩, ⟨578, true, (176921/1000000)⟩, ⟨58, true, (106283/250000)⟩, ⟨478, true, (15727/125000)⟩, ⟨48, true, (15011/50000)⟩, ⟨278, false, (69929/500000)⟩, ⟨27, true, (217347/1000000)⟩, ⟨236, true, (285993/1000000)⟩, ⟨26, true, (23817/200000)⟩, ⟨179, true, (38577/200000)⟩, ⟨169, true, (97047/1000000)⟩, ⟨168, true, (103473/500000)⟩, ⟨189, true, (103467/500000)⟩, ⟨156, true, (98913/500000)⟩, ⟨139, true, (276733/1000000)⟩, ⟨279, true, (6669/25000)⟩, ⟨36, true, (83/400)⟩, ⟨368, true, (319541/1000000)⟩, ⟨138, true, (440449/1000000)⟩, ⟨289, true, (298609/500000)⟩, ⟨129, true, (282517/1000000)⟩, ⟨178, false, (309147/1000000)⟩, ⟨128, true, (189617/250000)⟩, ⟨127, true, (404447/1000000)⟩, ⟨258, true, (433897/1000000)⟩, ⟨789, false, (38369/100000)⟩, ⟨689, true, (292291/1000000)⟩, ⟨678, false, (83179/500000)⟩, ⟨268, false, (253367/500000)⟩, ⟨68, false, (3807/12500)⟩, ⟨67, true, (132051/1000000)⟩, ⟨268, true, (115019/250000)⟩, ⟨579, true, (241903/1000000)⟩, ⟨67, false, (113671/500000)⟩, ⟨589, true, (146601/1000000)⟩, ⟨123, true, (462253/1000000)⟩, ⟨59, true, (78201/200000)⟩, ⟨28, true, (398581/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨26, false, (231353/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (36699/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (132425930183/200000000000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 33, 35, 36, 40, 41, 42, 46, 51, 54, 55, 60, 61, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 20, [77, 81, 64, 9, 76, 82, 50], ⟨46, true, (61901/500000)⟩⟩, ⟨.polynomial 21, [62, 10, 24, 83, 26, 82, 51], ⟨68, true, (189487/1000000)⟩⟩, ⟨.polynomial 81, [27, 82, 37, 11, 22, 84, 32], ⟨259, true, (372181/1000000)⟩⟩, ⟨.polynomial 70, [6, 75, 38, 12, 40, 35, 56], ⟨256, true, (72097/250000)⟩⟩, ⟨.polynomial 23, [21, 75, 70, 42, 35, 82, 33], ⟨37, true, (33867/250000)⟩⟩, ⟨.polynomial 25, [87, 20, 85, 74, 42, 73, 62], ⟨569, true, (205379/1000000)⟩⟩, ⟨.polynomial 72, [83, 73, 47, 42, 81, 75, 51], ⟨257, true, (20897/125000)⟩⟩, ⟨.polynomial 28, [20, 15, 27, 75, 28, 25, 55], ⟨369, true, (254153/1000000)⟩⟩]
def state59 : List Endpoint := [⟨369, true, (254153/1000000)⟩, ⟨257, true, (20897/125000)⟩, ⟨569, true, (205379/1000000)⟩, ⟨37, true, (33867/250000)⟩, ⟨256, true, (72097/250000)⟩, ⟨259, true, (372181/1000000)⟩, ⟨68, true, (189487/1000000)⟩, ⟨46, true, (61901/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 33, [15, 87, 79], ⟨28, true, (403347/1000000)⟩⟩, ⟨.polynomial 34, [26, 89, 1], ⟨39, true, (554653/1000000)⟩⟩, ⟨.polynomial 36, [92, 91, 24], ⟨15, true, (191913/500000)⟩⟩, ⟨.polynomial 37, [93, 91, 5], ⟨59, true, (391379/1000000)⟩⟩, ⟨.polynomial 38, [93, 10, 24], ⟨18, true, (489433/1000000)⟩⟩, ⟨.polynomial 88, [47, 92, 41], ⟨68, false, (3007/10000)⟩⟩, ⟨.polynomial 40, [12, 94, 41], ⟨89, true, (287389/500000)⟩⟩, ⟨.polynomial 41, [23, 88, 83], ⟨123, true, (471993/1000000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (471993/1000000)⟩, ⟨89, true, (287389/500000)⟩, ⟨68, false, (3007/10000)⟩, ⟨18, true, (489433/1000000)⟩, ⟨59, true, (391379/1000000)⟩, ⟨15, true, (191913/500000)⟩, ⟨39, true, (554653/1000000)⟩, ⟨28, true, (403347/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [0, 58, 83], ⟨237, true, (109797/1000000)⟩⟩, ⟨.polynomial 93, [1, 65, 36], ⟨238, true, (13231/125000)⟩⟩, ⟨.polynomial 42, [93, 89, 22], ⟨248, true, (38977/125000)⟩⟩, ⟨.polynomial 73, [15, 92, 33], ⟨125, true, (289607/500000)⟩⟩, ⟨.polynomial 43, [13, 91, 22], ⟨258, true, (437097/1000000)⟩⟩, ⟨.polynomial 84, [94, 53, 33], ⟨128, true, (380011/500000)⟩⟩, ⟨.polynomial 74, [95, 94, 33], ⟨129, true, (283047/1000000)⟩⟩, ⟨.polynomial 75, [94, 39, 24], ⟨289, true, (300341/500000)⟩⟩]
def state61 : List Endpoint := [⟨289, true, (300341/500000)⟩, ⟨129, true, (283047/1000000)⟩, ⟨128, true, (380011/500000)⟩, ⟨258, true, (437097/1000000)⟩, ⟨125, true, (289607/500000)⟩, ⟨248, true, (38977/125000)⟩, ⟨238, true, (13231/125000)⟩, ⟨237, true, (109797/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 85, [57, 50], ⟨589, true, (75587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,6, false⟩, [83, 96, 104, 32, 65, 11], ⟨67, false, (224487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [84, 97, 105, 33, 31, 7], ⟨478, true, (31513/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [85, 98, 106, 34, 30, 6], ⟨578, true, (8879/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [86, 99, 107, 35, 16, 25, 3], ⟨579, true, (246163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [87, 100, 108, 36, 16, 7], ⟨178, true, (257331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [88, 101, 109, 37, 15, 6], ⟨789, true, (60523/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [87, 96, 110, 26, 20, 100, 92], ⟨157, true, (24667/62500)⟩⟩]
def state62 : List Endpoint := [⟨157, true, (24667/62500)⟩, ⟨789, true, (60523/250000)⟩, ⟨178, true, (257331/1000000)⟩, ⟨579, true, (246163/1000000)⟩, ⟨578, true, (8879/50000)⟩, ⟨478, true, (31513/250000)⟩, ⟨67, false, (224487/1000000)⟩, ⟨589, true, (75587/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨157, true, (24667/62500)⟩, ⟨789, true, (60523/250000)⟩, ⟨178, true, (257331/1000000)⟩, ⟨579, true, (246163/1000000)⟩, ⟨578, true, (8879/50000)⟩, ⟨478, true, (31513/250000)⟩, ⟨67, false, (224487/1000000)⟩, ⟨589, true, (75587/500000)⟩, ⟨289, true, (300341/500000)⟩, ⟨129, true, (283047/1000000)⟩, ⟨128, true, (380011/500000)⟩, ⟨258, true, (437097/1000000)⟩, ⟨125, true, (289607/500000)⟩, ⟨248, true, (38977/125000)⟩, ⟨238, true, (13231/125000)⟩, ⟨237, true, (109797/1000000)⟩, ⟨123, true, (471993/1000000)⟩, ⟨68, false, (3007/10000)⟩, ⟨59, true, (391379/1000000)⟩, ⟨39, true, (554653/1000000)⟩, ⟨28, true, (403347/1000000)⟩, ⟨369, true, (254153/1000000)⟩, ⟨257, true, (20897/125000)⟩, ⟨569, true, (205379/1000000)⟩, ⟨256, true, (72097/250000)⟩, ⟨68, true, (189487/1000000)⟩, ⟨46, true, (61901/500000)⟩, ⟨148, true, (230653/1000000)⟩, ⟨278, false, (69929/500000)⟩, ⟨27, true, (217347/1000000)⟩, ⟨26, true, (23817/200000)⟩, ⟨179, true, (38577/200000)⟩, ⟨189, true, (103467/500000)⟩, ⟨156, true, (98913/500000)⟩, ⟨279, true, (6669/25000)⟩, ⟨178, false, (309147/1000000)⟩, ⟨127, true, (404447/1000000)⟩, ⟨246, false, (121393/250000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨189, false, (124959411093/250000000000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨129, false, (113525626011/250000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨234, false, (151558679239/250000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 28, 30, 31, 32, 38, 39, 41, 42, 45, 46, 48, 54, 56, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [52, 33, 75, 76, 29, 22, 36], ⟨267, true, (221817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [53, 34, 76, 77, 21, 12, 11], ⟨268, true, (116341/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [53, 25, 76, 78, 79, 21], ⟨36, true, (208267/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [54, 26, 77, 79, 76, 7, 4], ⟨678, true, (134247/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [55, 27, 78, 80, 54, 11], ⟨689, false, (504741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [54, 71, 76, 20, 35, 2, 31], ⟨67, true, (6681/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, true⟩, [45, 62, 5, 75, 51, 34], ⟨268, false, (252791/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [46, 63, 6, 76, 20, 34, 12], ⟨468, true, (214977/1000000)⟩⟩]
def state63 : List Endpoint := [⟨468, true, (214977/1000000)⟩, ⟨268, false, (252791/500000)⟩, ⟨67, true, (6681/50000)⟩, ⟨689, false, (504741/1000000)⟩, ⟨678, true, (134247/1000000)⟩, ⟨36, true, (208267/1000000)⟩, ⟨268, true, (116341/250000)⟩, ⟨267, true, (221817/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [47, 64, 7, 77, 20, 8], ⟨156, true, (49743/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [48, 65, 8, 78, 19, 11], ⟨168, true, (51963/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [49, 66, 9, 79, 19, 41], ⟨169, true, (24309/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, true⟩, [50, 67, 10, 80, 78, 46], ⟨678, false, (6553/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [51, 68, 11, 81, 20, 44, 13], ⟨689, true, (147281/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [58, 3, 11, 82, 58], ⟨168, false, (24823/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, false⟩, [59, 4, 12, 83, 58, 55], ⟨169, false, (199671/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,8, true⟩, [60, 17, 82, 51, 28, 42], ⟨478, true, (63037/500000)⟩⟩]
def state64 : List Endpoint := [⟨478, true, (63037/500000)⟩, ⟨169, false, (199671/1000000)⟩, ⟨168, false, (24823/100000)⟩, ⟨689, true, (147281/500000)⟩, ⟨678, false, (6553/40000)⟩, ⟨169, true, (24309/250000)⟩, ⟨168, true, (51963/250000)⟩, ⟨156, true, (49743/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 5,8, true⟩, [61, 18, 83, 52, 27, 74], ⟨578, true, (35537/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, true⟩, [62, 19, 84, 53, 60, 58], ⟨789, false, (75847/200000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 1,9, true⟩, [11, 14, 85, 17, 27, 7, 50], ⟨179, true, (97351/500000)⟩⟩, ⟨.polynomial 48, [16, 93, 40], ⟨39, true, (27771/50000)⟩⟩, ⟨.polynomial 49, [95, 14, 76], ⟨17, true, (15981/50000)⟩⟩, ⟨.polynomial 86, [96, 46, 11], ⟨18, true, (490339/1000000)⟩⟩, ⟨.polynomial 50, [47, 96, 9], ⟨89, true, (577049/1000000)⟩⟩, ⟨.polynomial 52, [94, 90, 7], ⟨248, true, (156037/500000)⟩⟩]
def state65 : List Endpoint := [⟨248, true, (156037/500000)⟩, ⟨89, true, (577049/1000000)⟩, ⟨18, true, (490339/1000000)⟩, ⟨17, true, (15981/50000)⟩, ⟨39, true, (27771/50000)⟩, ⟨179, true, (97351/500000)⟩, ⟨789, false, (75847/200000)⟩, ⟨578, true, (35537/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 76, [48, 93, 15], ⟨125, true, (14509/25000)⟩⟩, ⟨.polynomial 53, [47, 92, 8], ⟨258, true, (437861/1000000)⟩⟩, ⟨.polynomial 54, [95, 25, 82], ⟨127, true, (407817/1000000)⟩⟩, ⟨.polynomial 83, [96, 25, 17], ⟨128, true, (95777/125000)⟩⟩, ⟨.polynomial 55, [73, 1, 95], ⟨178, false, (305777/1000000)⟩⟩, ⟨.polynomial 77, [98, 97, 18], ⟨129, true, (70809/250000)⟩⟩, ⟨.polynomial 78, [97, 64, 31], ⟨289, true, (150463/250000)⟩⟩, ⟨.polynomial 56, [93, 92, 27], ⟨368, true, (320247/1000000)⟩⟩]
def state66 : List Endpoint := [⟨368, true, (320247/1000000)⟩, ⟨289, true, (150463/250000)⟩, ⟨129, true, (70809/250000)⟩, ⟨178, false, (305777/1000000)⟩, ⟨128, true, (95777/125000)⟩, ⟨127, true, (407817/1000000)⟩, ⟨258, true, (437861/1000000)⟩, ⟨125, true, (14509/25000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨368, true, (320247/1000000)⟩, ⟨289, true, (150463/250000)⟩, ⟨129, true, (70809/250000)⟩, ⟨178, false, (305777/1000000)⟩, ⟨128, true, (95777/125000)⟩, ⟨127, true, (407817/1000000)⟩, ⟨258, true, (437861/1000000)⟩, ⟨125, true, (14509/25000)⟩, ⟨248, true, (156037/500000)⟩, ⟨89, true, (577049/1000000)⟩, ⟨18, true, (490339/1000000)⟩, ⟨17, true, (15981/50000)⟩, ⟨39, true, (27771/50000)⟩, ⟨179, true, (97351/500000)⟩, ⟨789, false, (75847/200000)⟩, ⟨169, false, (199671/1000000)⟩, ⟨168, false, (24823/100000)⟩, ⟨689, true, (147281/500000)⟩, ⟨678, false, (6553/40000)⟩, ⟨468, true, (214977/1000000)⟩, ⟨268, false, (252791/500000)⟩, ⟨67, true, (6681/50000)⟩, ⟨689, false, (504741/1000000)⟩, ⟨678, true, (134247/1000000)⟩, ⟨268, true, (116341/250000)⟩, ⟨157, true, (24667/62500)⟩, ⟨178, true, (257331/1000000)⟩, ⟨579, true, (246163/1000000)⟩, ⟨67, false, (224487/1000000)⟩, ⟨589, true, (75587/500000)⟩, ⟨238, true, (13231/125000)⟩, ⟨123, true, (471993/1000000)⟩, ⟨68, false, (3007/10000)⟩, ⟨59, true, (391379/1000000)⟩, ⟨28, true, (403347/1000000)⟩, ⟨68, true, (189487/1000000)⟩, ⟨148, true, (230653/1000000)⟩, ⟨26, true, (23817/200000)⟩, ⟨246, false, (121393/250000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨127, false, (113799/250000)⟩, ⟨27, false, (53111/200000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 24, 25, 26, 27, 28, 30, 32, 34, 35, 38, 39, 46, 48, 49, 50, 52, 57, 59, 62, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 5, [74, 71, 12, 73, 49], ⟨36, true, (208403/1000000)⟩⟩, ⟨.polynomial 59, [69, 3, 68, 6, 48], ⟨279, true, (53761/200000)⟩⟩, ⟨.polynomial 12, [33, 57, 4, 65, 48], ⟨139, true, (278441/1000000)⟩⟩, ⟨.polynomial 79, [10, 57, 69, 28, 43], ⟨156, true, (99603/500000)⟩⟩, ⟨.polynomial 13, [8, 59, 6, 60, 50], ⟨189, true, (104071/500000)⟩⟩, ⟨.polynomial 62, [71, 31, 9, 59, 45], ⟨168, true, (104559/500000)⟩⟩, ⟨.polynomial 63, [72, 19, 8, 60, 46], ⟨169, true, (48823/500000)⟩⟩, ⟨.polynomial 91, [12, 2, 9, 33, 51], ⟨179, true, (195599/1000000)⟩⟩]
def state67 : List Endpoint := [⟨179, true, (195599/1000000)⟩, ⟨169, true, (48823/500000)⟩, ⟨168, true, (104559/500000)⟩, ⟨189, true, (104071/500000)⟩, ⟨156, true, (99603/500000)⟩, ⟨139, true, (278441/1000000)⟩, ⟨279, true, (53761/200000)⟩, ⟨36, true, (208403/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 94, [40, 46, 45, 27, 32], ⟨46, false, (129373/500000)⟩⟩, ⟨.polynomial 64, [44, 74, 80, 33, 31], ⟨26, true, (60329/500000)⟩⟩, ⟨.polynomial 80, [76, 10, 34, 72, 26], ⟨236, true, (294331/1000000)⟩⟩, ⟨.polynomial 95, [77, 34, 35, 65, 27], ⟨267, true, (44929/200000)⟩⟩, ⟨.polynomial 65, [23, 76, 82, 17, 15], ⟨27, true, (44249/200000)⟩⟩, ⟨.polynomial 87, [47, 49, 23, 21, 57], ⟨48, true, (152527/500000)⟩⟩, ⟨.polynomial 15, [0, 78, 84, 22, 67], ⟨478, true, (1271/10000)⟩⟩, ⟨.polynomial 92, [49, 71, 25, 21, 59], ⟨58, true, (86403/200000)⟩⟩]
def state68 : List Endpoint := [⟨58, true, (86403/200000)⟩, ⟨478, true, (1271/10000)⟩, ⟨48, true, (152527/500000)⟩, ⟨27, true, (44249/200000)⟩, ⟨267, true, (44929/200000)⟩, ⟨236, true, (294331/1000000)⟩, ⟨26, true, (60329/500000)⟩, ⟨46, false, (129373/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 16, [0, 80, 86, 22, 69], ⟨578, true, (35831/200000)⟩⟩, ⟨.polynomial 96, [27, 81, 87, 21, 70], ⟨178, true, (129397/500000)⟩⟩, ⟨.polynomial 67, [88, 19, 27, 82, 71], ⟨789, true, (607/2500)⟩⟩, ⟨.polynomial 17, [27, 75, 23, 77, 64], ⟨148, true, (232227/1000000)⟩⟩, ⟨.polynomial 97, [28, 49, 21, 78, 65], ⟨489, true, (137077/1000000)⟩⟩, ⟨.polynomial 21, [77, 11, 25, 94, 27, 93, 67], ⟨68, true, (191517/1000000)⟩⟩, ⟨.polynomial 81, [28, 93, 51, 12, 23, 95, 54], ⟨259, true, (19111/50000)⟩⟩, ⟨.polynomial 98, [81, 94, 2, 96, 80, 1, 14], ⟨589, true, (151531/1000000)⟩⟩]
def state69 : List Endpoint := [⟨589, true, (151531/1000000)⟩, ⟨259, true, (19111/50000)⟩, ⟨68, true, (191517/1000000)⟩, ⟨489, true, (137077/1000000)⟩, ⟨148, true, (232227/1000000)⟩, ⟨789, true, (607/2500)⟩, ⟨178, true, (129397/500000)⟩, ⟨578, true, (35831/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 70, [8, 89, 0, 14, 57, 48, 72], ⟨256, true, (146451/500000)⟩⟩, ⟨.polynomial 23, [24, 89, 85, 59, 46, 55, 45], ⟨37, true, (140503/1000000)⟩⟩, ⟨.polynomial 25, [99, 23, 97, 89, 59, 88, 78], ⟨569, true, (205709/1000000)⟩⟩, ⟨.polynomial 72, [96, 88, 66, 58, 95, 90, 69], ⟨257, true, (168789/1000000)⟩⟩, ⟨.polynomial 28, [23, 17, 29, 90, 30, 28, 72], ⟨369, true, (1289/5000)⟩⟩, ⟨.polynomial 33, [16, 99, 93], ⟨28, true, (81449/200000)⟩⟩, ⟨.polynomial 34, [29, 101, 1], ⟨39, true, (559203/1000000)⟩⟩, ⟨.polynomial 36, [104, 103, 27], ⟨15, true, (192603/500000)⟩⟩]
def state70 : List Endpoint := [⟨15, true, (192603/500000)⟩, ⟨39, true, (559203/1000000)⟩, ⟨28, true, (81449/200000)⟩, ⟨369, true, (1289/5000)⟩, ⟨257, true, (168789/1000000)⟩, ⟨569, true, (205709/1000000)⟩, ⟨37, true, (140503/1000000)⟩, ⟨256, true, (146451/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨15, true, (192603/500000)⟩, ⟨39, true, (559203/1000000)⟩, ⟨28, true, (81449/200000)⟩, ⟨369, true, (1289/5000)⟩, ⟨257, true, (168789/1000000)⟩, ⟨569, true, (205709/1000000)⟩, ⟨37, true, (140503/1000000)⟩, ⟨256, true, (146451/500000)⟩, ⟨259, true, (19111/50000)⟩, ⟨68, true, (191517/1000000)⟩, ⟨148, true, (232227/1000000)⟩, ⟨789, true, (607/2500)⟩, ⟨178, true, (129397/500000)⟩, ⟨578, true, (35831/200000)⟩, ⟨478, true, (1271/10000)⟩, ⟨48, true, (152527/500000)⟩, ⟨27, true, (44249/200000)⟩, ⟨267, true, (44929/200000)⟩, ⟨236, true, (294331/1000000)⟩, ⟨26, true, (60329/500000)⟩, ⟨179, true, (195599/1000000)⟩, ⟨169, true, (48823/500000)⟩, ⟨168, true, (104559/500000)⟩, ⟨189, true, (104071/500000)⟩, ⟨156, true, (99603/500000)⟩, ⟨279, true, (53761/200000)⟩, ⟨789, false, (75847/200000)⟩, ⟨169, false, (199671/1000000)⟩, ⟨689, true, (147281/500000)⟩, ⟨678, false, (6553/40000)⟩, ⟨689, false, (504741/1000000)⟩, ⟨268, true, (116341/250000)⟩, ⟨579, true, (246163/1000000)⟩, ⟨67, false, (224487/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨27, false, (53111/200000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨38, false, (51007109723/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 46, 47, 49, 50, 54, 56, 59, 60, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 37, [67, 65, 5], ⟨59, true, (391709/1000000)⟩⟩, ⟨.polynomial 38, [67, 10, 23], ⟨18, true, (98727/200000)⟩⟩, ⟨.polynomial 88, [35, 66, 31], ⟨68, false, (18457/62500)⟩⟩, ⟨.polynomial 40, [12, 68, 31], ⟨89, true, (579079/1000000)⟩⟩, ⟨.polynomial 41, [22, 64, 60], ⟨123, true, (480331/1000000)⟩⟩, ⟨.polynomial 42, [67, 63, 19], ⟨248, true, (3131/10000)⟩⟩, ⟨.polynomial 73, [13, 66, 30], ⟨125, true, (146277/250000)⟩⟩, ⟨.polynomial 43, [11, 65, 20], ⟨258, true, (27559/62500)⟩⟩]
def state71 : List Endpoint := [⟨258, true, (27559/62500)⟩, ⟨125, true, (146277/250000)⟩, ⟨248, true, (3131/10000)⟩, ⟨123, true, (480331/1000000)⟩, ⟨89, true, (579079/1000000)⟩, ⟨68, false, (18457/62500)⟩, ⟨18, true, (98727/200000)⟩, ⟨59, true, (391709/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 44, [68, 25, 56], ⟨127, true, (82129/200000)⟩⟩, ⟨.polynomial 84, [69, 40, 31], ⟨128, true, (383741/500000)⟩⟩, ⟨.polynomial 74, [70, 69, 31], ⟨129, true, (141823/500000)⟩⟩, ⟨.polynomial 99, [49, 69, 23], ⟨127, false, (1137/2500)⟩⟩, ⟨.polynomial 75, [70, 37, 23], ⟨289, true, (120921/200000)⟩⟩, ⟨.polynomial 100, [35, 40, 43], ⟨189, false, (247647/500000)⟩⟩, ⟨.polynomial 85, [46, 40], ⟨589, true, (38727/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [62, 73, 79, 31, 30, 9], ⟨478, true, (7957/62500)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (7957/62500)⟩, ⟨589, true, (38727/250000)⟩, ⟨189, false, (247647/500000)⟩, ⟨289, true, (120921/200000)⟩, ⟨127, false, (1137/2500)⟩, ⟨129, true, (141823/500000)⟩, ⟨128, true, (383741/500000)⟩, ⟨127, true, (82129/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [63, 74, 80, 32, 15, 24, 1], ⟨579, true, (125247/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [64, 75, 81, 33, 15, 7], ⟨178, true, (259733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 6,8, true⟩, [65, 76, 82, 34, 27, 49], ⟨678, true, (16911/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [66, 77, 83, 35, 15, 6], ⟨789, true, (48757/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [65, 73, 84, 26, 20, 77, 70], ⟨157, true, (394923/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [65, 45, 87, 88, 37, 25, 12], ⟨267, true, (112527/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [66, 46, 88, 89, 24, 14, 12], ⟨268, true, (23491/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 28, 88, 90, 91, 24], ⟨36, true, (209071/1000000)⟩⟩]
def state73 : List Endpoint := [⟨36, true, (209071/1000000)⟩, ⟨268, true, (23491/50000)⟩, ⟨267, true, (112527/500000)⟩, ⟨157, true, (394923/1000000)⟩, ⟨789, true, (48757/200000)⟩, ⟨678, true, (16911/125000)⟩, ⟨178, true, (259733/1000000)⟩, ⟨579, true, (125247/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [67, 29, 89, 91, 66, 9], ⟨689, false, (252041/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [13, 73, 3, 85, 66, 87], ⟨246, false, (121313/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [14, 74, 4, 86, 20, 36, 10], ⟨468, true, (217219/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [15, 75, 5, 87, 20, 6], ⟨156, true, (100201/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [16, 76, 6, 88, 18, 10], ⟨168, true, (4201/20000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [17, 77, 7, 89, 18, 49], ⟨169, true, (48999/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [18, 78, 8, 90, 17, 53, 10], ⟨689, true, (296501/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [69, 2, 8, 91, 69], ⟨168, false, (121887/500000)⟩⟩]
def state74 : List Endpoint := [⟨168, false, (121887/500000)⟩, ⟨689, true, (296501/1000000)⟩, ⟨169, true, (48999/500000)⟩, ⟨168, true, (4201/20000)⟩, ⟨156, true, (100201/500000)⟩, ⟨468, true, (217219/1000000)⟩, ⟨246, false, (121313/250000)⟩, ⟨689, false, (252041/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨168, false, (121887/500000)⟩, ⟨689, true, (296501/1000000)⟩, ⟨169, true, (48999/500000)⟩, ⟨168, true, (4201/20000)⟩, ⟨156, true, (100201/500000)⟩, ⟨468, true, (217219/1000000)⟩, ⟨246, false, (121313/250000)⟩, ⟨689, false, (252041/500000)⟩, ⟨36, true, (209071/1000000)⟩, ⟨268, true, (23491/50000)⟩, ⟨267, true, (112527/500000)⟩, ⟨157, true, (394923/1000000)⟩, ⟨789, true, (48757/200000)⟩, ⟨678, true, (16911/125000)⟩, ⟨178, true, (259733/1000000)⟩, ⟨579, true, (125247/500000)⟩, ⟨589, true, (38727/250000)⟩, ⟨189, false, (247647/500000)⟩, ⟨127, true, (82129/200000)⟩, ⟨258, true, (27559/62500)⟩, ⟨248, true, (3131/10000)⟩, ⟨123, true, (480331/1000000)⟩, ⟨68, false, (18457/62500)⟩, ⟨59, true, (391709/1000000)⟩, ⟨28, true, (81449/200000)⟩, ⟨369, true, (1289/5000)⟩, ⟨257, true, (168789/1000000)⟩, ⟨256, true, (146451/500000)⟩, ⟨68, true, (191517/1000000)⟩, ⟨148, true, (232227/1000000)⟩, ⟨26, true, (60329/500000)⟩, ⟨189, true, (104071/500000)⟩, ⟨279, true, (53761/200000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨27, false, (53111/200000)⟩, ⟨134, false, (213301/250000)⟩, ⟨289, false, (839094309801/1000000000000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨124, false, (213301/250000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (248892119013/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 23, 24, 26, 27, 29, 31, 34, 35, 36, 39, 41, 42, 51, 55, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [37, 14, 56, 18, 37], ⟨127, false, (453861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,8, true⟩, [38, 15, 57, 19, 21, 30], ⟨478, true, (127597/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,8, true⟩, [39, 16, 58, 20, 21, 50], ⟨578, true, (7209/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, true⟩, [40, 17, 59, 21, 39, 20], ⟨789, false, (372263/1000000)⟩⟩, ⟨.polynomial 47, [12, 68, 58], ⟨13, true, (395071/1000000)⟩⟩, ⟨.polynomial 48, [13, 68, 30], ⟨39, true, (559871/1000000)⟩⟩, ⟨.polynomial 86, [70, 34, 9], ⟨18, true, (494567/1000000)⟩⟩, ⟨.polynomial 50, [35, 70, 8], ⟨89, true, (290509/500000)⟩⟩]
def state75 : List Endpoint := [⟨89, true, (290509/500000)⟩, ⟨18, true, (494567/1000000)⟩, ⟨39, true, (559871/1000000)⟩, ⟨13, true, (395071/1000000)⟩, ⟨789, false, (372263/1000000)⟩, ⟨578, true, (7209/40000)⟩, ⟨478, true, (127597/1000000)⟩, ⟨127, false, (453861/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 52, [68, 64, 6], ⟨248, true, (313597/1000000)⟩⟩, ⟨.polynomial 76, [36, 67, 13], ⟨125, true, (9161/15625)⟩⟩, ⟨.polynomial 53, [36, 66, 7], ⟨258, true, (221007/500000)⟩⟩, ⟨.polynomial 54, [69, 21, 57], ⟨127, true, (205527/500000)⟩⟩, ⟨.polynomial 83, [70, 21, 15], ⟨128, true, (77287/100000)⟩⟩, ⟨.polynomial 77, [71, 70, 15], ⟨129, true, (141999/500000)⟩⟩, ⟨.polynomial 78, [70, 46, 26], ⟨289, true, (60559/100000)⟩⟩, ⟨.polynomial 90, [68, 66, 29], ⟨138, true, (445733/1000000)⟩⟩]
def state76 : List Endpoint := [⟨138, true, (445733/1000000)⟩, ⟨289, true, (60559/100000)⟩, ⟨129, true, (141999/500000)⟩, ⟨128, true, (77287/100000)⟩, ⟨127, true, (205527/500000)⟩, ⟨258, true, (221007/500000)⟩, ⟨125, true, (9161/15625)⟩, ⟨248, true, (313597/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 56, [68, 67, 29], ⟨368, true, (40161/125000)⟩⟩, ⟨.polynomial 5, [83, 80, 11, 82, 59], ⟨36, true, (52297/250000)⟩⟩, ⟨.polynomial 59, [78, 4, 77, 6, 58], ⟨279, true, (33847/125000)⟩⟩, ⟨.polynomial 101, [40, 50, 5, 3, 56], ⟨139, true, (28089/100000)⟩⟩, ⟨.polynomial 79, [10, 66, 78, 31, 19], ⟨156, true, (201061/1000000)⟩⟩, ⟨.polynomial 13, [8, 68, 7, 69, 60], ⟨189, true, (209241/1000000)⟩⟩, ⟨.polynomial 62, [80, 36, 9, 68, 21], ⟨168, true, (211589/1000000)⟩⟩, ⟨.polynomial 102, [81, 1, 9, 0, 60], ⟨169, true, (1541/15625)⟩⟩]
def state77 : List Endpoint := [⟨169, true, (1541/15625)⟩, ⟨168, true, (211589/1000000)⟩, ⟨189, true, (209241/1000000)⟩, ⟨156, true, (201061/1000000)⟩, ⟨139, true, (28089/100000)⟩, ⟨279, true, (33847/125000)⟩, ⟨36, true, (52297/250000)⟩, ⟨368, true, (40161/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 94, [46, 30, 54, 29, 33], ⟨46, false, (249227/1000000)⟩⟩, ⟨.polynomial 64, [53, 82, 88, 34, 32], ⟨26, true, (30503/250000)⟩⟩, ⟨.polynomial 80, [84, 9, 35, 80, 26], ⟨236, true, (18863/62500)⟩⟩, ⟨.polynomial 95, [85, 40, 36, 73, 27], ⟨267, true, (230849/1000000)⟩⟩, ⟨.polynomial 92, [52, 76, 21, 17, 65], ⟨58, true, (438459/1000000)⟩⟩, ⟨.polynomial 16, [0, 85, 91, 18, 74], ⟨578, true, (90669/500000)⟩⟩, ⟨.polynomial 96, [23, 86, 92, 17, 75], ⟨178, true, (52207/200000)⟩⟩, ⟨.polynomial 103, [59, 87, 93, 40, 76], ⟨678, true, (27241/200000)⟩⟩]
def state78 : List Endpoint := [⟨678, true, (27241/200000)⟩, ⟨178, true, (52207/200000)⟩, ⟨578, true, (90669/500000)⟩, ⟨58, true, (438459/1000000)⟩, ⟨267, true, (230849/1000000)⟩, ⟨236, true, (18863/62500)⟩, ⟨26, true, (30503/250000)⟩, ⟨46, false, (249227/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨678, true, (27241/200000)⟩, ⟨178, true, (52207/200000)⟩, ⟨578, true, (90669/500000)⟩, ⟨58, true, (438459/1000000)⟩, ⟨267, true, (230849/1000000)⟩, ⟨236, true, (18863/62500)⟩, ⟨26, true, (30503/250000)⟩, ⟨46, false, (249227/1000000)⟩, ⟨169, true, (1541/15625)⟩, ⟨168, true, (211589/1000000)⟩, ⟨189, true, (209241/1000000)⟩, ⟨156, true, (201061/1000000)⟩, ⟨139, true, (28089/100000)⟩, ⟨279, true, (33847/125000)⟩, ⟨36, true, (52297/250000)⟩, ⟨289, true, (60559/100000)⟩, ⟨129, true, (141999/500000)⟩, ⟨128, true, (77287/100000)⟩, ⟨258, true, (221007/500000)⟩, ⟨248, true, (313597/1000000)⟩, ⟨89, true, (290509/500000)⟩, ⟨13, true, (395071/1000000)⟩, ⟨789, false, (372263/1000000)⟩, ⟨127, false, (453861/1000000)⟩, ⟨168, false, (121887/500000)⟩, ⟨689, true, (296501/1000000)⟩, ⟨268, true, (23491/50000)⟩, ⟨579, true, (125247/500000)⟩, ⟨589, true, (38727/250000)⟩, ⟨123, true, (480331/1000000)⟩, ⟨59, true, (391709/1000000)⟩, ⟨28, true, (81449/200000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨27, false, (53111/200000)⟩, ⟨134, false, (213301/250000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨13, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (625209/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10318930771/50000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 24, 27, 28, 31, 32, 33, 41, 47, 48, 53, 55, 56, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 67, [58, 15, 20, 53, 42], ⟨789, true, (61097/250000)⟩⟩, ⟨.polynomial 17, [20, 46, 18, 48, 37], ⟨148, true, (233721/1000000)⟩⟩, ⟨.polynomial 97, [21, 30, 17, 49, 38], ⟨489, true, (139401/1000000)⟩⟩, ⟨.polynomial 104, [22, 4, 56, 1, 38], ⟨478, true, (32109/250000)⟩⟩, ⟨.polynomial 21, [49, 10, 21, 65, 22, 64, 41], ⟨68, true, (193349/1000000)⟩⟩, ⟨.polynomial 98, [52, 64, 2, 66, 51, 0, 12], ⟨589, true, (15887/100000)⟩⟩, ⟨.polynomial 70, [9, 60, 0, 12, 36, 32, 44], ⟨256, true, (297283/1000000)⟩⟩, ⟨.polynomial 105, [60, 28, 65, 36, 38, 57, 40], ⟨138, true, (89839/200000)⟩⟩]
def state79 : List Endpoint := [⟨138, true, (89839/200000)⟩, ⟨256, true, (297283/1000000)⟩, ⟨589, true, (15887/100000)⟩, ⟨68, true, (193349/1000000)⟩, ⟨478, true, (32109/250000)⟩, ⟨489, true, (139401/1000000)⟩, ⟨148, true, (233721/1000000)⟩, ⟨789, true, (61097/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 25, [69, 20, 67, 60, 38, 59, 49], ⟨569, true, (206151/1000000)⟩⟩, ⟨.polynomial 72, [66, 59, 41, 38, 65, 61, 43], ⟨257, true, (170169/1000000)⟩⟩, ⟨.polynomial 27, [63, 24, 68, 15, 41, 59, 43], ⟨368, true, (321577/1000000)⟩⟩, ⟨.polynomial 28, [21, 16, 26, 62, 27, 0, 46], ⟨369, true, (261343/1000000)⟩⟩, ⟨.polynomial 29, [65, 72, 70, 67, 43, 55, 36], ⟨27, true, (226323/1000000)⟩⟩, ⟨.polynomial 33, [0, 71, 66], ⟨28, true, (412323/1000000)⟩⟩, ⟨.polynomial 34, [28, 73, 2], ⟨39, true, (563531/1000000)⟩⟩, ⟨.polynomial 36, [76, 75, 26], ⟨15, true, (387061/1000000)⟩⟩]
def state80 : List Endpoint := [⟨15, true, (387061/1000000)⟩, ⟨39, true, (563531/1000000)⟩, ⟨28, true, (412323/1000000)⟩, ⟨27, true, (226323/1000000)⟩, ⟨369, true, (261343/1000000)⟩, ⟨368, true, (321577/1000000)⟩, ⟨257, true, (170169/1000000)⟩, ⟨569, true, (206151/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 37, [77, 75, 7], ⟨59, true, (392151/1000000)⟩⟩, ⟨.polynomial 38, [77, 12, 26], ⟨18, true, (248969/500000)⟩⟩, ⟨.polynomial 40, [13, 77, 43], ⟨89, true, (11657/20000)⟩⟩, ⟨.polynomial 41, [24, 74, 70], ⟨123, true, (7622/15625)⟩⟩, ⟨.polynomial 89, [0, 43, 70], ⟨237, true, (126947/1000000)⟩⟩, ⟨.polynomial 93, [1, 56, 13], ⟨238, true, (130409/1000000)⟩⟩, ⟨.polynomial 42, [78, 75, 18], ⟨248, true, (78609/250000)⟩⟩, ⟨.polynomial 73, [16, 78, 34], ⟨125, true, (36959/62500)⟩⟩]
def state81 : List Endpoint := [⟨125, true, (36959/62500)⟩, ⟨248, true, (78609/250000)⟩, ⟨238, true, (130409/1000000)⟩, ⟨237, true, (126947/1000000)⟩, ⟨123, true, (7622/15625)⟩, ⟨89, true, (11657/20000)⟩, ⟨18, true, (248969/500000)⟩, ⟨59, true, (392151/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨125, true, (36959/62500)⟩, ⟨248, true, (78609/250000)⟩, ⟨238, true, (130409/1000000)⟩, ⟨237, true, (126947/1000000)⟩, ⟨123, true, (7622/15625)⟩, ⟨89, true, (11657/20000)⟩, ⟨18, true, (248969/500000)⟩, ⟨59, true, (392151/1000000)⟩, ⟨15, true, (387061/1000000)⟩, ⟨39, true, (563531/1000000)⟩, ⟨28, true, (412323/1000000)⟩, ⟨27, true, (226323/1000000)⟩, ⟨369, true, (261343/1000000)⟩, ⟨257, true, (170169/1000000)⟩, ⟨569, true, (206151/1000000)⟩, ⟨68, true, (193349/1000000)⟩, ⟨148, true, (233721/1000000)⟩, ⟨789, true, (61097/250000)⟩, ⟨678, true, (27241/200000)⟩, ⟨178, true, (52207/200000)⟩, ⟨578, true, (90669/500000)⟩, ⟨267, true, (230849/1000000)⟩, ⟨169, true, (1541/15625)⟩, ⟨168, true, (211589/1000000)⟩, ⟨189, true, (209241/1000000)⟩, ⟨156, true, (201061/1000000)⟩, ⟨279, true, (33847/125000)⟩, ⟨789, false, (372263/1000000)⟩, ⟨268, true, (23491/50000)⟩, ⟨579, true, (125247/500000)⟩, ⟨27, false, (53111/200000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨89, false, (205354077137/250000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨15, false, (58547401753/100000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 22, 23, 24, 25, 26, 28, 32, 33, 34, 35, 37, 46, 50, 51, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 43, [13, 45, 20], ⟨258, true, (444507/1000000)⟩⟩, ⟨.polynomial 44, [48, 22, 39], ⟨127, true, (416849/1000000)⟩⟩, ⟨.polynomial 84, [49, 30, 25], ⟨128, true, (774409/1000000)⟩⟩, ⟨.polynomial 74, [50, 49, 25], ⟨129, true, (17789/62500)⟩⟩, ⟨.polynomial 99, [35, 49, 23], ⟨127, false, (452559/1000000)⟩⟩, ⟨.polynomial 99, [3, 36, 50], ⟨178, false, (59349/200000)⟩⟩, ⟨.polynomial 75, [51, 32, 23], ⟨289, true, (152041/250000)⟩⟩, ⟨.polynomial 106, [50, 49, 25], ⟨368, true, (64441/200000)⟩⟩]
def state82 : List Endpoint := [⟨368, true, (64441/200000)⟩, ⟨289, true, (152041/250000)⟩, ⟨178, false, (59349/200000)⟩, ⟨127, false, (452559/1000000)⟩, ⟨129, true, (17789/62500)⟩, ⟨128, true, (774409/1000000)⟩, ⟨127, true, (416849/1000000)⟩, ⟨258, true, (444507/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 85, [37, 35], ⟨589, true, (7967/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,1, false⟩, [46, 54, 58, 20, 17, 9, 49], ⟨157, true, (396533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [47, 55, 59, 21, 16, 7], ⟨178, true, (131023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 6,8, true⟩, [48, 56, 60, 22, 26, 39], ⟨678, true, (136583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [49, 57, 61, 23, 17, 5], ⟨789, true, (49059/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [49, 38, 64, 65, 23, 12, 10], ⟨268, true, (474951/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [49, 28, 64, 66, 67, 23], ⟨36, true, (104917/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [50, 29, 65, 67, 49, 6], ⟨689, false, (503299/1000000)⟩⟩]
def state83 : List Endpoint := [⟨689, false, (503299/1000000)⟩, ⟨36, true, (104917/500000)⟩, ⟨268, true, (474951/1000000)⟩, ⟨789, true, (49059/200000)⟩, ⟨678, true, (136583/1000000)⟩, ⟨178, true, (131023/500000)⟩, ⟨157, true, (396533/1000000)⟩, ⟨589, true, (7967/50000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [11, 54, 37, 63, 13, 5], ⟨168, true, (212989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [48, 0, 3, 64, 21, 19], ⟨236, true, (151137/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [49, 1, 4, 65, 49], ⟨268, false, (100121/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [50, 2, 5, 66, 50], ⟨168, false, (238643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [51, 3, 6, 67, 16, 44], ⟨169, true, (99283/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [52, 10, 66, 19, 52], ⟨127, false, (112887/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,8, true⟩, [53, 11, 67, 20, 23, 38], ⟨478, true, (129101/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,8, true⟩, [54, 12, 68, 21, 22, 63], ⟨578, true, (182647/1000000)⟩⟩]
def state84 : List Endpoint := [⟨578, true, (182647/1000000)⟩, ⟨478, true, (129101/1000000)⟩, ⟨127, false, (112887/250000)⟩, ⟨169, true, (99283/1000000)⟩, ⟨168, false, (238643/1000000)⟩, ⟨268, false, (100121/200000)⟩, ⟨236, true, (151137/500000)⟩, ⟨168, true, (212989/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 3,8, false⟩, [5, 12, 69, 45, 26, 16], ⟨378, true, (95437/1000000)⟩⟩, ⟨.polynomial 48, [10, 75, 37], ⟨39, true, (564177/1000000)⟩⟩, ⟨.polynomial 86, [77, 41, 9], ⟨18, true, (249669/500000)⟩⟩, ⟨.polynomial 51, [9, 74, 71], ⟨123, true, (244137/500000)⟩⟩, ⟨.polynomial 52, [76, 73, 5], ⟨248, true, (315101/1000000)⟩⟩, ⟨.polynomial 53, [42, 74, 5], ⟨258, true, (55727/125000)⟩⟩, ⟨.polynomial 54, [8, 77, 68], ⟨267, false, (66387/250000)⟩⟩, ⟨.polynomial 83, [78, 17, 14], ⟨128, true, (39047/50000)⟩⟩]
def state85 : List Endpoint := [⟨128, true, (39047/50000)⟩, ⟨267, false, (66387/250000)⟩, ⟨258, true, (55727/125000)⟩, ⟨248, true, (315101/1000000)⟩, ⟨123, true, (244137/500000)⟩, ⟨18, true, (249669/500000)⟩, ⟨39, true, (564177/1000000)⟩, ⟨378, true, (95437/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨128, true, (39047/50000)⟩, ⟨267, false, (66387/250000)⟩, ⟨258, true, (55727/125000)⟩, ⟨248, true, (315101/1000000)⟩, ⟨123, true, (244137/500000)⟩, ⟨18, true, (249669/500000)⟩, ⟨39, true, (564177/1000000)⟩, ⟨378, true, (95437/1000000)⟩, ⟨127, false, (112887/250000)⟩, ⟨169, true, (99283/1000000)⟩, ⟨168, false, (238643/1000000)⟩, ⟨689, false, (503299/1000000)⟩, ⟨268, true, (474951/1000000)⟩, ⟨789, true, (49059/200000)⟩, ⟨678, true, (136583/1000000)⟩, ⟨178, true, (131023/500000)⟩, ⟨157, true, (396533/1000000)⟩, ⟨178, false, (59349/200000)⟩, ⟨127, true, (416849/1000000)⟩, ⟨237, true, (126947/1000000)⟩, ⟨59, true, (392151/1000000)⟩, ⟨28, true, (412323/1000000)⟩, ⟨68, true, (193349/1000000)⟩, ⟨148, true, (233721/1000000)⟩, ⟨279, true, (33847/125000)⟩, ⟨27, false, (53111/200000)⟩, ⟨128, false, (806593574463/1000000000000)⟩, ⟨258, false, (376247107087/500000000000)⟩, ⟨125, false, (39681069229/50000000000)⟩, ⟨59, false, (131713995311/250000000000)⟩, ⟨28, false, (90310887727/200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66325299651/200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (625209/1000000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 18, 19, 20, 21, 22, 26, 30, 35, 39, 42, 47, 48, 58, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 77, [39, 38, 9], ⟨129, true, (285283/1000000)⟩⟩, ⟨.polynomial 78, [38, 25, 14], ⟨289, true, (609071/1000000)⟩⟩, ⟨.polynomial 56, [37, 9, 16], ⟨368, true, (16251/50000)⟩⟩, ⟨.polynomial 5, [48, 45, 9, 47, 32], ⟨36, true, (209949/1000000)⟩⟩, ⟨.polynomial 13, [4, 36, 3, 37, 32], ⟨189, true, (210723/1000000)⟩⟩, ⟨.polynomial 62, [44, 20, 5, 36, 13], ⟨168, true, (214811/1000000)⟩⟩, ⟨.polynomial 102, [45, 1, 5, 0, 32], ⟨169, true, (6267/62500)⟩⟩, ⟨.polynomial 91, [25, 2, 6, 22, 33], ⟨179, true, (12599/62500)⟩⟩]
def state86 : List Endpoint := [⟨179, true, (12599/62500)⟩, ⟨169, true, (6267/62500)⟩, ⟨168, true, (214811/1000000)⟩, ⟨189, true, (210723/1000000)⟩, ⟨36, true, (209949/1000000)⟩, ⟨368, true, (16251/50000)⟩, ⟨289, true, (609071/1000000)⟩, ⟨129, true, (285283/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 64, [30, 46, 50, 20, 19], ⟨26, true, (123489/1000000)⟩⟩, ⟨.polynomial 80, [48, 6, 21, 45, 19], ⟨236, true, (311751/1000000)⟩⟩, ⟨.polynomial 65, [35, 27, 51, 28, 47], ⟨17, false, (215243/500000)⟩⟩, ⟨.polynomial 107, [30, 25, 48, 46, 12], ⟨378, true, (12233/125000)⟩⟩, ⟨.polynomial 87, [33, 35, 17, 15, 38], ⟨48, true, (62909/200000)⟩⟩, ⟨.polynomial 96, [18, 50, 54, 13, 43], ⟨178, true, (263679/1000000)⟩⟩, ⟨.polynomial 103, [36, 51, 55, 26, 44], ⟨678, true, (137639/1000000)⟩⟩, ⟨.polynomial 17, [18, 48, 15, 49, 42], ⟨148, true, (235381/1000000)⟩⟩]
def state87 : List Endpoint := [⟨148, true, (235381/1000000)⟩, ⟨678, true, (137639/1000000)⟩, ⟨178, true, (263679/1000000)⟩, ⟨48, true, (62909/200000)⟩, ⟨378, true, (12233/125000)⟩, ⟨17, false, (215243/500000)⟩, ⟨236, true, (311751/1000000)⟩, ⟨26, true, (123489/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 104, [19, 2, 53, 0, 42], ⟨478, true, (130147/1000000)⟩⟩, ⟨.polynomial 21, [50, 8, 17, 61, 19, 60, 45], ⟨68, true, (97679/500000)⟩⟩, ⟨.polynomial 108, [53, 18, 3, 22, 6, 57, 26], ⟨368, true, (32983/100000)⟩⟩, ⟨.polynomial 28, [14, 9, 17, 55, 18, 0, 45], ⟨369, true, (268327/1000000)⟩⟩, ⟨.polynomial 29, [57, 63, 61, 59, 41, 51, 30], ⟨27, true, (14573/62500)⟩⟩, ⟨.polynomial 109, [65, 13, 63, 37, 41, 52, 10], ⟨569, true, (53483/250000)⟩⟩, ⟨.polynomial 31, [55, 60, 22, 0, 24, 15, 50], ⟨689, true, (152851/500000)⟩⟩, ⟨.polynomial 32, [14, 65, 61], ⟨29, true, (309489/1000000)⟩⟩]
def state88 : List Endpoint := [⟨29, true, (309489/1000000)⟩, ⟨689, true, (152851/500000)⟩, ⟨569, true, (53483/250000)⟩, ⟨27, true, (14573/62500)⟩, ⟨369, true, (268327/1000000)⟩, ⟨368, true, (32983/100000)⟩, ⟨68, true, (97679/500000)⟩, ⟨478, true, (130147/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨29, true, (309489/1000000)⟩, ⟨689, true, (152851/500000)⟩, ⟨569, true, (53483/250000)⟩, ⟨27, true, (14573/62500)⟩, ⟨369, true, (268327/1000000)⟩, ⟨68, true, (97679/500000)⟩, ⟨478, true, (130147/1000000)⟩, ⟨48, true, (62909/200000)⟩, ⟨236, true, (311751/1000000)⟩, ⟨168, true, (214811/1000000)⟩, ⟨36, true, (209949/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 6, 7, 11, 14, 18, 20, 60, 61, 63, 64, 65, 66, 67, 68] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 33, [3, 15, 12], ⟨28, true, (13099/31250)⟩⟩, ⟨.polynomial 110, [11, 18, 12], ⟨13, true, (395949/1000000)⟩⟩, ⟨.polynomial 34, [12, 18, 6], ⟨39, true, (142819/250000)⟩⟩, ⟨.polynomial 37, [21, 19, 5], ⟨59, true, (99983/250000)⟩⟩, ⟨.polynomial 38, [21, 9, 13], ⟨18, true, (503169/1000000)⟩⟩, ⟨.polynomial 40, [10, 21, 6], ⟨89, true, (29703/50000)⟩⟩, ⟨.polynomial 41, [14, 19, 17], ⟨123, true, (497751/1000000)⟩⟩, ⟨.polynomial 42, [21, 19, 13], ⟨248, true, (316147/1000000)⟩⟩]
def state89 : List Endpoint := [⟨248, true, (316147/1000000)⟩, ⟨123, true, (497751/1000000)⟩, ⟨89, true, (29703/50000)⟩, ⟨18, true, (503169/1000000)⟩, ⟨59, true, (99983/250000)⟩, ⟨39, true, (142819/250000)⟩, ⟨13, true, (395949/1000000)⟩, ⟨28, true, (13099/31250)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-13099/31250),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-309489/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-142819/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-395949/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-62909/200000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-29703/50000),[])]
def factor6 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-503169/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-99983/250000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-497751/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-316147/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (13099/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((13099/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (309489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((309489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (142819/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((142819/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (395949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((395949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (62909/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((62909/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (29703/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((29703/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (503169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((503169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (99983/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((99983/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (497751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((497751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (316147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((316147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((83183/250000),(70007/200000)), ((215067/1000000),(13577/50000)), ((798457/1000000),(85493/100000)), ((770879/1000000),(213301/250000)), ((164151/200000),(85493/100000)), ((835901/1000000),(213301/250000)), ((40489/250000),(10559/31250)), ((105029/250000),(120139/200000)), ((479943/1000000),(409223/500000)), ((177413/1000000),(414797/1000000)), ((193351/200000),1), ((228167/500000),(530397/1000000)), ((110699/500000),(255573/1000000)), ((486663/500000),1)]

def box0 : Box := [((83183/250000),(97517/250000)), ((215067/1000000),(87457/200000)), ((760749/1000000),(85493/100000)), ((561133/1000000),(213301/250000)), ((625209/1000000),(85493/100000)), ((370307/500000),(213301/250000)), ((40489/250000),(10559/31250)), ((105029/250000),(120139/200000)), ((479943/1000000),(409223/500000)), ((177413/1000000),(414797/1000000)), ((458509/500000),1), ((228167/500000),(530397/1000000)), ((110699/500000),(114249/250000)), ((457249/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(83183/250000)⟩, ⟨0,1,true,(25767/125000)⟩, ⟨0,10,true,(458509/500000)⟩, ⟨0,11,true,(228167/500000)⟩, ⟨1,1,true,(215067/1000000)⟩, ⟨2,2,true,(628261/1000000)⟩, ⟨3,0,false,(97517/250000)⟩, ⟨3,2,true,(760749/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((83183/250000),(70007/200000)), ((215067/1000000),(87457/200000)), ((760749/1000000),(85493/100000)), ((770879/1000000),(213301/250000)), ((164151/200000),(85493/100000)), ((835901/1000000),(213301/250000)), ((40489/250000),(10559/31250)), ((105029/250000),(120139/200000)), ((479943/1000000),(409223/500000)), ((177413/1000000),(414797/1000000)), ((193351/200000),1), ((228167/500000),(530397/1000000)), ((110699/500000),(114249/250000)), ((954157/1000000),1)]
def cutGroup1 : List Cut := [⟨3,5,true,(198967/250000)⟩, ⟨4,3,true,(770879/1000000)⟩, ⟨5,10,true,(931297/1000000)⟩, ⟨5,13,true,(954157/1000000)⟩, ⟨6,0,false,(70007/200000)⟩, ⟨6,5,true,(835901/1000000)⟩, ⟨6,10,true,(193351/200000)⟩, ⟨7,4,true,(164151/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨7,12,false,(255573/1000000)⟩, ⟨7,13,true,(486663/500000)⟩, ⟨8,1,false,(13577/50000)⟩, ⟨8,2,true,(798457/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact coordinate_false p hbox hs hstate89


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR
  exact Stage1.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmmm
