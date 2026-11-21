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

/-! The scalar contradiction of the HA/CR route Rpmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmpm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) false] ++ base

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
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨368, false, (371374867742899/690250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,8) false (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((371374867742899/690250000000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (482263837/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-482263837/1575025000))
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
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
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(1,[126, 289]), (-1,[128, 269]), (-1,[129, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,4,1,6⟩
def clause : Clause := [[(-1,[248, 168]), (1,[128, 468]), (-1,[268, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (-1,[167, 28]), (1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (-1,[128, 46]), (1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 0 2 5 6
def clause : Clause := [[(-1,[25, 168]), (1,[256, 18]), (-1,[56, 128]), (-1,[26, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(1,[128, 679]), (-1,[189, 267]), (-1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (9,5,4,8,2) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,9)]), (-1,[(8,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,0,5,8,9⟩
def clause : Clause := [[(1,[25, 289]), (-1,[28, 259]), (-1,[29, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(1,[28, 578]), (-1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(-1,[136, 289]), (-1,[169, 238]), (1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (-1,[56, 249]), (1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(-1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (1,[168, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 6 0 2 1 8
def clause : Clause := [[(-1,[12, 568]), (-1,[128, 56]), (1,[18, 256]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 2 6 8 9
def clause : Clause := [[(-1,[268, 179]), (1,[689, 127]), (-1,[289, 167]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 0 2 1 8
def clause : Clause := [[(-1,[12, 689]), (1,[128, 69]), (-1,[18, 269]), (-1,[28, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(1,[126, 689]), (-1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(1,[156, 279]), (-1,[167, 259]), (-1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 8 0 2 1 6
def clause : Clause := [[(-1,[12, 678]), (-1,[126, 78]), (-1,[16, 278]), (1,[26, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [[(-1,[12, 268]), (1,[26, 128]), (-1,[28, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [[(-1,[136, 189]), (-1,[138, 169]), (1,[139, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 6 2 3 7 8
def clause : Clause := [[(1,[237, 168]), (-1,[378, 126]), (-1,[278, 136]), (-1,[238, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (9,5,4,8,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 6 2 5 8 9
def clause : Clause := [[(-1,[258, 69]), (-1,[589, 26]), (-1,[289, 56]), (1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(1,[67, 128]), (-1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [[(-1,[248, 569]), (-1,[489, 256]), (-1,[289, 456]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,1,7,8,9⟩
def clause : Clause := [[(-1,[167, 689]), (1,[168, 679]), (-1,[169, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,2,5,1,6⟩
def clause : Clause := [[(-1,[258, 168]), (1,[128, 568]), (-1,[268, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (1,[268, 578]), (-1,[278, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 9 2 1 6 7
def clause : Clause := [[(-1,[126, 579]), (-1,[167, 259]), (-1,[267, 159]), (1,[127, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 6 0 2 7 8
def clause : Clause := [[(1,[27, 168]), (-1,[278, 16]), (-1,[78, 126]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 9 0 2 1 7
def clause : Clause := [[(-1,[12, 679]), (1,[127, 69]), (-1,[17, 269]), (-1,[27, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 9 5 4 8 2 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 8) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 73, 71], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [5, 53, 48], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [83, 59, 81, 61, 6], ⟨24, true, (106629/500000)⟩⟩, ⟨.polynomial 3, [84, 49, 82, 53, 7], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 4, [55, 52, 54, 53, 7], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [83, 47, 81, 50, 26], ⟨358, true, (50693/500000)⟩⟩, ⟨.polynomial 6, [71, 47, 70, 51, 8], ⟨235, true, (41583/200000)⟩⟩, ⟨.polynomial 7, [48, 43, 1, 47, 8], ⟨356, true, (56959/250000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (56959/250000)⟩, ⟨235, true, (41583/200000)⟩, ⟨358, true, (50693/500000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨24, true, (106629/500000)⟩, ⟨178, false, (46733/100000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 32, 76, 59, 23], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [68, 49, 4, 53, 22], ⟨146, true, (4021/25000)⟩⟩, ⟨.polynomial 10, [65, 50, 5, 51, 23], ⟨156, true, (33153/250000)⟩⟩, ⟨.polynomial 11, [6, 49, 62, 51, 24], ⟨168, true, (28287/200000)⟩⟩, ⟨.polynomial 12, [63, 40, 3, 41, 19], ⟨189, true, (53527/500000)⟩⟩, ⟨.polynomial 13, [54, 38, 53, 41, 12], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 14, [84, 61, 80, 66, 12], ⟨27, true, (111043/1000000)⟩⟩, ⟨.polynomial 15, [84, 62, 81, 66, 37], ⟨178, true, (174941/1000000)⟩⟩]
def state1 : List Endpoint := [⟨178, true, (174941/1000000)⟩, ⟨27, true, (111043/1000000)⟩, ⟨139, true, (30543/250000)⟩, ⟨189, true, (53527/500000)⟩, ⟨168, true, (28287/200000)⟩, ⟨156, true, (33153/250000)⟩, ⟨146, true, (4021/25000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 45, 67, 49, 22], ⟨148, true, (40299/250000)⟩⟩, ⟨.polynomial 17, [74, 44, 63, 50, 23], ⟨489, true, (109507/1000000)⟩⟩, ⟨.polynomial 18, [75, 6, 67, 1, 22], ⟨468, true, (100597/1000000)⟩⟩, ⟨.polynomial 19, [72, 1, 65, 51, 27], ⟨589, true, (54247/500000)⟩⟩, ⟨.polynomial 20, [84, 93, 60, 102, 15, 98, 37], ⟨236, true, (1833/12500)⟩⟩, ⟨.polynomial 21, [80, 94, 11, 103, 16, 96, 38], ⟨246, true, (146881/1000000)⟩⟩, ⟨.polynomial 22, [5, 104, 73, 97, 79, 96, 32], ⟨58, true, (51747/200000)⟩⟩, ⟨.polynomial 23, [63, 95, 48, 101, 9, 96, 40], ⟨369, true, (65583/500000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (65583/500000)⟩, ⟨58, true, (51747/200000)⟩, ⟨246, true, (146881/1000000)⟩, ⟨236, true, (1833/12500)⟩, ⟨589, true, (54247/500000)⟩, ⟨468, true, (100597/1000000)⟩, ⟨489, true, (109507/1000000)⟩, ⟨148, true, (40299/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 95, 58, 104, 83, 97, 31], ⟨46, true, (95183/1000000)⟩⟩, ⟨.polynomial 25, [54, 105, 76, 98, 79, 96, 32], ⟨68, true, (137203/1000000)⟩⟩, ⟨.polynomial 26, [85, 92, 9, 11, 83, 96, 30], ⟨47, true, (174849/1000000)⟩⟩, ⟨.polynomial 27, [22, 93, 53, 106, 79, 1, 42], ⟨267, true, (49023/500000)⟩⟩, ⟨.polynomial 28, [73, 80, 62, 91, 69, 86, 30], ⟨257, true, (54309/500000)⟩⟩, ⟨.polynomial 29, [107, 77, 21, 25, 102, 90, 34], ⟨36, true, (66249/500000)⟩⟩, ⟨.polynomial 30, [70, 76, 66, 21, 68, 78, 41], ⟨168, true, (39047/250000)⟩⟩, ⟨.polynomial 31, [113, 71, 104, 95, 111, 72, 51], ⟨256, true, (69211/500000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (69211/500000)⟩, ⟨168, true, (39047/250000)⟩, ⟨36, true, (66249/500000)⟩, ⟨257, true, (54309/500000)⟩, ⟨267, true, (49023/500000)⟩, ⟨47, true, (174849/1000000)⟩, ⟨68, true, (137203/1000000)⟩, ⟨46, true, (95183/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 109, 98, 96, 111, 71, 33], ⟨27, true, (112813/1000000)⟩⟩, ⟨.polynomial 33, [11, 19, 81, 77, 89, 73, 46], ⟨469, true, (18199/125000)⟩⟩, ⟨.polynomial 34, [2, 20, 82, 75, 87, 74, 47], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 35, [84, 21, 81, 75, 83, 73, 48], ⟨689, true, (11797/62500)⟩⟩, ⟨.polynomial 36, [117, 17, 87, 11, 115, 26, 51], ⟨246, true, (79873/500000)⟩⟩, ⟨.polynomial 37, [119, 6, 110, 88, 117, 66, 52], ⟨256, true, (38033/250000)⟩⟩, ⟨.polynomial 38, [25, 10, 84, 64, 29, 61, 42], ⟨679, true, (25043/250000)⟩⟩, ⟨.polynomial 39, [84, 23, 73, 74, 80, 69, 41], ⟨578, true, (18791/200000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (18791/200000)⟩, ⟨679, true, (25043/250000)⟩, ⟨256, true, (38033/250000)⟩, ⟨246, true, (79873/500000)⟩, ⟨689, true, (11797/62500)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (18199/125000)⟩, ⟨27, true, (112813/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (18791/200000)⟩, ⟨679, true, (25043/250000)⟩, ⟨256, true, (38033/250000)⟩, ⟨246, true, (79873/500000)⟩, ⟨689, true, (11797/62500)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (18199/125000)⟩, ⟨27, true, (112813/1000000)⟩, ⟨168, true, (39047/250000)⟩, ⟨36, true, (66249/500000)⟩, ⟨257, true, (54309/500000)⟩, ⟨267, true, (49023/500000)⟩, ⟨47, true, (174849/1000000)⟩, ⟨68, true, (137203/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨58, true, (51747/200000)⟩, ⟨236, true, (1833/12500)⟩, ⟨589, true, (54247/500000)⟩, ⟨489, true, (109507/1000000)⟩, ⟨148, true, (40299/250000)⟩, ⟨139, true, (30543/250000)⟩, ⟨189, true, (53527/500000)⟩, ⟨156, true, (33153/250000)⟩, ⟨146, true, (4021/25000)⟩, ⟨129, true, (243/2500)⟩, ⟨235, true, (41583/200000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨24, true, (106629/500000)⟩, ⟨368, false, (371374867742899/690250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 26, 27, 29, 30, 31, 33, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 83, 84, 86, 87, 88, 91, 97, 98, 99, 100, 102, 103, 106, 107, 108, 110, 111, 113, 115, 118, 120, 121, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [7, 78, 69], ⟨28, true, (298813/1000000)⟩⟩, ⟨.polynomial 41, [15, 83, 25], ⟨14, true, (349023/1000000)⟩⟩, ⟨.polynomial 42, [16, 81, 8], ⟨49, true, (13351/40000)⟩⟩, ⟨.polynomial 43, [86, 82, 8], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 44, [86, 17, 12], ⟨18, true, (386391/1000000)⟩⟩, ⟨.polynomial 45, [18, 84, 9], ⟨89, true, (83791/200000)⟩⟩, ⟨.polynomial 46, [23, 76, 21], ⟨239, true, (185403/500000)⟩⟩, ⟨.polynomial 47, [10, 77, 13], ⟨249, true, (199169/500000)⟩⟩]
def state5 : List Endpoint := [⟨249, true, (199169/500000)⟩, ⟨239, true, (185403/500000)⟩, ⟨89, true, (83791/200000)⟩, ⟨18, true, (386391/1000000)⟩, ⟨59, true, (162787/500000)⟩, ⟨49, true, (13351/40000)⟩, ⟨14, true, (349023/1000000)⟩, ⟨28, true, (298813/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 35, 31], ⟨125, true, (387983/1000000)⟩⟩, ⟨.polynomial 49, [11, 79, 14], ⟨259, true, (192353/500000)⟩⟩, ⟨.polynomial 50, [20, 79, 10], ⟨258, true, (295573/1000000)⟩⟩, ⟨.polynomial 51, [38, 22, 64], ⟨127, true, (58857/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [63, 81, 90, 19, 99, 46], ⟨127, false, (520793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [64, 82, 91, 20, 41, 46], ⟨279, false, (54193/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [65, 83, 92, 21, 98, 89, 73], ⟨457, true, (30529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [66, 84, 93, 22, 13, 89, 35], ⟨147, true, (66153/250000)⟩⟩]
def state6 : List Endpoint := [⟨147, true, (66153/250000)⟩, ⟨457, true, (30529/250000)⟩, ⟨279, false, (54193/100000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨127, true, (58857/200000)⟩, ⟨258, true, (295573/1000000)⟩, ⟨259, true, (192353/500000)⟩, ⟨125, true, (387983/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [67, 85, 94, 23, 13, 8, 35], ⟨479, true, (1261/6250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [68, 86, 95, 24, 33, 6], ⟨578, true, (49831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [69, 87, 96, 25, 14, 8, 36], ⟨579, true, (98593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [70, 88, 97, 26, 14, 90], ⟨178, true, (777/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [71, 89, 98, 27, 14, 88], ⟨789, true, (40021/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [69, 45, 103, 35, 17, 79, 75], ⟨569, true, (71339/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [69, 45, 104, 105, 51, 97, 96], ⟨246, true, (234449/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [70, 46, 105, 106, 30, 33, 11], ⟨267, true, (135623/1000000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (135623/1000000)⟩, ⟨246, true, (234449/1000000)⟩, ⟨569, true, (71339/500000)⟩, ⟨789, true, (40021/200000)⟩, ⟨178, true, (777/4000)⟩, ⟨579, true, (98593/500000)⟩, ⟨578, true, (49831/500000)⟩, ⟨479, true, (1261/6250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [71, 47, 106, 107, 36, 9, 8], ⟨467, true, (15279/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [71, 3, 104, 108, 113, 51, 18], ⟨236, true, (74169/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [72, 4, 105, 109, 25, 15, 94], ⟨268, true, (11013/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [73, 5, 106, 110, 105, 9, 6], ⟨678, true, (109031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [71, 92, 55, 2, 19, 93], ⟨156, true, (5501/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [68, 85, 98, 102, 115, 43, 42], ⟨67, true, (6221/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [17, 83, 6, 57, 105, 90, 15], ⟨456, true, (32921/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [18, 84, 7, 58, 23, 88, 14], ⟨469, true, (33817/200000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (33817/200000)⟩, ⟨456, true, (32921/250000)⟩, ⟨67, true, (6221/62500)⟩, ⟨156, true, (5501/40000)⟩, ⟨678, true, (109031/1000000)⟩, ⟨268, true, (11013/31250)⟩, ⟨236, true, (74169/500000)⟩, ⟨467, true, (15279/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (33817/200000)⟩, ⟨456, true, (32921/250000)⟩, ⟨67, true, (6221/62500)⟩, ⟨156, true, (5501/40000)⟩, ⟨678, true, (109031/1000000)⟩, ⟨268, true, (11013/31250)⟩, ⟨467, true, (15279/100000)⟩, ⟨267, true, (135623/1000000)⟩, ⟨246, true, (234449/1000000)⟩, ⟨789, true, (40021/200000)⟩, ⟨178, true, (777/4000)⟩, ⟨579, true, (98593/500000)⟩, ⟨578, true, (49831/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨279, false, (54193/100000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨258, true, (295573/1000000)⟩, ⟨259, true, (192353/500000)⟩, ⟨239, true, (185403/500000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨679, true, (25043/250000)⟩, ⟨256, true, (38033/250000)⟩, ⟨36, true, (66249/500000)⟩, ⟨257, true, (54309/500000)⟩, ⟨68, true, (137203/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨58, true, (51747/200000)⟩, ⟨139, true, (30543/250000)⟩, ⟨189, true, (53527/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨368, false, (371374867742899/690250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 21, 22, 25, 31, 33, 34, 41, 42, 45, 47, 48, 53, 54, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [15, 53, 7, 30, 16, 55, 12], ⟨568, true, (172779/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [16, 54, 8, 31, 18, 55, 12], ⟨569, true, (10359/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [17, 55, 9, 32, 73, 12], ⟨168, true, (162437/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [18, 56, 10, 33, 71, 31, 12], ⟨689, true, (230313/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [18, 24, 74, 11, 89, 84, 83], ⟨16, true, (124919/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,3, false⟩, [40, 1, 75, 10, 81, 23], ⟨236, true, (158959/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [41, 2, 76, 11, 77, 35], ⟨126, true, (56359/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [42, 3, 77, 12, 43, 35], ⟨168, false, (369757/1000000)⟩⟩]
def state9 : List Endpoint := [⟨168, false, (369757/1000000)⟩, ⟨126, true, (56359/500000)⟩, ⟨236, true, (158959/1000000)⟩, ⟨16, true, (124919/1000000)⟩, ⟨689, true, (230313/1000000)⟩, ⟨168, true, (162437/1000000)⟩, ⟨569, true, (10359/62500)⟩, ⟨568, true, (172779/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [40, 12, 69, 70, 94, 92, 27], ⟨27, true, (5143/40000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [41, 13, 70, 71, 36, 61, 37], ⟨179, true, (5067/50000)⟩⟩, ⟨.polynomial 52, [27, 45], ⟨589, true, (15427/125000)⟩⟩, ⟨.polynomial 53, [64, 15], ⟨128, true, (708881/1000000)⟩⟩, ⟨.polynomial 54, [16, 32], ⟨289, true, (716053/1000000)⟩⟩, ⟨.polynomial 55, [4, 91, 82], ⟨28, true, (12583/40000)⟩⟩, ⟨.polynomial 56, [36, 9, 78], ⟨13, true, (350417/1000000)⟩⟩, ⟨.polynomial 0, [96, 10, 18], ⟨15, true, (88861/250000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (88861/250000)⟩, ⟨13, true, (350417/1000000)⟩, ⟨28, true, (12583/40000)⟩, ⟨289, true, (716053/1000000)⟩, ⟨128, true, (708881/1000000)⟩, ⟨589, true, (15427/125000)⟩, ⟨179, true, (5067/50000)⟩, ⟨27, true, (5143/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [64, 97, 11], ⟨156, false, (442071/1000000)⟩⟩, ⟨.polynomial 57, [12, 19, 70], ⟨17, true, (63491/200000)⟩⟩, ⟨.polynomial 58, [13, 42, 15], ⟨18, true, (424559/1000000)⟩⟩, ⟨.polynomial 59, [13, 12, 83], ⟨123, true, (364677/1000000)⟩⟩, ⟨.polynomial 60, [14, 90, 45], ⟨239, true, (613/1600)⟩⟩, ⟨.polynomial 61, [29, 91, 21], ⟨249, true, (248267/500000)⟩⟩, ⟨.polynomial 62, [45, 91, 34], ⟨258, true, (1883/6250)⟩⟩, ⟨.polynomial 63, [44, 93, 21], ⟨259, true, (102719/250000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (102719/250000)⟩, ⟨258, true, (1883/6250)⟩, ⟨249, true, (248267/500000)⟩, ⟨239, true, (613/1600)⟩, ⟨123, true, (364677/1000000)⟩, ⟨18, true, (424559/1000000)⟩, ⟨17, true, (63491/200000)⟩, ⟨156, false, (442071/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [17, 31, 77], ⟨127, true, (341341/1000000)⟩⟩, ⟨.polynomial 1, [61, 0, 94], ⟨178, false, (404989/1000000)⟩⟩, ⟨.polynomial 65, [92, 88, 32], ⟨346, true, (33879/100000)⟩⟩, ⟨.polynomial 66, [89, 88, 31], ⟨368, true, (295031/1000000)⟩⟩, ⟨.polynomial 2, [113, 100, 14, 102, 64], ⟨24, true, (59127/250000)⟩⟩, ⟨.polynomial 67, [15, 5, 60, 6, 64], ⟨25, true, (92261/500000)⟩⟩, ⟨.polynomial 3, [115, 17, 16, 59, 66], ⟨29, true, (11577/100000)⟩⟩, ⟨.polynomial 4, [19, 101, 60, 36, 66], ⟨126, true, (114297/1000000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (114297/1000000)⟩, ⟨29, true, (11577/100000)⟩, ⟨25, true, (92261/500000)⟩, ⟨24, true, (59127/250000)⟩, ⟨368, true, (295031/1000000)⟩, ⟨346, true, (33879/100000)⟩, ⟨178, false, (404989/1000000)⟩, ⟨127, true, (341341/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨126, true, (114297/1000000)⟩, ⟨29, true, (11577/100000)⟩, ⟨25, true, (92261/500000)⟩, ⟨24, true, (59127/250000)⟩, ⟨368, true, (295031/1000000)⟩, ⟨346, true, (33879/100000)⟩, ⟨178, false, (404989/1000000)⟩, ⟨127, true, (341341/1000000)⟩, ⟨259, true, (102719/250000)⟩, ⟨258, true, (1883/6250)⟩, ⟨249, true, (248267/500000)⟩, ⟨239, true, (613/1600)⟩, ⟨123, true, (364677/1000000)⟩, ⟨18, true, (424559/1000000)⟩, ⟨17, true, (63491/200000)⟩, ⟨156, false, (442071/1000000)⟩, ⟨15, true, (88861/250000)⟩, ⟨13, true, (350417/1000000)⟩, ⟨28, true, (12583/40000)⟩, ⟨289, true, (716053/1000000)⟩, ⟨128, true, (708881/1000000)⟩, ⟨589, true, (15427/125000)⟩, ⟨179, true, (5067/50000)⟩, ⟨168, false, (369757/1000000)⟩, ⟨16, true, (124919/1000000)⟩, ⟨569, true, (10359/62500)⟩, ⟨568, true, (172779/1000000)⟩, ⟨456, true, (32921/250000)⟩, ⟨678, true, (109031/1000000)⟩, ⟨268, true, (11013/31250)⟩, ⟨267, true, (135623/1000000)⟩, ⟨246, true, (234449/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨279, false, (54193/100000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨58, true, (51747/200000)⟩, ⟨189, true, (53527/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 30, 31, 33, 36, 37, 39, 40, 45, 46, 47, 58, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [86, 36, 81, 20, 50], ⟨129, true, (50387/500000)⟩⟩, ⟨.polynomial 68, [17, 69, 25, 70, 55], ⟨156, true, (150339/1000000)⟩⟩, ⟨.polynomial 12, [22, 60, 1, 61, 45], ⟨189, true, (109793/1000000)⟩⟩, ⟨.polynomial 13, [72, 59, 71, 61, 18], ⟨139, true, (130993/1000000)⟩⟩, ⟨.polynomial 69, [4, 8, 33, 72, 27], ⟨236, true, (44959/250000)⟩⟩, ⟨.polynomial 14, [19, 77, 85, 12, 11], ⟨27, true, (151283/1000000)⟩⟩, ⟨.polynomial 70, [41, 78, 86, 15, 61], ⟨578, true, (6293/62500)⟩⟩, ⟨.polynomial 15, [20, 79, 87, 27, 62], ⟨178, true, (50947/250000)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (50947/250000)⟩, ⟨578, true, (6293/62500)⟩, ⟨27, true, (151283/1000000)⟩, ⟨236, true, (44959/250000)⟩, ⟨139, true, (130993/1000000)⟩, ⟨189, true, (109793/1000000)⟩, ⟨156, true, (150339/1000000)⟩, ⟨129, true, (50387/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [82, 67, 28, 71, 50], ⟨148, true, (162871/1000000)⟩⟩, ⟨.polynomial 17, [83, 30, 28, 72, 51], ⟨489, true, (61129/500000)⟩⟩, ⟨.polynomial 19, [18, 0, 29, 72, 54], ⟨589, true, (133287/1000000)⟩⟩, ⟨.polynomial 22, [2, 13, 31, 94, 85, 27, 56], ⟨58, true, (2307/8000)⟩⟩, ⟨.polynomial 25, [71, 97, 32, 94, 21, 36, 55], ⟨68, true, (153023/1000000)⟩⟩, ⟨.polynomial 71, [30, 85, 80, 31, 27, 91, 53], ⟨37, true, (108857/1000000)⟩⟩, ⟨.polynomial 72, [83, 43, 12, 92, 82, 23, 54], ⟨356, true, (272437/1000000)⟩⟩, ⟨.polynomial 73, [83, 34, 71, 93, 11, 44, 55], ⟨369, true, (72323/500000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (72323/500000)⟩, ⟨356, true, (272437/1000000)⟩, ⟨37, true, (108857/1000000)⟩, ⟨68, true, (153023/1000000)⟩, ⟨58, true, (2307/8000)⟩, ⟨589, true, (133287/1000000)⟩, ⟨489, true, (61129/500000)⟩, ⟨148, true, (162871/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [100, 89, 1, 17, 98, 27, 57], ⟨36, true, (2416/15625)⟩⟩, ⟨.polynomial 74, [100, 90, 44, 18, 99, 27, 58], ⟨46, true, (20619/200000)⟩⟩, ⟨.polynomial 75, [89, 91, 86, 28, 23, 17, 64], ⟨146, true, (172629/1000000)⟩⟩, ⟨.polynomial 76, [88, 92, 87, 27, 4, 18, 65], ⟨156, true, (1221/8000)⟩⟩, ⟨.polynomial 77, [77, 39, 48, 19, 12, 93, 53], ⟨168, true, (178127/1000000)⟩⟩, ⟨.polynomial 78, [98, 88, 53, 33, 96, 90, 59], ⟨257, true, (25087/200000)⟩⟩, ⟨.polynomial 33, [53, 18, 95, 93, 32, 90, 70], ⟨469, true, (191757/1000000)⟩⟩, ⟨.polynomial 79, [109, 49, 43, 105, 41, 3, 73], ⟨256, true, (172653/1000000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (172653/1000000)⟩, ⟨469, true, (191757/1000000)⟩, ⟨257, true, (25087/200000)⟩, ⟨168, true, (178127/1000000)⟩, ⟨156, true, (1221/8000)⟩, ⟨146, true, (172629/1000000)⟩, ⟨46, true, (20619/200000)⟩, ⟨36, true, (2416/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [53, 46, 43, 81, 97, 16, 58], ⟨689, true, (46567/200000)⟩⟩, ⟨.polynomial 38, [22, 55, 44, 82, 24, 53, 65], ⟨679, true, (27543/250000)⟩⟩, ⟨.polynomial 81, [112, 1, 39, 99, 44, 82, 66], ⟨69, true, (6731/62500)⟩⟩, ⟨.polynomial 40, [21, 107, 99], ⟨28, true, (337283/1000000)⟩⟩, ⟨.polynomial 42, [10, 1, 5], ⟨49, true, (100637/250000)⟩⟩, ⟨.polynomial 82, [111, 53, 9], ⟨15, true, (23159/62500)⟩⟩, ⟨.polynomial 43, [112, 3, 55], ⟨59, true, (9161/25000)⟩⟩, ⟨.polynomial 45, [18, 4, 6], ⟨89, true, (246777/500000)⟩⟩]
def state16 : List Endpoint := [⟨89, true, (246777/500000)⟩, ⟨59, true, (9161/25000)⟩, ⟨15, true, (23159/62500)⟩, ⟨49, true, (100637/250000)⟩, ⟨28, true, (337283/1000000)⟩, ⟨69, true, (6731/62500)⟩, ⟨679, true, (27543/250000)⟩, ⟨689, true, (46567/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [27, 105, 16], ⟨239, true, (208741/500000)⟩⟩, ⟨.polynomial 47, [64, 106, 10], ⟨249, true, (259603/500000)⟩⟩, ⟨.polynomial 48, [10, 34, 14], ⟨125, true, (17583/40000)⟩⟩, ⟨.polynomial 49, [11, 108, 60], ⟨259, true, (431397/1000000)⟩⟩, ⟨.polynomial 50, [14, 108, 29], ⟨258, true, (319123/1000000)⟩⟩, ⟨.polynomial 51, [37, 67, 94], ⟨127, true, (8573/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [93, 110, 118, 32, 39, 77], ⟨279, false, (540499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [94, 111, 119, 33, 10, 5, 29], ⟨479, true, (122011/500000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (122011/500000)⟩, ⟨279, false, (540499/1000000)⟩, ⟨127, true, (8573/25000)⟩, ⟨258, true, (319123/1000000)⟩, ⟨259, true, (431397/1000000)⟩, ⟨125, true, (17583/40000)⟩, ⟨249, true, (259603/500000)⟩, ⟨239, true, (208741/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨479, true, (122011/500000)⟩, ⟨279, false, (540499/1000000)⟩, ⟨127, true, (8573/25000)⟩, ⟨258, true, (319123/1000000)⟩, ⟨259, true, (431397/1000000)⟩, ⟨125, true, (17583/40000)⟩, ⟨249, true, (259603/500000)⟩, ⟨239, true, (208741/500000)⟩, ⟨89, true, (246777/500000)⟩, ⟨59, true, (9161/25000)⟩, ⟨15, true, (23159/62500)⟩, ⟨28, true, (337283/1000000)⟩, ⟨69, true, (6731/62500)⟩, ⟨679, true, (27543/250000)⟩, ⟨256, true, (172653/1000000)⟩, ⟨257, true, (25087/200000)⟩, ⟨168, true, (178127/1000000)⟩, ⟨156, true, (1221/8000)⟩, ⟨146, true, (172629/1000000)⟩, ⟨46, true, (20619/200000)⟩, ⟨36, true, (2416/15625)⟩, ⟨369, true, (72323/500000)⟩, ⟨356, true, (272437/1000000)⟩, ⟨37, true, (108857/1000000)⟩, ⟨68, true, (153023/1000000)⟩, ⟨58, true, (2307/8000)⟩, ⟨589, true, (133287/1000000)⟩, ⟨27, true, (151283/1000000)⟩, ⟨236, true, (44959/250000)⟩, ⟨139, true, (130993/1000000)⟩, ⟨189, true, (109793/1000000)⟩, ⟨129, true, (50387/500000)⟩, ⟨126, true, (114297/1000000)⟩, ⟨29, true, (11577/100000)⟩, ⟨24, true, (59127/250000)⟩, ⟨17, true, (63491/200000)⟩, ⟨289, true, (716053/1000000)⟩, ⟨128, true, (708881/1000000)⟩, ⟨16, true, (124919/1000000)⟩, ⟨569, true, (10359/62500)⟩, ⟨456, true, (32921/250000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 39, 40, 41, 43, 54, 59, 60, 64, 65, 67, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [60, 77, 85, 27, 25, 3], ⟨578, true, (4369/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [61, 78, 86, 28, 10, 5, 27], ⟨579, true, (114403/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [62, 79, 87, 29, 10, 38], ⟨789, true, (108741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [61, 73, 88, 26, 13, 77, 67], ⟨157, true, (62723/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 21, 42, 91, 38, 86, 85], ⟨246, true, (241027/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 22, 43, 92, 32, 20, 7], ⟨267, true, (81029/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [62, 45, 18, 93, 17, 9, 42], ⟨268, true, (75923/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [63, 46, 19, 94, 92, 6, 4], ⟨678, true, (28297/250000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (28297/250000)⟩, ⟨268, true, (75923/200000)⟩, ⟨267, true, (81029/500000)⟩, ⟨246, true, (241027/1000000)⟩, ⟨157, true, (62723/200000)⟩, ⟨789, true, (108741/500000)⟩, ⟨579, true, (114403/500000)⟩, ⟨578, true, (4369/40000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [62, 83, 88, 92, 98, 28, 27], ⟨67, true, (51553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [63, 84, 89, 93, 23, 31, 49], ⟨567, true, (15729/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,8, true⟩, [63, 83, 42, 38, 62, 53], ⟨368, false, (534349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [64, 84, 43, 39, 16, 85], ⟨156, true, (153669/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [54, 74, 6, 44, 94, 81, 53], ⟨456, true, (65877/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [55, 75, 7, 45, 19, 79, 13], ⟨469, true, (202253/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [56, 76, 8, 46, 17, 78, 13], ⟨568, true, (11831/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [57, 77, 9, 47, 19, 78, 13], ⟨569, true, (183233/1000000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (183233/1000000)⟩, ⟨568, true, (11831/62500)⟩, ⟨469, true, (202253/1000000)⟩, ⟨456, true, (65877/500000)⟩, ⟨156, true, (153669/1000000)⟩, ⟨368, false, (534349/1000000)⟩, ⟨567, true, (15729/100000)⟩, ⟨67, true, (51553/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [58, 78, 10, 48, 52, 46, 13], ⟨689, true, (241689/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [18, 30, 95, 11, 108, 52, 103], ⟨16, true, (6581/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,3, false⟩, [63, 1, 96, 11, 101, 25], ⟨236, true, (190681/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [64, 2, 97, 12, 56, 50], ⟨126, true, (118861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [65, 3, 98, 13, 66, 50], ⟨168, false, (339203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [66, 4, 99, 14, 66], ⟨689, false, (10097/25000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [11, 14, 92, 93, 51, 83, 52], ⟨179, true, (10397/100000)⟩⟩, ⟨.polynomial 52, [27, 68], ⟨589, true, (27679/200000)⟩⟩]
def state20 : List Endpoint := [⟨589, true, (27679/200000)⟩, ⟨179, true, (10397/100000)⟩, ⟨689, false, (10097/25000)⟩, ⟨168, false, (339203/1000000)⟩, ⟨126, true, (118861/1000000)⟩, ⟨236, true, (190681/1000000)⟩, ⟨16, true, (6581/50000)⟩, ⟨689, true, (241689/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨589, true, (27679/200000)⟩, ⟨179, true, (10397/100000)⟩, ⟨689, false, (10097/25000)⟩, ⟨168, false, (339203/1000000)⟩, ⟨126, true, (118861/1000000)⟩, ⟨236, true, (190681/1000000)⟩, ⟨16, true, (6581/50000)⟩, ⟨569, true, (183233/1000000)⟩, ⟨568, true, (11831/62500)⟩, ⟨469, true, (202253/1000000)⟩, ⟨456, true, (65877/500000)⟩, ⟨156, true, (153669/1000000)⟩, ⟨567, true, (15729/100000)⟩, ⟨67, true, (51553/500000)⟩, ⟨678, true, (28297/250000)⟩, ⟨268, true, (75923/200000)⟩, ⟨267, true, (81029/500000)⟩, ⟨246, true, (241027/1000000)⟩, ⟨157, true, (62723/200000)⟩, ⟨578, true, (4369/40000)⟩, ⟨279, false, (540499/1000000)⟩, ⟨28, true, (337283/1000000)⟩, ⟨679, true, (27543/250000)⟩, ⟨256, true, (172653/1000000)⟩, ⟨257, true, (25087/200000)⟩, ⟨168, true, (178127/1000000)⟩, ⟨146, true, (172629/1000000)⟩, ⟨46, true, (20619/200000)⟩, ⟨369, true, (72323/500000)⟩, ⟨68, true, (153023/1000000)⟩, ⟨58, true, (2307/8000)⟩, ⟨189, true, (109793/1000000)⟩, ⟨129, true, (50387/500000)⟩, ⟨29, true, (11577/100000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 35, 37, 38, 39, 40, 42, 43, 45, 48, 49, 54, 55, 57, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [52, 14], ⟨128, true, (356519/500000)⟩⟩, ⟨.polynomial 54, [15, 23], ⟨289, true, (73021/100000)⟩⟩, ⟨.polynomial 83, [29, 8, 28], ⟨14, true, (25459/62500)⟩⟩, ⟨.polynomial 0, [80, 9, 14], ⟨15, true, (378289/1000000)⟩⟩, ⟨.polynomial 57, [10, 17, 56], ⟨17, true, (163863/500000)⟩⟩, ⟨.polynomial 58, [11, 34, 30], ⟨18, true, (46277/100000)⟩⟩, ⟨.polynomial 59, [11, 10, 69], ⟨123, true, (201271/500000)⟩⟩, ⟨.polynomial 60, [12, 75, 35], ⟨239, true, (428327/1000000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (428327/1000000)⟩, ⟨123, true, (201271/500000)⟩, ⟨18, true, (46277/100000)⟩, ⟨17, true, (163863/500000)⟩, ⟨15, true, (378289/1000000)⟩, ⟨14, true, (25459/62500)⟩, ⟨289, true, (73021/100000)⟩, ⟨128, true, (356519/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [25, 76, 17], ⟨249, true, (13407/25000)⟩⟩, ⟨.polynomial 62, [33, 76, 28], ⟨258, true, (16383/50000)⟩⟩, ⟨.polynomial 63, [33, 78, 17], ⟨259, true, (224443/500000)⟩⟩, ⟨.polynomial 64, [15, 27, 63], ⟨127, true, (373919/1000000)⟩⟩, ⟨.polynomial 1, [50, 0, 79], ⟨178, false, (372411/1000000)⟩⟩, ⟨.polynomial 66, [74, 73, 27], ⟨368, true, (74797/250000)⟩⟩, ⟨.polynomial 67, [35, 3, 47, 4, 51], ⟨25, true, (216013/1000000)⟩⟩, ⟨.polynomial 3, [96, 13, 36, 47, 53], ⟨29, true, (24281/200000)⟩⟩]
def state22 : List Endpoint := [⟨29, true, (24281/200000)⟩, ⟨25, true, (216013/1000000)⟩, ⟨368, true, (74797/250000)⟩, ⟨178, false, (372411/1000000)⟩, ⟨127, true, (373919/1000000)⟩, ⟨259, true, (224443/500000)⟩, ⟨258, true, (16383/50000)⟩, ⟨249, true, (13407/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 4, [15, 84, 48, 31, 53], ⟨126, true, (59651/500000)⟩⟩, ⟨.polynomial 8, [98, 48, 93, 16, 63], ⟨129, true, (50813/500000)⟩⟩, ⟨.polynomial 68, [14, 81, 24, 82, 67], ⟨156, true, (19867/125000)⟩⟩, ⟨.polynomial 12, [18, 72, 1, 73, 60], ⟨189, true, (55257/500000)⟩⟩, ⟨.polynomial 69, [3, 6, 35, 83, 23], ⟨236, true, (52327/250000)⟩⟩, ⟨.polynomial 84, [36, 72, 89, 46, 23], ⟨126, true, (128429/1000000)⟩⟩, ⟨.polynomial 14, [17, 89, 97, 10, 9], ⟨27, true, (175217/1000000)⟩⟩, ⟨.polynomial 70, [53, 90, 98, 13, 73], ⟨578, true, (2769/25000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (2769/25000)⟩, ⟨27, true, (175217/1000000)⟩, ⟨126, true, (128429/1000000)⟩, ⟨236, true, (52327/250000)⟩, ⟨189, true, (55257/500000)⟩, ⟨156, true, (19867/125000)⟩, ⟨129, true, (50813/500000)⟩, ⟨126, true, (59651/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [18, 91, 99, 23, 74], ⟨178, true, (42281/200000)⟩⟩, ⟨.polynomial 16, [94, 79, 24, 83, 65], ⟨148, true, (163339/1000000)⟩⟩, ⟨.polynomial 17, [95, 26, 24, 84, 66], ⟨489, true, (128909/1000000)⟩⟩, ⟨.polynomial 19, [16, 0, 25, 84, 69], ⟨589, true, (143497/1000000)⟩⟩, ⟨.polynomial 22, [2, 13, 27, 106, 97, 24, 71], ⟨58, true, (302441/1000000)⟩⟩, ⟨.polynomial 25, [83, 109, 28, 106, 19, 35, 70], ⟨68, true, (20017/125000)⟩⟩, ⟨.polynomial 72, [94, 45, 11, 103, 93, 20, 68], ⟨356, true, (293477/1000000)⟩⟩, ⟨.polynomial 29, [110, 99, 0, 15, 108, 23, 70], ⟨36, true, (165637/1000000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (165637/1000000)⟩, ⟨356, true, (293477/1000000)⟩, ⟨68, true, (20017/125000)⟩, ⟨58, true, (302441/1000000)⟩, ⟨589, true, (143497/1000000)⟩, ⟨489, true, (128909/1000000)⟩, ⟨148, true, (163339/1000000)⟩, ⟨178, true, (42281/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨36, true, (165637/1000000)⟩, ⟨68, true, (20017/125000)⟩, ⟨58, true, (302441/1000000)⟩, ⟨589, true, (143497/1000000)⟩, ⟨489, true, (128909/1000000)⟩, ⟨178, true, (42281/200000)⟩, ⟨578, true, (2769/25000)⟩, ⟨27, true, (175217/1000000)⟩, ⟨126, true, (128429/1000000)⟩, ⟨236, true, (52327/250000)⟩, ⟨189, true, (55257/500000)⟩, ⟨129, true, (50813/500000)⟩, ⟨29, true, (24281/200000)⟩, ⟨178, false, (372411/1000000)⟩, ⟨259, true, (224443/500000)⟩, ⟨249, true, (13407/25000)⟩, ⟨123, true, (201271/500000)⟩, ⟨18, true, (46277/100000)⟩, ⟨14, true, (25459/62500)⟩, ⟨289, true, (73021/100000)⟩, ⟨128, true, (356519/500000)⟩, ⟨179, true, (10397/100000)⟩, ⟨16, true, (6581/50000)⟩, ⟨569, true, (183233/1000000)⟩, ⟨568, true, (11831/62500)⟩, ⟨469, true, (202253/1000000)⟩, ⟨456, true, (65877/500000)⟩, ⟨567, true, (15729/100000)⟩, ⟨678, true, (28297/250000)⟩, ⟨268, true, (75923/200000)⟩, ⟨267, true, (81029/500000)⟩, ⟨157, true, (62723/200000)⟩, ⟨279, false, (540499/1000000)⟩, ⟨28, true, (337283/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 19, 21, 23, 25, 26, 29, 30, 31, 33, 38, 39, 40, 41, 42, 44, 46, 47, 48, 50, 52, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 74, [77, 67, 26, 12, 76, 15, 39], ⟨46, true, (109001/1000000)⟩⟩, ⟨.polynomial 85, [52, 15, 28, 12, 32, 68, 33], ⟨156, true, (40193/250000)⟩⟩, ⟨.polynomial 77, [53, 21, 30, 13, 7, 69, 34], ⟨168, true, (183299/1000000)⟩⟩, ⟨.polynomial 78, [74, 64, 37, 19, 72, 66, 39], ⟨257, true, (130711/1000000)⟩⟩, ⟨.polynomial 79, [82, 28, 24, 80, 37, 2, 50], ⟨256, true, (183459/1000000)⟩⟩, ⟨.polynomial 80, [34, 26, 24, 56, 72, 10, 40], ⟨689, true, (243933/1000000)⟩⟩, ⟨.polynomial 81, [84, 0, 23, 73, 39, 56, 44], ⟨69, true, (28919/250000)⟩⟩, ⟨.polynomial 86, [77, 81, 25, 73, 85, 61, 20], ⟨24, true, (52387/200000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (52387/200000)⟩, ⟨69, true, (28919/250000)⟩, ⟨689, true, (243933/1000000)⟩, ⟨256, true, (183459/1000000)⟩, ⟨257, true, (130711/1000000)⟩, ⟨168, true, (183299/1000000)⟩, ⟨156, true, (40193/250000)⟩, ⟨46, true, (109001/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 87, [86, 36, 16, 82, 30, 74, 21], ⟨26, true, (46603/500000)⟩⟩, ⟨.polynomial 40, [16, 83, 75], ⟨28, true, (361217/1000000)⟩⟩, ⟨.polynomial 42, [9, 3, 35], ⟨49, true, (42693/100000)⟩⟩, ⟨.polynomial 43, [87, 4, 34], ⟨59, true, (391909/1000000)⟩⟩, ⟨.polynomial 44, [34, 13, 9], ⟨18, true, (95011/200000)⟩⟩, ⟨.polynomial 45, [14, 6, 7], ⟨89, true, (103949/200000)⟩⟩, ⟨.polynomial 88, [23, 22, 76], ⟨123, true, (430737/1000000)⟩⟩, ⟨.polynomial 48, [10, 23, 13], ⟨125, true, (23633/50000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (23633/50000)⟩, ⟨123, true, (430737/1000000)⟩, ⟨89, true, (103949/200000)⟩, ⟨18, true, (95011/200000)⟩, ⟨59, true, (391909/1000000)⟩, ⟨49, true, (42693/100000)⟩, ⟨28, true, (361217/1000000)⟩, ⟨26, true, (46603/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [11, 83, 39], ⟨259, true, (114923/250000)⟩⟩, ⟨.polynomial 50, [13, 83, 23], ⟨258, true, (334471/1000000)⟩⟩, ⟨.polynomial 51, [26, 48, 69], ⟨127, true, (383487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [68, 85, 93, 26, 31, 56], ⟨279, false, (269743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [69, 86, 94, 27, 9, 35, 24], ⟨479, true, (51147/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [70, 87, 95, 28, 23, 3], ⟨578, true, (57257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [71, 88, 96, 29, 10, 5, 25], ⟨579, true, (245011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [72, 89, 97, 30, 10, 43], ⟨178, true, (106807/500000)⟩⟩]
def state27 : List Endpoint := [⟨178, true, (106807/500000)⟩, ⟨579, true, (245011/1000000)⟩, ⟨578, true, (57257/500000)⟩, ⟨479, true, (51147/200000)⟩, ⟨279, false, (269743/500000)⟩, ⟨127, true, (383487/1000000)⟩, ⟨258, true, (334471/1000000)⟩, ⟨259, true, (114923/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [73, 90, 98, 31, 10, 43], ⟨789, true, (224737/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [73, 23, 47, 101, 32, 21, 6], ⟨267, true, (177171/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [73, 49, 19, 102, 18, 97, 41], ⟨246, true, (24927/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [74, 50, 20, 103, 17, 9, 46], ⟨268, true, (19883/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [75, 51, 21, 104, 102, 6, 3], ⟨678, true, (115333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [74, 93, 98, 102, 20, 29, 28], ⟨67, true, (52819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [74, 92, 38, 39, 100, 95], ⟨146, true, (22653/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [75, 93, 39, 40, 15, 94], ⟨156, true, (169673/1000000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (169673/1000000)⟩, ⟨146, true, (22653/125000)⟩, ⟨67, true, (52819/500000)⟩, ⟨678, true, (115333/1000000)⟩, ⟨268, true, (19883/50000)⟩, ⟨246, true, (24927/100000)⟩, ⟨267, true, (177171/1000000)⟩, ⟨789, true, (224737/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨156, true, (169673/1000000)⟩, ⟨146, true, (22653/125000)⟩, ⟨67, true, (52819/500000)⟩, ⟨678, true, (115333/1000000)⟩, ⟨268, true, (19883/50000)⟩, ⟨246, true, (24927/100000)⟩, ⟨267, true, (177171/1000000)⟩, ⟨789, true, (224737/1000000)⟩, ⟨178, true, (106807/500000)⟩, ⟨579, true, (245011/1000000)⟩, ⟨578, true, (57257/500000)⟩, ⟨479, true, (51147/200000)⟩, ⟨279, false, (269743/500000)⟩, ⟨127, true, (383487/1000000)⟩, ⟨258, true, (334471/1000000)⟩, ⟨259, true, (114923/250000)⟩, ⟨123, true, (430737/1000000)⟩, ⟨18, true, (95011/200000)⟩, ⟨28, true, (361217/1000000)⟩, ⟨256, true, (183459/1000000)⟩, ⟨257, true, (130711/1000000)⟩, ⟨168, true, (183299/1000000)⟩, ⟨46, true, (109001/1000000)⟩, ⟨68, true, (20017/125000)⟩, ⟨58, true, (302441/1000000)⟩, ⟨126, true, (128429/1000000)⟩, ⟨189, true, (55257/500000)⟩, ⟨129, true, (50813/500000)⟩, ⟨249, true, (13407/25000)⟩, ⟨289, true, (73021/100000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 27, 28, 29, 31, 33, 34, 40, 42, 43, 47, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [31, 47, 6, 25, 65, 54, 30], ⟨456, true, (26359/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [32, 48, 7, 26, 29, 52, 12], ⟨469, true, (212289/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [33, 49, 8, 27, 16, 51, 12], ⟨568, true, (99277/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [34, 50, 9, 28, 18, 51, 12], ⟨569, true, (195967/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [35, 51, 10, 29, 33, 30, 11], ⟨689, true, (249343/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [39, 26, 9, 30, 21, 71], ⟨236, true, (109153/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [40, 27, 10, 31, 40], ⟨168, false, (313241/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [41, 15, 68, 20, 78, 25], ⟨27, true, (175343/1000000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (175343/1000000)⟩, ⟨168, false, (313241/1000000)⟩, ⟨236, true, (109153/500000)⟩, ⟨689, true, (249343/1000000)⟩, ⟨569, true, (195967/1000000)⟩, ⟨568, true, (99277/500000)⟩, ⟨469, true, (212289/1000000)⟩, ⟨456, true, (26359/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [41, 3, 70, 12, 79, 25, 76], ⟨16, true, (133537/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [42, 4, 71, 13, 42], ⟨689, false, (77167/200000)⟩⟩, ⟨.polynomial 52, [25, 43], ⟨589, true, (147473/1000000)⟩⟩, ⟨.polynomial 53, [58, 14], ⟨128, true, (715183/1000000)⟩⟩, ⟨.polynomial 55, [4, 79, 73], ⟨28, true, (361343/1000000)⟩⟩, ⟨.polynomial 83, [35, 4, 14], ⟨14, true, (211881/500000)⟩⟩, ⟨.polynomial 0, [83, 5, 14], ⟨15, true, (39621/100000)⟩⟩, ⟨.polynomial 57, [6, 17, 62], ⟨17, true, (13287/40000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (13287/40000)⟩, ⟨15, true, (39621/100000)⟩, ⟨14, true, (211881/500000)⟩, ⟨28, true, (361343/1000000)⟩, ⟨128, true, (715183/1000000)⟩, ⟨589, true, (147473/1000000)⟩, ⟨689, false, (77167/200000)⟩, ⟨16, true, (133537/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [7, 39, 37], ⟨18, true, (119243/250000)⟩⟩, ⟨.polynomial 59, [11, 42, 75], ⟨123, true, (87947/200000)⟩⟩, ⟨.polynomial 89, [23, 43, 19], ⟨124, true, (558923/1000000)⟩⟩, ⟨.polynomial 61, [24, 81, 17], ⟨249, true, (554559/1000000)⟩⟩, ⟨.polynomial 90, [39, 45, 20], ⟨125, true, (481561/1000000)⟩⟩, ⟨.polynomial 62, [41, 82, 31], ⟨258, true, (13529/40000)⟩⟩, ⟨.polynomial 63, [41, 84, 18], ⟨259, true, (236213/500000)⟩⟩, ⟨.polynomial 64, [48, 29, 70], ⟨127, true, (1993/5000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (1993/5000)⟩, ⟨259, true, (236213/500000)⟩, ⟨258, true, (13529/40000)⟩, ⟨125, true, (481561/1000000)⟩, ⟨249, true, (554559/1000000)⟩, ⟨124, true, (558923/1000000)⟩, ⟨123, true, (87947/200000)⟩, ⟨18, true, (119243/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [58, 0, 85], ⟨178, false, (34773/100000)⟩⟩, ⟨.polynomial 91, [29, 87, 20], ⟨289, true, (740003/1000000)⟩⟩, ⟨.polynomial 92, [83, 81, 34], ⟨138, true, (199807/500000)⟩⟩, ⟨.polynomial 66, [83, 82, 30], ⟨368, true, (301333/1000000)⟩⟩, ⟨.polynomial 93, [99, 6, 15, 7, 62], ⟨25, true, (122397/500000)⟩⟩, ⟨.polynomial 94, [100, 33, 16, 54, 63], ⟨26, true, (12419/125000)⟩⟩, ⟨.polynomial 3, [101, 4, 17, 57, 64], ⟨29, true, (25149/200000)⟩⟩, ⟨.polynomial 8, [102, 57, 99, 19, 73], ⟨129, true, (5099/50000)⟩⟩]
def state32 : List Endpoint := [⟨129, true, (5099/50000)⟩, ⟨29, true, (25149/200000)⟩, ⟨26, true, (12419/125000)⟩, ⟨25, true, (122397/500000)⟩, ⟨368, true, (301333/1000000)⟩, ⟨138, true, (199807/500000)⟩, ⟨289, true, (740003/1000000)⟩, ⟨178, false, (34773/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [11, 90, 57, 91, 72], ⟨156, true, (170927/1000000)⟩⟩, ⟨.polynomial 12, [21, 81, 1, 82, 70], ⟨189, true, (110861/1000000)⟩⟩, ⟨.polynomial 95, [92, 0, 7, 80, 27], ⟨139, true, (151557/1000000)⟩⟩, ⟨.polynomial 96, [26, 7, 58, 93, 28], ⟨36, true, (44001/250000)⟩⟩, ⟨.polynomial 69, [61, 8, 40, 94, 29], ⟨236, true, (24161/100000)⟩⟩, ⟨.polynomial 84, [41, 83, 99, 58, 27], ⟨126, true, (140031/1000000)⟩⟩, ⟨.polynomial 14, [22, 99, 105, 14, 13], ⟨27, true, (48861/250000)⟩⟩, ⟨.polynomial 70, [63, 100, 106, 17, 84], ⟨578, true, (115189/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (115189/1000000)⟩, ⟨27, true, (48861/250000)⟩, ⟨126, true, (140031/1000000)⟩, ⟨236, true, (24161/100000)⟩, ⟨36, true, (44001/250000)⟩, ⟨139, true, (151557/1000000)⟩, ⟨189, true, (110861/1000000)⟩, ⟨156, true, (170927/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨578, true, (115189/1000000)⟩, ⟨27, true, (48861/250000)⟩, ⟨126, true, (140031/1000000)⟩, ⟨236, true, (24161/100000)⟩, ⟨36, true, (44001/250000)⟩, ⟨139, true, (151557/1000000)⟩, ⟨156, true, (170927/1000000)⟩, ⟨129, true, (5099/50000)⟩, ⟨29, true, (25149/200000)⟩, ⟨26, true, (12419/125000)⟩, ⟨25, true, (122397/500000)⟩, ⟨138, true, (199807/500000)⟩, ⟨289, true, (740003/1000000)⟩, ⟨178, false, (34773/100000)⟩, ⟨259, true, (236213/500000)⟩, ⟨258, true, (13529/40000)⟩, ⟨249, true, (554559/1000000)⟩, ⟨124, true, (558923/1000000)⟩, ⟨123, true, (87947/200000)⟩, ⟨18, true, (119243/250000)⟩, ⟨15, true, (39621/100000)⟩, ⟨14, true, (211881/500000)⟩, ⟨28, true, (361343/1000000)⟩, ⟨128, true, (715183/1000000)⟩, ⟨589, true, (147473/1000000)⟩, ⟨16, true, (133537/1000000)⟩, ⟨168, false, (313241/1000000)⟩, ⟨569, true, (195967/1000000)⟩, ⟨568, true, (99277/500000)⟩, ⟨469, true, (212289/1000000)⟩, ⟨456, true, (26359/200000)⟩, ⟨678, true, (115333/1000000)⟩, ⟨268, true, (19883/50000)⟩, ⟨267, true, (177171/1000000)⟩, ⟨579, true, (245011/1000000)⟩, ⟨279, false, (269743/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33, 36, 37, 38, 39, 43, 44, 46, 49, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 15, [19, 67, 73, 23, 51], ⟨178, true, (26793/125000)⟩⟩, ⟨.polynomial 16, [70, 56, 24, 60, 43], ⟨148, true, (8179/50000)⟩⟩, ⟨.polynomial 17, [71, 26, 14, 61, 44], ⟨489, true, (33269/250000)⟩⟩, ⟨.polynomial 19, [17, 0, 15, 61, 47], ⟨589, true, (37561/250000)⟩⟩, ⟨.polynomial 97, [11, 0, 16, 58, 45], ⟨189, true, (1746/15625)⟩⟩, ⟨.polynomial 22, [3, 15, 28, 81, 74, 25, 50], ⟨58, true, (314003/1000000)⟩⟩, ⟨.polynomial 25, [61, 15, 29, 81, 21, 31, 49], ⟨68, true, (164737/1000000)⟩⟩, ⟨.polynomial 74, [83, 75, 37, 15, 82, 23, 48], ⟨46, true, (4481/40000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (4481/40000)⟩, ⟨68, true, (164737/1000000)⟩, ⟨58, true, (314003/1000000)⟩, ⟨189, true, (1746/15625)⟩, ⟨589, true, (37561/250000)⟩, ⟨489, true, (33269/250000)⟩, ⟨148, true, (8179/50000)⟩, ⟨178, true, (26793/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 77, [61, 20, 39, 15, 7, 76, 43], ⟨168, true, (186317/1000000)⟩⟩, ⟨.polynomial 78, [80, 72, 45, 27, 79, 74, 47], ⟨257, true, (33973/250000)⟩⟩, ⟨.polynomial 35, [42, 15, 22, 74, 78, 21, 56], ⟨689, true, (251901/1000000)⟩⟩, ⟨.polynomial 79, [88, 39, 34, 86, 33, 17, 59], ⟨256, true, (97439/500000)⟩⟩, ⟨.polynomial 98, [73, 14, 79, 76, 84, 65, 38], ⟨237, true, (96797/1000000)⟩⟩, ⟨.polynomial 38, [8, 46, 25, 66, 20, 44, 53], ⟨679, true, (23919/200000)⟩⟩, ⟨.polynomial 81, [91, 3, 33, 82, 36, 66, 54], ⟨69, true, (60399/500000)⟩⟩, ⟨.polynomial 86, [32, 88, 36, 82, 92, 71, 28], ⟨24, true, (28769/100000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (28769/100000)⟩, ⟨69, true, (60399/500000)⟩, ⟨679, true, (23919/200000)⟩, ⟨237, true, (96797/1000000)⟩, ⟨256, true, (97439/500000)⟩, ⟨689, true, (251901/1000000)⟩, ⟨257, true, (33973/250000)⟩, ⟨168, true, (186317/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 87, [93, 47, 18, 89, 41, 83, 29], ⟨26, true, (104011/1000000)⟩⟩, ⟨.polynomial 40, [18, 90, 84], ⟨28, true, (95361/250000)⟩⟩, ⟨.polynomial 42, [10, 3, 47], ⟨49, true, (55639/125000)⟩⟩, ⟨.polynomial 43, [94, 4, 46], ⟨59, true, (81953/200000)⟩⟩, ⟨.polynomial 44, [45, 13, 11], ⟨18, true, (484591/1000000)⟩⟩, ⟨.polynomial 45, [14, 6, 10], ⟨89, true, (134359/250000)⟩⟩, ⟨.polynomial 88, [25, 24, 86], ⟨123, true, (474641/1000000)⟩⟩, ⟨.polynomial 48, [11, 25, 29], ⟨125, true, (126459/250000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (126459/250000)⟩, ⟨123, true, (474641/1000000)⟩, ⟨89, true, (134359/250000)⟩, ⟨18, true, (484591/1000000)⟩, ⟨59, true, (81953/200000)⟩, ⟨49, true, (55639/125000)⟩, ⟨28, true, (95361/250000)⟩, ⟨26, true, (104011/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [12, 92, 51], ⟨259, true, (96769/200000)⟩⟩, ⟨.polynomial 50, [15, 92, 25], ⟨258, true, (344081/1000000)⟩⟩, ⟨.polynomial 51, [28, 59, 79], ⟨127, true, (205101/500000)⟩⟩, ⟨.polynomial 99, [29, 59, 18], ⟨128, true, (90501/125000)⟩⟩, ⟨.polynomial 100, [61, 96, 14], ⟨279, true, (194883/500000)⟩⟩, ⟨.polynomial 101, [61, 97, 18], ⟨289, true, (742561/1000000)⟩⟩, ⟨.polynomial 102, [97, 1, 69], ⟨789, false, (393729/1000000)⟩⟩, ⟨.polynomial 103, [65, 0], ⟨589, true, (150711/1000000)⟩⟩]
def state37 : List Endpoint := [⟨589, true, (150711/1000000)⟩, ⟨789, false, (393729/1000000)⟩, ⟨289, true, (742561/1000000)⟩, ⟨279, true, (194883/500000)⟩, ⟨128, true, (90501/125000)⟩, ⟨127, true, (205101/500000)⟩, ⟨258, true, (344081/1000000)⟩, ⟨259, true, (96769/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨589, true, (150711/1000000)⟩, ⟨289, true, (742561/1000000)⟩, ⟨128, true, (90501/125000)⟩, ⟨127, true, (205101/500000)⟩, ⟨258, true, (344081/1000000)⟩, ⟨259, true, (96769/200000)⟩, ⟨125, true, (126459/250000)⟩, ⟨123, true, (474641/1000000)⟩, ⟨89, true, (134359/250000)⟩, ⟨18, true, (484591/1000000)⟩, ⟨59, true, (81953/200000)⟩, ⟨49, true, (55639/125000)⟩, ⟨28, true, (95361/250000)⟩, ⟨26, true, (104011/1000000)⟩, ⟨24, true, (28769/100000)⟩, ⟨69, true, (60399/500000)⟩, ⟨237, true, (96797/1000000)⟩, ⟨256, true, (97439/500000)⟩, ⟨257, true, (33973/250000)⟩, ⟨46, true, (4481/40000)⟩, ⟨68, true, (164737/1000000)⟩, ⟨58, true, (314003/1000000)⟩, ⟨189, true, (1746/15625)⟩, ⟨489, true, (33269/250000)⟩, ⟨27, true, (48861/250000)⟩, ⟨126, true, (140031/1000000)⟩, ⟨236, true, (24161/100000)⟩, ⟨36, true, (44001/250000)⟩, ⟨156, true, (170927/1000000)⟩, ⟨129, true, (5099/50000)⟩, ⟨29, true, (25149/200000)⟩, ⟨249, true, (554559/1000000)⟩, ⟨16, true, (133537/1000000)⟩, ⟨569, true, (195967/1000000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 26, 27, 29, 33, 34, 35, 36, 38, 39, 40, 48, 57, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [49, 64, 70, 24, 30, 37], ⟨279, false, (269353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [50, 65, 71, 25, 12, 32, 24], ⟨479, true, (264959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [51, 66, 72, 26, 23, 6], ⟨578, true, (1479/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [52, 67, 73, 27, 13, 8, 3], ⟨579, true, (8037/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [53, 68, 74, 28, 13, 6], ⟨178, true, (217301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [54, 69, 75, 29, 13, 6], ⟨789, true, (115069/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [54, 34, 38, 78, 30, 24, 9], ⟨267, true, (11873/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [54, 40, 22, 79, 21, 75, 38], ⟨246, true, (65299/250000)⟩⟩]
def state38 : List Endpoint := [⟨246, true, (65299/250000)⟩, ⟨267, true, (11873/62500)⟩, ⟨789, true, (115069/500000)⟩, ⟨178, true, (217301/1000000)⟩, ⟨579, true, (8037/31250)⟩, ⟨578, true, (1479/12500)⟩, ⟨479, true, (264959/1000000)⟩, ⟨279, false, (269353/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [55, 41, 23, 80, 20, 12, 9], ⟨268, true, (16453/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [56, 42, 24, 81, 79, 6, 3], ⟨678, true, (58479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [55, 73, 77, 26, 23, 37, 29], ⟨67, true, (11533/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [55, 72, 36, 37, 17, 73], ⟨156, true, (183659/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [47, 63, 5, 37, 80, 69, 46], ⟨456, true, (131829/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [48, 64, 6, 38, 44, 67, 11], ⟨469, true, (110829/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [49, 65, 7, 39, 18, 67, 11], ⟨568, true, (205241/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [50, 66, 8, 40, 20, 67, 11], ⟨569, true, (10347/50000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (10347/50000)⟩, ⟨568, true, (205241/1000000)⟩, ⟨469, true, (110829/500000)⟩, ⟨456, true, (131829/1000000)⟩, ⟨156, true, (183659/1000000)⟩, ⟨67, true, (11533/100000)⟩, ⟨678, true, (58479/500000)⟩, ⟨268, true, (16453/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [51, 67, 9, 41, 18, 11], ⟨168, true, (46929/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [52, 68, 10, 42, 18, 39, 11], ⟨689, true, (10249/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [56, 1, 9, 43, 25, 87], ⟨236, true, (6203/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [57, 2, 10, 44, 57], ⟨168, false, (143987/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [58, 15, 84, 23, 94, 32], ⟨27, true, (98363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 3, 86, 12, 95, 30, 92], ⟨16, true, (134549/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [59, 4, 87, 13, 59], ⟨689, false, (37217/100000)⟩⟩, ⟨.polynomial 52, [28, 60], ⟨589, true, (155221/1000000)⟩⟩]
def state40 : List Endpoint := [⟨589, true, (155221/1000000)⟩, ⟨689, false, (37217/100000)⟩, ⟨16, true, (134549/1000000)⟩, ⟨27, true, (98363/500000)⟩, ⟨168, false, (143987/500000)⟩, ⟨236, true, (6203/25000)⟩, ⟨689, true, (10249/40000)⟩, ⟨168, true, (46929/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [3, 94, 88], ⟨28, true, (191363/500000)⟩⟩, ⟨.polynomial 0, [97, 3, 13], ⟨15, true, (51401/125000)⟩⟩, ⟨.polynomial 57, [4, 15, 77], ⟨17, true, (342879/1000000)⟩⟩, ⟨.polynomial 58, [5, 47, 10], ⟨18, true, (243501/500000)⟩⟩, ⟨.polynomial 59, [9, 53, 89], ⟨123, true, (481151/1000000)⟩⟩, ⟨.polynomial 61, [21, 94, 15], ⟨249, true, (287927/500000)⟩⟩, ⟨.polynomial 90, [47, 55, 18], ⟨125, true, (64821/125000)⟩⟩, ⟨.polynomial 62, [49, 95, 28], ⟨258, true, (86803/250000)⟩⟩]
def state41 : List Endpoint := [⟨258, true, (86803/250000)⟩, ⟨125, true, (64821/125000)⟩, ⟨249, true, (287927/500000)⟩, ⟨123, true, (481151/1000000)⟩, ⟨18, true, (243501/500000)⟩, ⟨17, true, (342879/1000000)⟩, ⟨15, true, (51401/125000)⟩, ⟨28, true, (191363/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨258, true, (86803/250000)⟩, ⟨125, true, (64821/125000)⟩, ⟨249, true, (287927/500000)⟩, ⟨123, true, (481151/1000000)⟩, ⟨18, true, (243501/500000)⟩, ⟨17, true, (342879/1000000)⟩, ⟨15, true, (51401/125000)⟩, ⟨28, true, (191363/500000)⟩, ⟨589, true, (155221/1000000)⟩, ⟨689, false, (37217/100000)⟩, ⟨16, true, (134549/1000000)⟩, ⟨168, false, (143987/500000)⟩, ⟨689, true, (10249/40000)⟩, ⟨168, true, (46929/250000)⟩, ⟨569, true, (10347/50000)⟩, ⟨568, true, (205241/1000000)⟩, ⟨456, true, (131829/1000000)⟩, ⟨678, true, (58479/500000)⟩, ⟨268, true, (16453/40000)⟩, ⟨267, true, (11873/62500)⟩, ⟨178, true, (217301/1000000)⟩, ⟨579, true, (8037/31250)⟩, ⟨279, false, (269353/500000)⟩, ⟨69, true, (60399/500000)⟩, ⟨256, true, (97439/500000)⟩, ⟨68, true, (164737/1000000)⟩, ⟨58, true, (314003/1000000)⟩, ⟨189, true, (1746/15625)⟩, ⟨126, true, (140031/1000000)⟩, ⟨129, true, (5099/50000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 22, 23, 25, 27, 28, 31, 47, 49, 52, 53, 54, 57, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 63, [24, 59, 14], ⟨259, true, (247409/500000)⟩⟩, ⟨.polynomial 64, [29, 20, 48], ⟨127, true, (422999/1000000)⟩⟩, ⟨.polynomial 104, [30, 20, 15], ⟨128, true, (11548/15625)⟩⟩, ⟨.polynomial 1, [37, 1, 61], ⟨178, false, (323331/1000000)⟩⟩, ⟨.polynomial 91, [22, 63, 16], ⟨289, true, (15211/20000)⟩⟩, ⟨.polynomial 92, [59, 57, 25], ⟨138, true, (403301/1000000)⟩⟩, ⟨.polynomial 66, [59, 58, 23], ⟨368, true, (151479/500000)⟩⟩, ⟨.polynomial 93, [75, 7, 14, 8, 41], ⟨25, true, (274933/1000000)⟩⟩]
def state42 : List Endpoint := [⟨25, true, (274933/1000000)⟩, ⟨368, true, (151479/500000)⟩, ⟨138, true, (403301/1000000)⟩, ⟨289, true, (15211/20000)⟩, ⟨178, false, (323331/1000000)⟩, ⟨128, true, (11548/15625)⟩, ⟨127, true, (422999/1000000)⟩, ⟨259, true, (247409/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 94, [76, 26, 15, 36, 42], ⟨26, true, (27357/250000)⟩⟩, ⟨.polynomial 3, [77, 4, 16, 38, 43], ⟨29, true, (32693/250000)⟩⟩, ⟨.polynomial 8, [78, 37, 75, 7, 52], ⟨129, true, (52541/500000)⟩⟩, ⟨.polynomial 10, [12, 66, 39, 67, 51], ⟨156, true, (185453/1000000)⟩⟩, ⟨.polynomial 12, [9, 60, 1, 61, 49], ⟨189, true, (57237/500000)⟩⟩, ⟨.polynomial 105, [41, 33, 10, 60, 44], ⟨168, true, (95203/500000)⟩⟩, ⟨.polynomial 95, [69, 1, 8, 60, 25], ⟨139, true, (167213/1000000)⟩⟩, ⟨.polynomial 96, [25, 8, 40, 70, 26], ⟨36, true, (194751/1000000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (194751/1000000)⟩, ⟨139, true, (167213/1000000)⟩, ⟨168, true, (95203/500000)⟩, ⟨189, true, (57237/500000)⟩, ⟨156, true, (185453/1000000)⟩, ⟨129, true, (52541/500000)⟩, ⟨29, true, (32693/250000)⟩, ⟨26, true, (27357/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [44, 9, 34, 71, 27], ⟨236, true, (35019/125000)⟩⟩, ⟨.polynomial 84, [35, 63, 76, 3, 26], ⟨126, true, (37591/250000)⟩⟩, ⟨.polynomial 14, [23, 76, 82, 16, 14], ⟨27, true, (22029/100000)⟩⟩, ⟨.polynomial 70, [45, 77, 83, 19, 64], ⟨578, true, (118883/1000000)⟩⟩, ⟨.polynomial 15, [24, 78, 84, 17, 65], ⟨178, true, (220443/1000000)⟩⟩, ⟨.polynomial 16, [81, 70, 18, 72, 57], ⟨148, true, (166269/1000000)⟩⟩, ⟨.polynomial 17, [82, 30, 17, 73, 58], ⟨489, true, (27601/200000)⟩⟩, ⟨.polynomial 19, [22, 0, 18, 73, 61], ⟨589, true, (158607/1000000)⟩⟩]
def state44 : List Endpoint := [⟨589, true, (158607/1000000)⟩, ⟨489, true, (27601/200000)⟩, ⟨148, true, (166269/1000000)⟩, ⟨178, true, (220443/1000000)⟩, ⟨578, true, (118883/1000000)⟩, ⟨27, true, (22029/100000)⟩, ⟨126, true, (37591/250000)⟩, ⟨236, true, (35019/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 97, [13, 0, 19, 72, 59], ⟨189, true, (29017/250000)⟩⟩, ⟨.polynomial 22, [3, 17, 22, 92, 85, 31, 64], ⟨58, true, (65999/200000)⟩⟩, ⟨.polynomial 106, [26, 49, 2, 17, 21, 92, 61], ⟨68, true, (43171/250000)⟩⟩, ⟨.polynomial 107, [44, 95, 91, 9, 0, 25, 61], ⟨67, true, (116647/1000000)⟩⟩, ⟨.polynomial 74, [95, 87, 44, 18, 94, 30, 63], ⟨46, true, (115541/1000000)⟩⟩, ⟨.polynomial 77, [76, 24, 46, 18, 8, 88, 51], ⟨168, true, (24021/125000)⟩⟩, ⟨.polynomial 78, [92, 84, 60, 33, 91, 86, 62], ⟨257, true, (141663/1000000)⟩⟩, ⟨.polynomial 35, [49, 16, 26, 86, 90, 25, 71], ⟨689, true, (268211/1000000)⟩⟩]
def state45 : List Endpoint := [⟨689, true, (268211/1000000)⟩, ⟨257, true, (141663/1000000)⟩, ⟨168, true, (24021/125000)⟩, ⟨46, true, (115541/1000000)⟩, ⟨67, true, (116647/1000000)⟩, ⟨68, true, (43171/250000)⟩, ⟨58, true, (65999/200000)⟩, ⟨189, true, (29017/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨689, true, (268211/1000000)⟩, ⟨257, true, (141663/1000000)⟩, ⟨168, true, (24021/125000)⟩, ⟨46, true, (115541/1000000)⟩, ⟨67, true, (116647/1000000)⟩, ⟨68, true, (43171/250000)⟩, ⟨58, true, (65999/200000)⟩, ⟨189, true, (29017/250000)⟩, ⟨489, true, (27601/200000)⟩, ⟨578, true, (118883/1000000)⟩, ⟨27, true, (22029/100000)⟩, ⟨126, true, (37591/250000)⟩, ⟨236, true, (35019/125000)⟩, ⟨36, true, (194751/1000000)⟩, ⟨156, true, (185453/1000000)⟩, ⟨129, true, (52541/500000)⟩, ⟨289, true, (15211/20000)⟩, ⟨178, false, (323331/1000000)⟩, ⟨128, true, (11548/15625)⟩, ⟨18, true, (243501/500000)⟩, ⟨28, true, (191363/500000)⟩, ⟨16, true, (134549/1000000)⟩, ⟨168, false, (143987/500000)⟩, ⟨569, true, (10347/50000)⟩, ⟨568, true, (205241/1000000)⟩, ⟨456, true, (131829/1000000)⟩, ⟨678, true, (58479/500000)⟩, ⟨268, true, (16453/40000)⟩, ⟨267, true, (11873/62500)⟩, ⟨579, true, (8037/31250)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (520793/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 20, 21, 27, 28, 29, 36, 39, 42, 43, 46, 47, 48, 49, 50, 51, 53, 62, 63, 64, 65, 66, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 79, [61, 24, 18, 60, 20, 14, 39], ⟨256, true, (210891/1000000)⟩⟩, ⟨.polynomial 108, [55, 24, 9, 0, 17, 26, 37], ⟨568, true, (213467/1000000)⟩⟩, ⟨.polynomial 98, [49, 13, 54, 51, 59, 46, 24], ⟨237, true, (108627/1000000)⟩⟩, ⟨.polynomial 38, [10, 31, 19, 47, 18, 29, 37], ⟨679, true, (125183/1000000)⟩⟩, ⟨.polynomial 81, [65, 4, 23, 57, 24, 47, 38], ⟨69, true, (63043/500000)⟩⟩, ⟨.polynomial 87, [66, 31, 16, 63, 26, 57, 22], ⟨26, true, (11559/100000)⟩⟩, ⟨.polynomial 40, [16, 64, 58], ⟨28, true, (40629/100000)⟩⟩, ⟨.polynomial 43, [67, 2, 30], ⟨59, true, (213013/500000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (213013/500000)⟩, ⟨28, true, (40629/100000)⟩, ⟨26, true, (11559/100000)⟩, ⟨69, true, (63043/500000)⟩, ⟨679, true, (125183/1000000)⟩, ⟨237, true, (108627/1000000)⟩, ⟨568, true, (213467/1000000)⟩, ⟨256, true, (210891/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 109, [29, 12, 52], ⟨17, true, (86049/250000)⟩⟩, ⟨.polynomial 44, [30, 14, 11], ⟨18, true, (499401/1000000)⟩⟩, ⟨.polynomial 45, [15, 5, 10], ⟨89, true, (566981/1000000)⟩⟩, ⟨.polynomial 88, [23, 22, 60], ⟨123, true, (130879/250000)⟩⟩, ⟨.polynomial 49, [11, 65, 35], ⟨259, true, (510831/1000000)⟩⟩, ⟨.polynomial 50, [14, 65, 22], ⟨258, true, (176773/500000)⟩⟩, ⟨.polynomial 51, [25, 42, 58], ⟨127, true, (108333/250000)⟩⟩, ⟨.polynomial 99, [26, 42, 17], ⟨128, true, (753857/1000000)⟩⟩]
def state47 : List Endpoint := [⟨128, true, (753857/1000000)⟩, ⟨127, true, (108333/250000)⟩, ⟨258, true, (176773/500000)⟩, ⟨259, true, (510831/1000000)⟩, ⟨123, true, (130879/250000)⟩, ⟨89, true, (566981/1000000)⟩, ⟨18, true, (499401/1000000)⟩, ⟨17, true, (86049/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 100, [44, 69, 12], ⟨279, true, (408151/1000000)⟩⟩, ⟨.polynomial 101, [44, 70, 17], ⟨289, true, (96567/125000)⟩⟩, ⟨.polynomial 102, [70, 1, 51], ⟨789, false, (23459/62500)⟩⟩, ⟨.polynomial 103, [48, 0], ⟨589, true, (162821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [62, 72, 78, 30, 26, 6], ⟨578, true, (61449/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [63, 73, 79, 31, 13, 8, 1], ⟨579, true, (54543/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [64, 74, 80, 32, 12, 6], ⟨178, true, (22533/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [65, 75, 81, 33, 12, 5], ⟨789, true, (6021/25000)⟩⟩]
def state48 : List Endpoint := [⟨789, true, (6021/25000)⟩, ⟨178, true, (22533/100000)⟩, ⟨579, true, (54543/200000)⟩, ⟨578, true, (61449/500000)⟩, ⟨589, true, (162821/1000000)⟩, ⟨789, false, (23459/62500)⟩, ⟨289, true, (96567/125000)⟩, ⟨279, true, (408151/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [65, 38, 45, 84, 34, 25, 9], ⟨267, true, (25607/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [65, 48, 20, 85, 18, 11, 7], ⟨268, true, (107281/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [66, 49, 21, 86, 84, 5, 2], ⟨678, true, (14943/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [65, 78, 82, 24, 21, 40, 30], ⟨67, true, (126709/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [59, 72, 3, 39, 15, 73, 6], ⟨569, true, (219501/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [60, 73, 4, 40, 13, 6], ⟨168, true, (49919/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [61, 74, 5, 41, 12, 37, 6], ⟨689, true, (6733/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [65, 1, 5, 42, 19, 88], ⟨236, true, (142159/500000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (142159/500000)⟩, ⟨689, true, (6733/25000)⟩, ⟨168, true, (49919/250000)⟩, ⟨569, true, (219501/1000000)⟩, ⟨67, true, (126709/1000000)⟩, ⟨678, true, (14943/125000)⟩, ⟨268, true, (107281/250000)⟩, ⟨267, true, (25607/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨236, true, (142159/500000)⟩, ⟨689, true, (6733/25000)⟩, ⟨168, true, (49919/250000)⟩, ⟨569, true, (219501/1000000)⟩, ⟨67, true, (126709/1000000)⟩, ⟨678, true, (14943/125000)⟩, ⟨268, true, (107281/250000)⟩, ⟨267, true, (25607/125000)⟩, ⟨178, true, (22533/100000)⟩, ⟨579, true, (54543/200000)⟩, ⟨258, true, (176773/500000)⟩, ⟨17, true, (86049/250000)⟩, ⟨28, true, (40629/100000)⟩, ⟨679, true, (125183/1000000)⟩, ⟨568, true, (213467/1000000)⟩, ⟨256, true, (210891/1000000)⟩, ⟨257, true, (141663/1000000)⟩, ⟨189, true, (29017/250000)⟩, ⟨126, true, (37591/250000)⟩, ⟨129, true, (52541/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 18, 23, 25, 28, 30, 31, 33, 39, 43, 47, 62, 64, 65, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 90, 91, 92, 93] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,1, false⟩, [23, 2, 6, 18, 23], ⟨126, false, (21053/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [24, 3, 7, 19, 24], ⟨268, false, (48929/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,9, false⟩, [25, 4, 8, 20, 21, 24], ⟨269, false, (166127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [26, 5, 9, 21, 26], ⟨168, false, (129921/500000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,1, false⟩, [2, 9, 40, 11, 3, 27], ⟨127, false, (514747/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,9, false⟩, [3, 10, 41, 12, 2, 27], ⟨279, false, (16479/31250)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [4, 11, 42, 13, 16, 20], ⟨578, true, (15869/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 20, 44, 14, 50, 18, 48], ⟨16, true, (137301/1000000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (137301/1000000)⟩, ⟨578, true, (15869/125000)⟩, ⟨279, false, (16479/31250)⟩, ⟨127, false, (514747/1000000)⟩, ⟨168, false, (129921/500000)⟩, ⟨269, false, (166127/1000000)⟩, ⟨268, false, (48929/100000)⟩, ⟨126, false, (21053/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [30, 9, 45, 14, 30], ⟨689, false, (354371/1000000)⟩⟩, ⟨.polynomial 57, [1, 13, 38], ⟨17, true, (35701/100000)⟩⟩, ⟨.polynomial 59, [10, 28, 44], ⟨123, true, (263841/500000)⟩⟩, ⟨.polynomial 62, [27, 47, 4], ⟨258, true, (72323/200000)⟩⟩, ⟨.polynomial 63, [27, 49, 15], ⟨259, true, (8178/15625)⟩⟩, ⟨.polynomial 64, [8, 31, 42], ⟨267, false, (271383/1000000)⟩⟩, ⟨.polynomial 104, [32, 20, 16], ⟨128, true, (194791/250000)⟩⟩, ⟨.polynomial 91, [21, 52, 16], ⟨289, true, (197861/250000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (197861/250000)⟩, ⟨128, true, (194791/250000)⟩, ⟨267, false, (271383/1000000)⟩, ⟨259, true, (8178/15625)⟩, ⟨258, true, (72323/200000)⟩, ⟨123, true, (263841/500000)⟩, ⟨17, true, (35701/100000)⟩, ⟨689, false, (354371/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 92, [49, 48, 24], ⟨138, true, (41133/100000)⟩⟩, ⟨.polynomial 8, [60, 34, 58, 2, 43], ⟨129, true, (13821/125000)⟩⟩, ⟨.polynomial 12, [3, 48, 0, 49, 42], ⟨189, true, (6031/50000)⟩⟩, ⟨.polynomial 95, [53, 0, 2, 47, 15], ⟨139, true, (19039/100000)⟩⟩, ⟨.polynomial 110, [38, 25, 26, 49, 16], ⟨267, true, (55691/250000)⟩⟩, ⟨.polynomial 110, [39, 26, 27, 50, 7], ⟨168, true, (213291/1000000)⟩⟩, ⟨.polynomial 84, [28, 50, 59, 0, 13], ⟨126, true, (168593/1000000)⟩⟩, ⟨.polynomial 84, [29, 51, 60, 1, 22], ⟨689, true, (283781/1000000)⟩⟩]
def state52 : List Endpoint := [⟨689, true, (283781/1000000)⟩, ⟨126, true, (168593/1000000)⟩, ⟨168, true, (213291/1000000)⟩, ⟨267, true, (55691/250000)⟩, ⟨139, true, (19039/100000)⟩, ⟨189, true, (6031/50000)⟩, ⟨129, true, (13821/125000)⟩, ⟨138, true, (41133/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 111, [53, 0, 52, 29, 20], ⟨679, true, (144353/1000000)⟩⟩, ⟨.polynomial 112, [13, 3, 31, 56, 48], ⟨568, true, (217713/1000000)⟩⟩, ⟨.polynomial 113, [14, 31, 62, 0, 24], ⟨578, true, (129731/1000000)⟩⟩, ⟨.polynomial 78, [66, 60, 47, 16, 65, 62, 48], ⟨257, true, (74073/500000)⟩⟩, ⟨.polynomial 114, [33, 17, 64, 62, 34, 61, 14], ⟨138, true, (411369/1000000)⟩⟩, ⟨.polynomial 35, [35, 9, 13, 63, 66, 0, 54], ⟨689, true, (293281/1000000)⟩⟩, ⟨.polynomial 115, [7, 39, 59, 17, 9, 60, 25], ⟨569, true, (22413/100000)⟩⟩, ⟨.polynomial 116, [67, 23, 71, 8, 43, 60, 27], ⟨27, true, (254897/1000000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (254897/1000000)⟩, ⟨569, true, (22413/100000)⟩, ⟨689, true, (293281/1000000)⟩, ⟨138, true, (411369/1000000)⟩, ⟨257, true, (74073/500000)⟩, ⟨578, true, (129731/1000000)⟩, ⟨568, true, (217713/1000000)⟩, ⟨679, true, (144353/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨27, true, (254897/1000000)⟩, ⟨569, true, (22413/100000)⟩, ⟨689, true, (293281/1000000)⟩, ⟨257, true, (74073/500000)⟩, ⟨578, true, (129731/1000000)⟩, ⟨679, true, (144353/1000000)⟩, ⟨126, true, (168593/1000000)⟩, ⟨168, true, (213291/1000000)⟩, ⟨267, true, (55691/250000)⟩, ⟨17, true, (35701/100000)⟩, ⟨127, false, (514747/1000000)⟩, ⟨678, true, (14943/125000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 4, 5, 7, 9, 10, 11, 22, 27, 37, 55, 59, 60, 68, 69, 72, 74, 75] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 117, [19, 5, 9, 16, 0, 14, 10], ⟨69, true, (68317/500000)⟩⟩, ⟨.polynomial 40, [1, 18, 16], ⟨28, true, (440897/1000000)⟩⟩, ⟨.polynomial 50, [5, 17, 6], ⟨258, true, (370877/1000000)⟩⟩, ⟨.polynomial 99, [9, 15, 10], ⟨268, false, (228723/500000)⟩⟩, ⟨.polynomial 118, [12, 19, 15], ⟨268, true, (108827/250000)⟩⟩, ⟨.polynomial 101, [0, 21, 7], ⟨289, true, (821589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [19, 7, 5, 24, 4, 3, 0], ⟨268, true, (91633/200000)⟩⟩]
def state54 : List Endpoint := [⟨268, true, (91633/200000)⟩, ⟨289, true, (821589/1000000)⟩, ⟨268, true, (108827/250000)⟩, ⟨268, false, (228723/500000)⟩, ⟨258, true, (370877/1000000)⟩, ⟨28, true, (440897/1000000)⟩, ⟨69, true, (68317/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  exact false_of_endpoints (index := areaIndex (2,6,8))
    (l := 0) (u := 3) (low := (91633/200000)) (high := (228723/500000))
    hstate54 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmpm
