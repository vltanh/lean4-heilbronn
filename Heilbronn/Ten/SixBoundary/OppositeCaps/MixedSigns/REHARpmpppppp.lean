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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppp

/-! The scalar contradiction of the HA/RE route Rpmpppppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppppp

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

def facts : List SFact := [Bracket.fact (7,9,8) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2743085192729/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((8803475957931/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((74281782819/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1783559391781/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((321228242283/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3635903483219/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4419087479447/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb21 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb17
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨168, false, (15029365859/31500500000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨389, false, (84610708431897/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (15029365859/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((15029365859/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (84610708431897/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((84610708431897/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (26152696417/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((26152696417/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (128252943/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((128252943/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26405392173/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26405392173/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (62423403/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((62423403/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010428613/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010428613/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (141943953/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((141943953/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (3343957897/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((3343957897/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (35781483568103/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-35781483568103/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22562911/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22562911/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26908104513/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26908104513/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5490071387/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5490071387/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,1,8⟩
def clause : Clause := [[(-1,[23, 128]), (-1,[12, 238]), (1,[28, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (-1,[68, 178]), (1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(1,[18, 789]), (-1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 1 6 7 8
def clause : Clause := [[(-1,[167, 28]), (-1,[678, 12]), (-1,[178, 26]), (1,[168, 27])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 1 6 7 8
def clause : Clause := [[(-1,[167, 38]), (-1,[678, 13]), (-1,[178, 36]), (1,[168, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (-1,[169, 28]), (1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 1 7 9
def clause : Clause := [[(1,[127, 89]), (-1,[179, 28]), (-1,[279, 18]), (-1,[129, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 1 7 9
def clause : Clause := [[(1,[137, 89]), (-1,[179, 38]), (-1,[379, 18]), (-1,[139, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 7 0 2 1 8
def clause : Clause := [[(-1,[12, 378]), (1,[128, 37]), (-1,[18, 237]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (1,[38, 279]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (1,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (8,3,2,0,1) false (5215327031/3937562500)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (-1,[128, 169]), (1,[129, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,2,1,6,7⟩
def clause : Clause := [[(-1,[128, 678]), (-1,[268, 178]), (1,[278, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (1,[357, 24]), (-1,[257, 34]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 9 5 1 6 8
def clause : Clause := [[(1,[156, 89]), (-1,[168, 59]), (-1,[568, 19]), (-1,[158, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (1,[569, 18]), (-1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 7 0 1 8 9
def clause : Clause := [[(-1,[18, 379]), (-1,[189, 37]), (1,[89, 137]), (-1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 8 2 4 5 7
def clause : Clause := [[(-1,[245, 678]), (-1,[457, 268]), (-1,[257, 468]), (1,[247, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [[(-1,[245, 128]), (1,[124, 258]), (-1,[248, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,2,5,6,9⟩
def clause : Clause := [[(-1,[125, 169]), (-1,[126, 159]), (1,[129, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (-1,[169, 25]), (1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 7 8 0 4 5 1
def clause : Clause := [[(-1,[45, 178]), (-1,[145, 78]), (-1,[15, 478]), (1,[14, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (-1,[457, 239]), (-1,[257, 349]), (1,[247, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 1 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_gap_clause hs 8 3 2 0 1 false (38/125) (38/125) (66/125) (1071347/31500500) (5215327031/3937562500) (by decide +kernel) (by norm_num)
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by norm_num) (by
        intro _
        have hg2 := cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])
        change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (8,0,1)) at hg2
        rw [← signed_areaVars_index (8,0,1) false hs (by decide) (by decide +kernel)] at hg2
        have hg3 := cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
                have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
                        [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
                        (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
                        (by decide +kernel) (by decide +kernel) hbox
                norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
                exact hh)
        change areaVars W (areaIndex (3,0,1)) ≤ (((41580/63001):ℚ):ℝ) at hg3
        rw [← signed_areaVars_index (3,0,1) false hs (by decide) (by decide +kernel)] at hg3
        have he : sgArea false (Bracket.eval W (8,3,1))-sgArea false (Bracket.eval W (8,3,0)) =
            sgArea false (Bracket.eval W (8,0,1))-sgArea false (Bracket.eval W (3,0,1)) := by
          norm_num [sgArea,Bracket.eval,sarea] <;> ring
        rw [he]
        norm_num at hg2 hg3 ⊢
        linarith only [hg2,hg3]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C90.terms (by simpa [C90.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 81, 79], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [94, 78, 93, 88, 23], ⟨28, true, (68553/500000)⟩⟩, ⟨.polynomial 2, [91, 81, 90, 83, 19], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 3, [82, 76, 80, 78, 17], ⟨68, true, (143239/1000000)⟩⟩, ⟨.polynomial 4, [97, 62, 96, 72, 29], ⟨123, true, (106691/1000000)⟩⟩, ⟨.polynomial 5, [98, 61, 95, 73, 30], ⟨239, true, (106691/1000000)⟩⟩, ⟨.polynomial 6, [99, 55, 95, 74, 27], ⟨235, true, (58211/500000)⟩⟩, ⟨.polynomial 7, [62, 54, 59, 58, 13], ⟨358, true, (47757/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (47757/500000)⟩, ⟨235, true, (58211/500000)⟩, ⟨239, true, (106691/1000000)⟩, ⟨123, true, (106691/1000000)⟩, ⟨68, true, (143239/1000000)⟩, ⟨36, true, (2279/20000)⟩, ⟨28, true, (68553/500000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 46, 84, 47, 25], ⟨189, true, (137967/1000000)⟩⟩, ⟨.polynomial 9, [75, 41, 68, 50, 11], ⟨129, true, (51729/500000)⟩⟩, ⟨.polynomial 10, [61, 42, 58, 48, 9], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 11, [9, 58, 88, 79, 19], ⟨38, true, (61907/500000)⟩⟩, ⟨.polynomial 12, [95, 47, 83, 55, 28], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [90, 42, 9, 44, 13], ⟨78, true, (32639/200000)⟩⟩, ⟨.polynomial 14, [0, 5, 85, 45, 27], ⟨789, true, (3613/31250)⟩⟩, ⟨.polynomial 15, [54, 44, 51, 46, 15], ⟨578, true, (109957/1000000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (109957/1000000)⟩, ⟨789, true, (3613/31250)⟩, ⟨78, true, (32639/200000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨38, true, (61907/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨129, true, (51729/500000)⟩, ⟨189, true, (137967/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [96, 3, 87, 58, 34], ⟨589, true, (111357/1000000)⟩⟩, ⟨.polynomial 17, [51, 15, 46, 109, 48, 108, 17], ⟨27, true, (19847/200000)⟩⟩, ⟨.polynomial 18, [52, 6, 47, 106, 49, 15, 18], ⟨37, true, (12591/125000)⟩⟩, ⟨.polynomial 19, [80, 101, 76, 105, 79, 103, 47], ⟨579, true, (98699/1000000)⟩⟩, ⟨.polynomial 20, [68, 100, 52, 109, 9, 101, 37], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 21, [76, 99, 65, 2, 72, 105, 27], ⟨57, true, (109707/1000000)⟩⟩, ⟨.polynomial 22, [81, 93, 54, 20, 12, 18, 35], ⟨269, true, (15291/125000)⟩⟩, ⟨.polynomial 23, [53, 21, 80, 100, 13, 9, 35], ⟨127, true, (107447/1000000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (107447/1000000)⟩, ⟨269, true, (15291/125000)⟩, ⟨57, true, (109707/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨579, true, (98699/1000000)⟩, ⟨37, true, (12591/125000)⟩, ⟨27, true, (19847/200000)⟩, ⟨589, true, (111357/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 12, 69, 101, 13, 10, 36], ⟨137, true, (109521/1000000)⟩⟩, ⟨.polynomial 25, [91, 99, 84, 107, 90, 101, 49], ⟨146, true, (8611/50000)⟩⟩, ⟨.polynomial 26, [89, 100, 85, 106, 88, 102, 50], ⟨156, true, (29967/200000)⟩⟩, ⟨.polynomial 27, [111, 87, 99, 94, 109, 88, 54], ⟨479, true, (5607/40000)⟩⟩, ⟨.polynomial 28, [113, 18, 102, 94, 110, 87, 54], ⟨469, true, (187047/1000000)⟩⟩, ⟨.polynomial 29, [110, 19, 103, 92, 109, 88, 55], ⟨569, true, (1973/12500)⟩⟩, ⟨.polynomial 30, [105, 20, 102, 89, 104, 6, 56], ⟨679, true, (105123/1000000)⟩⟩, ⟨.polynomial 31, [123, 77, 108, 100, 29, 6, 39], ⟨37, true, (127079/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (127079/1000000)⟩, ⟨679, true, (105123/1000000)⟩, ⟨569, true, (1973/12500)⟩, ⟨469, true, (187047/1000000)⟩, ⟨479, true, (5607/40000)⟩, ⟨156, true, (29967/200000)⟩, ⟨146, true, (8611/50000)⟩, ⟨137, true, (109521/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [125, 5, 25, 111, 121, 91, 59], ⟨136, true, (107277/1000000)⟩⟩, ⟨.polynomial 33, [126, 18, 101, 105, 31, 78, 54], ⟨279, true, (99417/1000000)⟩⟩, ⟨.polynomial 34, [16, 118, 98], ⟨24, true, (57047/200000)⟩⟩, ⟨.polynomial 35, [126, 109, 12], ⟨29, true, (38541/125000)⟩⟩, ⟨.polynomial 36, [4, 120, 89], ⟨34, true, (313079/1000000)⟩⟩, ⟨.polynomial 37, [34, 111, 16], ⟨39, true, (84529/250000)⟩⟩, ⟨.polynomial 38, [123, 117, 12], ⟨14, true, (17911/50000)⟩⟩, ⟨.polynomial 39, [124, 113, 10], ⟨49, true, (373047/1000000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (373047/1000000)⟩, ⟨14, true, (17911/50000)⟩, ⟨39, true, (84529/250000)⟩, ⟨34, true, (313079/1000000)⟩, ⟨29, true, (38541/125000)⟩, ⟨24, true, (57047/200000)⟩, ⟨279, true, (99417/1000000)⟩, ⟨136, true, (107277/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨49, true, (373047/1000000)⟩, ⟨14, true, (17911/50000)⟩, ⟨39, true, (84529/250000)⟩, ⟨34, true, (313079/1000000)⟩, ⟨29, true, (38541/125000)⟩, ⟨24, true, (57047/200000)⟩, ⟨279, true, (99417/1000000)⟩, ⟨136, true, (107277/1000000)⟩, ⟨37, true, (127079/1000000)⟩, ⟨679, true, (105123/1000000)⟩, ⟨569, true, (1973/12500)⟩, ⟨479, true, (5607/40000)⟩, ⟨156, true, (29967/200000)⟩, ⟨137, true, (109521/1000000)⟩, ⟨269, true, (15291/125000)⟩, ⟨57, true, (109707/1000000)⟩, ⟨579, true, (98699/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨578, true, (109957/1000000)⟩, ⟨789, true, (3613/31250)⟩, ⟨78, true, (32639/200000)⟩, ⟨38, true, (61907/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨129, true, (51729/500000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨358, true, (47757/500000)⟩, ⟨235, true, (58211/500000)⟩, ⟨239, true, (106691/1000000)⟩, ⟨123, true, (106691/1000000)⟩, ⟨28, true, (68553/500000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨389, false, (84610708431897/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 90, 91, 92, 94, 95, 99, 101, 102, 104, 106, 107, 108, 110, 111, 114, 115, 116, 117, 118, 119, 121, 124, 125, 126, 129, 131, 132, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [92, 20, 64], ⟨48, true, (69839/200000)⟩⟩, ⟨.polynomial 41, [92, 91, 13], ⟨15, true, (67167/200000)⟩⟩, ⟨.polynomial 42, [93, 87, 12], ⟨59, true, (2149/6250)⟩⟩, ⟨.polynomial 43, [18, 23, 21], ⟨58, true, (382859/1000000)⟩⟩, ⟨.polynomial 44, [46, 24, 62], ⟨17, false, (248397/500000)⟩⟩, ⟨.polynomial 45, [91, 90, 14], ⟨79, true, (291123/1000000)⟩⟩, ⟨.polynomial 46, [85, 12, 17], ⟨249, true, (20787/62500)⟩⟩, ⟨.polynomial 47, [84, 13, 23], ⟨259, true, (72779/250000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (72779/250000)⟩, ⟨249, true, (20787/62500)⟩, ⟨79, true, (291123/1000000)⟩, ⟨17, false, (248397/500000)⟩, ⟨58, true, (382859/1000000)⟩, ⟨59, true, (2149/6250)⟩, ⟨15, true, (67167/200000)⟩, ⟨48, true, (69839/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [79, 77, 24], ⟨359, true, (284699/1000000)⟩⟩, ⟨.polynomial 49, [22, 79, 67], ⟨138, true, (295521/1000000)⟩⟩, ⟨.polynomial 50, [80, 79, 29], ⟨389, true, (18851/62500)⟩⟩, ⟨.polynomial 51, [72, 29, 68], ⟨568, true, (295957/1000000)⟩⟩, ⟨.polynomial 52, [11, 68], ⟨248, true, (113667/1000000)⟩⟩, ⟨.polynomial 53, [9, 68], ⟨258, true, (997/8000)⟩⟩, ⟨.polynomial 54, [111, 9], ⟨27, true, (14351/100000)⟩⟩, ⟨.polynomial 55, [104, 69], ⟨127, true, (80399/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (80399/500000)⟩, ⟨27, true, (14351/100000)⟩, ⟨258, true, (997/8000)⟩, ⟨248, true, (113667/1000000)⟩, ⟨568, true, (295957/1000000)⟩, ⟨389, true, (18851/62500)⟩, ⟨138, true, (295521/1000000)⟩, ⟨359, true, (284699/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [104, 70], ⟨128, true, (199989/500000)⟩⟩, ⟨.polynomial 57, [11, 69], ⟨279, true, (13019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [73, 95, 33, 3, 21, 101, 93], ⟨347, true, (129007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 96, 34, 4, 18, 6, 86], ⟨478, true, (2044/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [75, 97, 35, 5, 107, 43, 82], ⟨179, true, (47331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [75, 97, 111, 117, 23, 48, 43], ⟨369, true, (159671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [76, 98, 112, 118, 116, 103, 90], ⟨456, true, (17797/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [77, 99, 113, 119, 24, 103], ⟨146, true, (90923/500000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨369, true, (159671/1000000)⟩, ⟨179, true, (47331/500000)⟩, ⟨478, true, (2044/15625)⟩, ⟨347, true, (129007/1000000)⟩, ⟨279, true, (13019/100000)⟩, ⟨128, true, (199989/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [78, 100, 114, 120, 24, 17, 89], ⟨469, true, (204503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [79, 101, 115, 121, 22, 17, 87], ⟨569, true, (23667/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [80, 102, 116, 122, 115, 10], ⟨167, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [81, 103, 117, 123, 21, 9, 6], ⟨679, true, (72221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [79, 9, 120, 36, 26, 100, 96], ⟨157, true, (8097/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [80, 10, 121, 37, 26, 20, 95], ⟨579, true, (153781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [77, 10, 50, 122, 121, 7, 18], ⟨567, true, (2012/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [76, 43, 121, 122, 129, 57, 59], ⟨236, true, (98229/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (98229/1000000)⟩, ⟨567, true, (2012/15625)⟩, ⟨579, true, (153781/1000000)⟩, ⟨157, true, (8097/40000)⟩, ⟨679, true, (72221/500000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨569, true, (23667/125000)⟩, ⟨469, true, (204503/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [77, 44, 122, 123, 61, 18, 15], ⟨268, true, (83129/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 51, 53, 48, 131, 59, 115], ⟨237, true, (1217/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [77, 8, 119, 125, 129, 36], ⟨36, true, (122281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [78, 9, 120, 126, 80, 97], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [79, 10, 121, 127, 80, 67], ⟨568, false, (727131/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [32, 10, 123, 127, 125, 57], ⟨68, true, (160467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [80, 96, 58, 127, 132, 106, 105], ⟨457, true, (2193/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [78, 10, 23, 116, 91, 82, 126], ⟨79, false, (138443/250000)⟩⟩]
def state9 : List Endpoint := [⟨79, false, (138443/250000)⟩, ⟨457, true, (2193/20000)⟩, ⟨68, true, (160467/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨36, true, (122281/1000000)⟩, ⟨237, true, (1217/12500)⟩, ⟨268, true, (83129/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨79, false, (138443/250000)⟩, ⟨457, true, (2193/20000)⟩, ⟨68, true, (160467/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨36, true, (122281/1000000)⟩, ⟨237, true, (1217/12500)⟩, ⟨268, true, (83129/500000)⟩, ⟨236, true, (98229/1000000)⟩, ⟨567, true, (2012/15625)⟩, ⟨579, true, (153781/1000000)⟩, ⟨157, true, (8097/40000)⟩, ⟨679, true, (72221/500000)⟩, ⟨569, true, (23667/125000)⟩, ⟨469, true, (204503/1000000)⟩, ⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨369, true, (159671/1000000)⟩, ⟨478, true, (2044/15625)⟩, ⟨279, true, (13019/100000)⟩, ⟨127, true, (80399/500000)⟩, ⟨568, true, (295957/1000000)⟩, ⟨389, true, (18851/62500)⟩, ⟨138, true, (295521/1000000)⟩, ⟨29, true, (38541/125000)⟩, ⟨24, true, (57047/200000)⟩, ⟨136, true, (107277/1000000)⟩, ⟨479, true, (5607/40000)⟩, ⟨137, true, (109521/1000000)⟩, ⟨269, true, (15291/125000)⟩, ⟨57, true, (109707/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨578, true, (109957/1000000)⟩, ⟨789, true, (3613/31250)⟩, ⟨38, true, (61907/500000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨358, true, (47757/500000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨389, false, (84610708431897/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 28, 29, 30, 44, 45, 47, 51, 53, 54, 55, 57, 58, 59, 61, 64, 65, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 11, 20, 79, 85, 77, 76], ⟨347, true, (138341/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [45, 11, 20, 80, 85, 37, 23], ⟨378, true, (149/1250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [42, 29, 74, 1, 100, 27, 26], ⟨27, true, (37671/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [42, 13, 75, 76, 11, 83, 32], ⟨267, true, (30883/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [42, 37, 76, 2, 30, 69, 68], ⟨167, true, (24221/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [8, 67, 37, 14, 101, 10, 39], ⟨37, true, (174657/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [9, 68, 38, 15, 72, 70, 41], ⟨179, true, (100963/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [44, 69, 70, 2, 97, 9], ⟨78, true, (166553/1000000)⟩⟩]
def state10 : List Endpoint := [⟨78, true, (166553/1000000)⟩, ⟨179, true, (100963/1000000)⟩, ⟨37, true, (174657/1000000)⟩, ⟨167, true, (24221/200000)⟩, ⟨267, true, (30883/250000)⟩, ⟨27, true, (37671/250000)⟩, ⟨378, true, (149/1250)⟩, ⟨347, true, (138341/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [45, 70, 71, 3, 75, 29], ⟨578, true, (56631/500000)⟩⟩, ⟨.polynomial 58, [99, 68], ⟨128, true, (460923/1000000)⟩⟩, ⟨.polynomial 59, [33, 58], ⟨38, true, (25503/200000)⟩⟩, ⟨.polynomial 60, [97, 68], ⟨289, true, (389879/1000000)⟩⟩, ⟨.polynomial 61, [9, 105, 93], ⟨24, true, (84171/250000)⟩⟩, ⟨.polynomial 62, [10, 43, 92], ⟨25, true, (353391/1000000)⟩⟩, ⟨.polynomial 63, [8, 107, 13], ⟨34, true, (202999/500000)⟩⟩, ⟨.polynomial 64, [20, 102, 32], ⟨39, true, (46869/125000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (46869/125000)⟩, ⟨34, true, (202999/500000)⟩, ⟨25, true, (353391/1000000)⟩, ⟨24, true, (84171/250000)⟩, ⟨289, true, (389879/1000000)⟩, ⟨38, true, (25503/200000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨578, true, (56631/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [110, 107, 31], ⟨14, true, (183923/500000)⟩⟩, ⟨.polynomial 66, [110, 9, 35], ⟨48, true, (390369/1000000)⟩⟩, ⟨.polynomial 67, [112, 105, 32], ⟨49, true, (390503/1000000)⟩⟩, ⟨.polynomial 68, [111, 106, 32], ⟨59, true, (46917/125000)⟩⟩, ⟨.polynomial 69, [111, 108, 15], ⟨17, true, (61421/200000)⟩⟩, ⟨.polynomial 70, [69, 13, 84], ⟨17, false, (123359/250000)⟩⟩, ⟨.polynomial 71, [110, 109, 34], ⟨79, true, (165221/500000)⟩⟩, ⟨.polynomial 72, [102, 43, 34], ⟨125, true, (456223/1000000)⟩⟩]
def state12 : List Endpoint := [⟨125, true, (456223/1000000)⟩, ⟨79, true, (165221/500000)⟩, ⟨17, false, (123359/250000)⟩, ⟨17, true, (61421/200000)⟩, ⟨59, true, (46917/125000)⟩, ⟨49, true, (390503/1000000)⟩, ⟨48, true, (390369/1000000)⟩, ⟨14, true, (183923/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [103, 20, 33], ⟨256, true, (3453/10000)⟩⟩, ⟨.polynomial 74, [104, 44, 35], ⟨259, true, (376971/1000000)⟩⟩, ⟨.polynomial 75, [54, 24, 89], ⟨138, true, (321721/1000000)⟩⟩, ⟨.polynomial 76, [36, 18, 89], ⟨568, true, (33503/100000)⟩⟩, ⟨.polynomial 77, [23, 91, 90], ⟨168, true, (61421/200000)⟩⟩, ⟨.polynomial 1, [127, 119, 126, 18, 84], ⟨28, true, (151697/1000000)⟩⟩, ⟨.polynomial 78, [16, 117, 54, 122, 79], ⟨26, true, (93243/1000000)⟩⟩, ⟨.polynomial 79, [127, 118, 15, 123, 80], ⟨36, true, (127471/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (127471/1000000)⟩, ⟨26, true, (93243/1000000)⟩, ⟨28, true, (151697/1000000)⟩, ⟨168, true, (61421/200000)⟩, ⟨568, true, (33503/100000)⟩, ⟨138, true, (321721/1000000)⟩, ⟨259, true, (376971/1000000)⟩, ⟨256, true, (3453/10000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨36, true, (127471/1000000)⟩, ⟨26, true, (93243/1000000)⟩, ⟨28, true, (151697/1000000)⟩, ⟨168, true, (61421/200000)⟩, ⟨568, true, (33503/100000)⟩, ⟨138, true, (321721/1000000)⟩, ⟨259, true, (376971/1000000)⟩, ⟨256, true, (3453/10000)⟩, ⟨125, true, (456223/1000000)⟩, ⟨79, true, (165221/500000)⟩, ⟨17, false, (123359/250000)⟩, ⟨17, true, (61421/200000)⟩, ⟨59, true, (46917/125000)⟩, ⟨49, true, (390503/1000000)⟩, ⟨48, true, (390369/1000000)⟩, ⟨14, true, (183923/500000)⟩, ⟨34, true, (202999/500000)⟩, ⟨24, true, (84171/250000)⟩, ⟨289, true, (389879/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨78, true, (166553/1000000)⟩, ⟨179, true, (100963/1000000)⟩, ⟨37, true, (174657/1000000)⟩, ⟨167, true, (24221/200000)⟩, ⟨27, true, (37671/250000)⟩, ⟨378, true, (149/1250)⟩, ⟨79, false, (138443/250000)⟩, ⟨457, true, (2193/20000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨237, true, (1217/12500)⟩, ⟨268, true, (83129/500000)⟩, ⟨567, true, (2012/15625)⟩, ⟨456, true, (17797/125000)⟩, ⟨369, true, (159671/1000000)⟩, ⟨478, true, (2044/15625)⟩, ⟨279, true, (13019/100000)⟩, ⟨29, true, (38541/125000)⟩, ⟨136, true, (107277/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨358, true, (47757/500000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 48, 49, 50, 51, 56, 58, 63, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [90, 20, 89, 87, 10], ⟨68, true, (10137/62500)⟩⟩, ⟨.polynomial 4, [98, 20, 97, 85, 63], ⟨123, true, (5659/40000)⟩⟩, ⟨.polynomial 5, [99, 20, 39, 86, 64], ⟨239, true, (133499/1000000)⟩⟩, ⟨.polynomial 80, [100, 80, 19, 87, 61], ⟨234, true, (93299/1000000)⟩⟩, ⟨.polynomial 6, [101, 45, 99, 88, 62], ⟨235, true, (29223/250000)⟩⟩, ⟨.polynomial 7, [83, 10, 82, 81, 50], ⟨358, true, (101533/1000000)⟩⟩, ⟨.polynomial 81, [85, 46, 25, 74, 48], ⟨129, true, (1824/15625)⟩⟩, ⟨.polynomial 10, [83, 75, 45, 76, 36], ⟨139, true, (64263/500000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (64263/500000)⟩, ⟨129, true, (1824/15625)⟩, ⟨358, true, (101533/1000000)⟩, ⟨235, true, (29223/250000)⟩, ⟨234, true, (93299/1000000)⟩, ⟨239, true, (133499/1000000)⟩, ⟨123, true, (5659/40000)⟩, ⟨68, true, (10137/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [10, 13, 97, 92, 55], ⟨38, true, (136523/1000000)⟩⟩, ⟨.polynomial 12, [23, 48, 94, 82, 63], ⟨489, true, (3851/31250)⟩⟩, ⟨.polynomial 13, [99, 76, 9, 77, 52], ⟨78, true, (16689/100000)⟩⟩, ⟨.polynomial 14, [0, 51, 96, 78, 63], ⟨789, true, (116293/1000000)⟩⟩, ⟨.polynomial 82, [31, 78, 43, 79, 54], ⟨278, true, (122251/1000000)⟩⟩, ⟨.polynomial 15, [83, 79, 17, 80, 55], ⟨578, true, (60439/500000)⟩⟩, ⟨.polynomial 16, [26, 4, 99, 86, 70], ⟨589, true, (66087/500000)⟩⟩, ⟨.polynomial 83, [10, 107, 95, 31, 45, 109, 80], ⟨357, true, (23767/250000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (23767/250000)⟩, ⟨589, true, (66087/500000)⟩, ⟨578, true, (60439/500000)⟩, ⟨278, true, (122251/1000000)⟩, ⟨789, true, (116293/1000000)⟩, ⟨78, true, (16689/100000)⟩, ⟨489, true, (3851/31250)⟩, ⟨38, true, (136523/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [99, 27, 90, 40, 24, 108, 66], ⟨57, true, (25187/200000)⟩⟩, ⟨.polynomial 22, [96, 102, 85, 19, 10, 16, 69], ⟨269, true, (64797/500000)⟩⟩, ⟨.polynomial 24, [39, 9, 93, 107, 10, 7, 69], ⟨137, true, (56917/500000)⟩⟩, ⟨.polynomial 85, [22, 31, 23, 107, 89, 105, 70], ⟨156, true, (197309/1000000)⟩⟩, ⟨.polynomial 86, [35, 100, 31, 103, 112, 28, 84], ⟨147, true, (182581/1000000)⟩⟩, ⟨.polynomial 27, [113, 27, 30, 104, 34, 101, 85], ⟨479, true, (180387/1000000)⟩⟩, ⟨.polynomial 28, [115, 15, 108, 104, 35, 101, 85], ⟨469, true, (213823/1000000)⟩⟩, ⟨.polynomial 32, [120, 3, 18, 113, 118, 102, 87], ⟨136, true, (113739/1000000)⟩⟩]
def state16 : List Endpoint := [⟨136, true, (113739/1000000)⟩, ⟨469, true, (213823/1000000)⟩, ⟨479, true, (180387/1000000)⟩, ⟨147, true, (182581/1000000)⟩, ⟨156, true, (197309/1000000)⟩, ⟨137, true, (56917/500000)⟩, ⟨269, true, (64797/500000)⟩, ⟨57, true, (25187/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [115, 64, 110, 94, 36, 27, 76], ⟨569, true, (205333/1000000)⟩⟩, ⟨.polynomial 88, [49, 8, 105], ⟨25, true, (369619/1000000)⟩⟩, ⟨.polynomial 35, [27, 112, 8], ⟨29, true, (315837/1000000)⟩⟩, ⟨.polynomial 37, [27, 113, 61], ⟨39, true, (190071/500000)⟩⟩, ⟨.polynomial 39, [121, 114, 5], ⟨49, true, (399823/1000000)⟩⟩, ⟨.polynomial 40, [121, 18, 64], ⟨48, true, (195353/500000)⟩⟩, ⟨.polynomial 41, [121, 120, 10], ⟨15, true, (383309/1000000)⟩⟩, ⟨.polynomial 42, [122, 117, 6], ⟨59, true, (391333/1000000)⟩⟩]
def state17 : List Endpoint := [⟨59, true, (391333/1000000)⟩, ⟨15, true, (383309/1000000)⟩, ⟨48, true, (195353/500000)⟩, ⟨49, true, (399823/1000000)⟩, ⟨39, true, (190071/500000)⟩, ⟨29, true, (315837/1000000)⟩, ⟨25, true, (369619/1000000)⟩, ⟨569, true, (205333/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [84, 21, 99], ⟨17, false, (493099/1000000)⟩⟩, ⟨.polynomial 46, [114, 69, 11], ⟨249, true, (403577/1000000)⟩⟩, ⟨.polynomial 49, [15, 59, 101], ⟨138, true, (163017/500000)⟩⟩, ⟨.polynomial 50, [60, 110, 23], ⟨389, true, (328493/1000000)⟩⟩, ⟨.polynomial 51, [68, 22, 102], ⟨568, true, (171323/500000)⟩⟩, ⟨.polynomial 52, [7, 102], ⟨248, true, (127179/1000000)⟩⟩, ⟨.polynomial 55, [49, 101], ⟨127, true, (44249/250000)⟩⟩, ⟨.polynomial 57, [48, 100], ⟨279, true, (147773/1000000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (147773/1000000)⟩, ⟨127, true, (44249/250000)⟩, ⟨248, true, (127179/1000000)⟩, ⟨568, true, (171323/500000)⟩, ⟨389, true, (328493/1000000)⟩, ⟨138, true, (163017/500000)⟩, ⟨249, true, (403577/1000000)⟩, ⟨17, false, (493099/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 89, [8, 66], ⟨579, true, (35899/200000)⟩⟩, ⟨.polynomial 90, [10], ⟨13, true, (383309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [107, 123, 134, 66, 133, 49, 75], ⟨567, true, (34447/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [107, 123, 26, 67, 59, 39, 121], ⟨347, true, (71021/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [108, 124, 27, 68, 14, 6, 117], ⟨478, true, (139363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [108, 124, 135, 46, 17, 42, 37], ⟨369, true, (5737/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [109, 125, 136, 47, 17, 12, 117], ⟨469, true, (225481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [110, 126, 137, 48, 15, 53, 116], ⟨569, true, (4359/20000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (4359/20000)⟩, ⟨469, true, (225481/1000000)⟩, ⟨369, true, (5737/31250)⟩, ⟨478, true, (139363/1000000)⟩, ⟨347, true, (71021/500000)⟩, ⟨567, true, (34447/250000)⟩, ⟨13, true, (383309/1000000)⟩, ⟨579, true, (35899/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨569, true, (4359/20000)⟩, ⟨469, true, (225481/1000000)⟩, ⟨369, true, (5737/31250)⟩, ⟨478, true, (139363/1000000)⟩, ⟨347, true, (71021/500000)⟩, ⟨567, true, (34447/250000)⟩, ⟨13, true, (383309/1000000)⟩, ⟨579, true, (35899/200000)⟩, ⟨279, true, (147773/1000000)⟩, ⟨127, true, (44249/250000)⟩, ⟨248, true, (127179/1000000)⟩, ⟨568, true, (171323/500000)⟩, ⟨389, true, (328493/1000000)⟩, ⟨138, true, (163017/500000)⟩, ⟨17, false, (493099/1000000)⟩, ⟨59, true, (391333/1000000)⟩, ⟨15, true, (383309/1000000)⟩, ⟨29, true, (315837/1000000)⟩, ⟨25, true, (369619/1000000)⟩, ⟨136, true, (113739/1000000)⟩, ⟨479, true, (180387/1000000)⟩, ⟨147, true, (182581/1000000)⟩, ⟨156, true, (197309/1000000)⟩, ⟨137, true, (56917/500000)⟩, ⟨269, true, (64797/500000)⟩, ⟨57, true, (25187/200000)⟩, ⟨357, true, (23767/250000)⟩, ⟨589, true, (66087/500000)⟩, ⟨578, true, (60439/500000)⟩, ⟨278, true, (122251/1000000)⟩, ⟨789, true, (116293/1000000)⟩, ⟨78, true, (16689/100000)⟩, ⟨38, true, (136523/1000000)⟩, ⟨129, true, (1824/15625)⟩, ⟨358, true, (101533/1000000)⟩, ⟨123, true, (5659/40000)⟩, ⟨26, true, (93243/1000000)⟩, ⟨28, true, (151697/1000000)⟩, ⟨168, true, (61421/200000)⟩, ⟨256, true, (3453/10000)⟩, ⟨79, true, (165221/500000)⟩, ⟨17, true, (61421/200000)⟩, ⟨24, true, (84171/250000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨179, true, (100963/1000000)⟩, ⟨37, true, (174657/1000000)⟩, ⟨167, true, (24221/200000)⟩, ⟨457, true, (2193/20000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 46, 49, 50, 51, 55, 57, 59, 65, 67, 69, 70, 71, 75, 76, 77, 81, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [72, 88, 97, 36, 40, 8, 44], ⟨679, true, (20031/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [70, 5, 100, 46, 17, 86, 84], ⟨157, true, (26743/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [66, 24, 99, 100, 104, 8], ⟨36, true, (128649/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [67, 25, 100, 101, 102, 50, 24], ⟨467, true, (107969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [66, 4, 97, 102, 22, 21], ⟨26, true, (24147/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [19, 51, 99, 102, 101, 36], ⟨68, true, (81183/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [20, 52, 100, 103, 43, 49, 35], ⟨268, true, (193357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 45, 1, 104, 110, 42, 98], ⟨236, true, (25863/250000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (25863/250000)⟩, ⟨268, true, (193357/1000000)⟩, ⟨68, true, (81183/500000)⟩, ⟨26, true, (24147/250000)⟩, ⟨467, true, (107969/1000000)⟩, ⟨36, true, (128649/1000000)⟩, ⟨157, true, (26743/125000)⟩, ⟨679, true, (20031/125000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [69, 46, 2, 105, 23, 86, 35], ⟨569, true, (27439/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [70, 85, 40, 50, 110, 92, 91], ⟨457, true, (549/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [68, 8, 19, 99, 80, 72, 105], ⟨79, false, (22099/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,5, false⟩, [68, 18, 19, 100, 84, 26], ⟨57, false, (105259/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [69, 19, 20, 101, 103, 46, 24], ⟨378, true, (123759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [69, 43, 21, 42, 101, 51, 90], ⟨167, true, (129097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [68, 34, 98, 18, 117, 56, 31], ⟨27, true, (15873/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [68, 22, 99, 41, 7, 54, 39], ⟨267, true, (68311/500000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (68311/500000)⟩, ⟨27, true, (15873/100000)⟩, ⟨167, true, (129097/1000000)⟩, ⟨378, true, (123759/1000000)⟩, ⟨57, false, (105259/250000)⟩, ⟨79, false, (22099/40000)⟩, ⟨457, true, (549/5000)⟩, ⟨569, true, (27439/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [64, 91, 44, 21, 118, 13, 48], ⟨37, true, (181431/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [65, 92, 45, 22, 95, 94, 68], ⟨179, true, (101521/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [70, 93, 94, 4, 114, 12], ⟨78, true, (41731/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [71, 94, 95, 5, 54, 11, 110], ⟨237, true, (52243/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [72, 95, 96, 6, 63, 13], ⟨278, true, (127533/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [73, 96, 97, 7, 100, 32], ⟨578, true, (122363/1000000)⟩⟩, ⟨.polynomial 59, [35, 83], ⟨38, true, (70341/500000)⟩⟩, ⟨.polynomial 62, [8, 48, 112], ⟨25, true, (75533/200000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (75533/200000)⟩, ⟨38, true, (70341/500000)⟩, ⟨578, true, (122363/1000000)⟩, ⟨278, true, (127533/1000000)⟩, ⟨237, true, (52243/500000)⟩, ⟨78, true, (41731/250000)⟩, ⟨179, true, (101521/1000000)⟩, ⟨37, true, (181431/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨25, true, (75533/200000)⟩, ⟨38, true, (70341/500000)⟩, ⟨578, true, (122363/1000000)⟩, ⟨278, true, (127533/1000000)⟩, ⟨237, true, (52243/500000)⟩, ⟨78, true, (41731/250000)⟩, ⟨179, true, (101521/1000000)⟩, ⟨37, true, (181431/1000000)⟩, ⟨267, true, (68311/500000)⟩, ⟨27, true, (15873/100000)⟩, ⟨167, true, (129097/1000000)⟩, ⟨378, true, (123759/1000000)⟩, ⟨57, false, (105259/250000)⟩, ⟨79, false, (22099/40000)⟩, ⟨457, true, (549/5000)⟩, ⟨569, true, (27439/125000)⟩, ⟨268, true, (193357/1000000)⟩, ⟨26, true, (24147/250000)⟩, ⟨467, true, (107969/1000000)⟩, ⟨36, true, (128649/1000000)⟩, ⟨157, true, (26743/125000)⟩, ⟨679, true, (20031/125000)⟩, ⟨469, true, (225481/1000000)⟩, ⟨369, true, (5737/31250)⟩, ⟨478, true, (139363/1000000)⟩, ⟨347, true, (71021/500000)⟩, ⟨567, true, (34447/250000)⟩, ⟨579, true, (35899/200000)⟩, ⟨279, true, (147773/1000000)⟩, ⟨127, true, (44249/250000)⟩, ⟨248, true, (127179/1000000)⟩, ⟨136, true, (113739/1000000)⟩, ⟨137, true, (56917/500000)⟩, ⟨269, true, (64797/500000)⟩, ⟨589, true, (66087/500000)⟩, ⟨789, true, (116293/1000000)⟩, ⟨129, true, (1824/15625)⟩, ⟨358, true, (101533/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 43, 47, 48, 51, 54, 57, 58, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 91, [17, 88, 79], ⟨12, true, (70647/250000)⟩⟩, ⟨.polynomial 92, [18, 85, 34], ⟨29, true, (159591/500000)⟩⟩, ⟨.polynomial 63, [9, 92, 27], ⟨34, true, (416473/1000000)⟩⟩, ⟨.polynomial 64, [22, 87, 26], ⟨39, true, (405233/1000000)⟩⟩, ⟨.polynomial 66, [94, 9, 28], ⟨48, true, (399287/1000000)⟩⟩, ⟨.polynomial 67, [96, 89, 27], ⟨49, true, (411481/1000000)⟩⟩, ⟨.polynomial 68, [95, 90, 21], ⟨59, true, (50689/125000)⟩⟩, ⟨.polynomial 69, [95, 92, 17], ⟨17, true, (315097/1000000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (315097/1000000)⟩, ⟨59, true, (50689/125000)⟩, ⟨49, true, (411481/1000000)⟩, ⟨48, true, (399287/1000000)⟩, ⟨39, true, (405233/1000000)⟩, ⟨34, true, (416473/1000000)⟩, ⟨29, true, (159591/500000)⟩, ⟨12, true, (70647/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [60, 13, 75], ⟨17, false, (98613/200000)⟩⟩, ⟨.polynomial 71, [94, 93, 30], ⟨79, true, (43281/125000)⟩⟩, ⟨.polynomial 72, [90, 39, 30], ⟨125, true, (24197/50000)⟩⟩, ⟨.polynomial 73, [91, 19, 37], ⟨256, true, (36741/100000)⟩⟩, ⟨.polynomial 74, [92, 40, 39], ⟨259, true, (105067/250000)⟩⟩, ⟨.polynomial 75, [45, 24, 80], ⟨138, true, (330593/1000000)⟩⟩, ⟨.polynomial 93, [25, 89, 49], ⟨389, true, (83263/250000)⟩⟩, ⟨.polynomial 94, [33, 39, 81], ⟨468, true, (85083/250000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (85083/250000)⟩, ⟨389, true, (83263/250000)⟩, ⟨138, true, (330593/1000000)⟩, ⟨259, true, (105067/250000)⟩, ⟨256, true, (36741/100000)⟩, ⟨125, true, (24197/50000)⟩, ⟨79, true, (43281/125000)⟩, ⟨17, false, (98613/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [42, 18, 82], ⟨568, true, (353151/1000000)⟩⟩, ⟨.polynomial 77, [27, 84, 83], ⟨168, true, (315097/1000000)⟩⟩, ⟨.polynomial 1, [112, 105, 17, 19, 77], ⟨28, true, (39507/250000)⟩⟩, ⟨.polynomial 78, [19, 103, 17, 108, 72], ⟨26, true, (98193/1000000)⟩⟩, ⟨.polynomial 79, [113, 104, 16, 109, 73], ⟨36, true, (65869/500000)⟩⟩, ⟨.polynomial 3, [109, 26, 108, 106, 12], ⟨68, true, (10149/62500)⟩⟩, ⟨.polynomial 4, [116, 60, 21, 104, 84], ⟨123, true, (142161/1000000)⟩⟩, ⟨.polynomial 80, [117, 100, 20, 105, 81], ⟨234, true, (95257/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (95257/1000000)⟩, ⟨123, true, (142161/1000000)⟩, ⟨68, true, (10149/62500)⟩, ⟨36, true, (65869/500000)⟩, ⟨26, true, (98193/1000000)⟩, ⟨28, true, (39507/250000)⟩, ⟨168, true, (315097/1000000)⟩, ⟨568, true, (353151/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [118, 61, 117, 106, 82], ⟨235, true, (59009/500000)⟩⟩, ⟨.polynomial 95, [119, 10, 21, 107, 83], ⟨239, true, (138039/1000000)⟩⟩, ⟨.polynomial 7, [104, 12, 103, 102, 72], ⟨358, true, (1606/15625)⟩⟩, ⟨.polynomial 10, [103, 95, 58, 96, 67], ⟨139, true, (12983/100000)⟩⟩, ⟨.polynomial 12, [23, 62, 111, 101, 82], ⟨489, true, (16731/125000)⟩⟩, ⟨.polynomial 13, [116, 95, 7, 96, 72], ⟨78, true, (166927/1000000)⟩⟩, ⟨.polynomial 14, [0, 72, 113, 97, 82], ⟨789, true, (116299/1000000)⟩⟩, ⟨.polynomial 15, [101, 97, 14, 98, 74], ⟨578, true, (124411/1000000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (124411/1000000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨489, true, (16731/125000)⟩, ⟨139, true, (12983/100000)⟩, ⟨358, true, (1606/15625)⟩, ⟨239, true, (138039/1000000)⟩, ⟨235, true, (59009/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 16, [25, 3, 115, 104, 88], ⟨589, true, (28349/200000)⟩⟩, ⟨.polynomial 83, [8, 123, 113, 30, 37, 125, 98], ⟨357, true, (98431/1000000)⟩⟩, ⟨.polynomial 84, [115, 26, 108, 43, 23, 124, 84], ⟨57, true, (5259/40000)⟩⟩, ⟨.polynomial 96, [108, 25, 2, 125, 107, 5, 47], ⟨489, true, (144661/1000000)⟩⟩, ⟨.polynomial 22, [115, 119, 104, 17, 72, 14, 88], ⟨269, true, (65203/500000)⟩⟩, ⟨.polynomial 85, [19, 30, 20, 123, 107, 121, 88], ⟨156, true, (106751/500000)⟩⟩, ⟨.polynomial 27, [128, 25, 28, 119, 32, 118, 102], ⟨479, true, (192731/1000000)⟩⟩, ⟨.polynomial 97, [117, 77, 113, 121, 115, 69, 85], ⟨258, true, (154907/1000000)⟩⟩]
def state27 : List Endpoint := [⟨258, true, (154907/1000000)⟩, ⟨479, true, (192731/1000000)⟩, ⟨156, true, (106751/500000)⟩, ⟨269, true, (65203/500000)⟩, ⟨489, true, (144661/1000000)⟩, ⟨57, true, (5259/40000)⟩, ⟨357, true, (98431/1000000)⟩, ⟨589, true, (28349/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨258, true, (154907/1000000)⟩, ⟨479, true, (192731/1000000)⟩, ⟨156, true, (106751/500000)⟩, ⟨269, true, (65203/500000)⟩, ⟨489, true, (144661/1000000)⟩, ⟨57, true, (5259/40000)⟩, ⟨357, true, (98431/1000000)⟩, ⟨589, true, (28349/200000)⟩, ⟨578, true, (124411/1000000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨139, true, (12983/100000)⟩, ⟨358, true, (1606/15625)⟩, ⟨239, true, (138039/1000000)⟩, ⟨234, true, (95257/1000000)⟩, ⟨123, true, (142161/1000000)⟩, ⟨36, true, (65869/500000)⟩, ⟨26, true, (98193/1000000)⟩, ⟨28, true, (39507/250000)⟩, ⟨168, true, (315097/1000000)⟩, ⟨468, true, (85083/250000)⟩, ⟨259, true, (105067/250000)⟩, ⟨256, true, (36741/100000)⟩, ⟨79, true, (43281/125000)⟩, ⟨17, true, (315097/1000000)⟩, ⟨59, true, (50689/125000)⟩, ⟨49, true, (411481/1000000)⟩, ⟨34, true, (416473/1000000)⟩, ⟨38, true, (70341/500000)⟩, ⟨278, true, (127533/1000000)⟩, ⟨237, true, (52243/500000)⟩, ⟨179, true, (101521/1000000)⟩, ⟨37, true, (181431/1000000)⟩, ⟨27, true, (15873/100000)⟩, ⟨167, true, (129097/1000000)⟩, ⟨378, true, (123759/1000000)⟩, ⟨79, false, (22099/40000)⟩, ⟨457, true, (549/5000)⟩, ⟨268, true, (193357/1000000)⟩, ⟨369, true, (5737/31250)⟩, ⟨478, true, (139363/1000000)⟩, ⟨567, true, (34447/250000)⟩, ⟨279, true, (147773/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 27, 28, 30, 32, 33, 34, 37, 41, 43, 44, 46, 47, 49, 50, 51, 53, 54, 56, 63, 64, 66, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 98, [91, 79, 47, 32, 90, 35, 56], ⟨137, true, (57663/500000)⟩⟩, ⟨.polynomial 87, [94, 48, 89, 75, 26, 20, 58], ⟨569, true, (27743/125000)⟩⟩, ⟨.polynomial 99, [87, 72, 39, 40, 86, 22, 46], ⟨247, true, (3731/40000)⟩⟩, ⟨.polynomial 34, [36, 97, 0], ⟨24, true, (69001/200000)⟩⟩, ⟨.polynomial 88, [37, 9, 88], ⟨25, true, (76641/200000)⟩⟩, ⟨.polynomial 35, [22, 93, 8], ⟨29, true, (321599/1000000)⟩⟩, ⟨.polynomial 37, [22, 94, 45], ⟨39, true, (204161/500000)⟩⟩, ⟨.polynomial 40, [101, 17, 47], ⟨48, true, (39929/100000)⟩⟩]
def state28 : List Endpoint := [⟨48, true, (39929/100000)⟩, ⟨39, true, (204161/500000)⟩, ⟨29, true, (321599/1000000)⟩, ⟨25, true, (76641/200000)⟩, ⟨24, true, (69001/200000)⟩, ⟨247, true, (3731/40000)⟩, ⟨569, true, (27743/125000)⟩, ⟨137, true, (57663/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [101, 100, 10], ⟨15, true, (199751/500000)⟩⟩, ⟨.polynomial 42, [102, 97, 7], ⟨59, true, (50993/125000)⟩⟩, ⟨.polynomial 44, [67, 20, 81], ⟨17, false, (246531/500000)⟩⟩, ⟨.polynomial 46, [8, 53, 12], ⟨249, true, (433779/1000000)⟩⟩, ⟨.polynomial 49, [11, 47, 83], ⟨138, true, (66417/200000)⟩⟩, ⟨.polynomial 50, [48, 92, 22], ⟨389, true, (166529/500000)⟩⟩, ⟨.polynomial 51, [55, 22, 84], ⟨568, true, (355199/1000000)⟩⟩, ⟨.polynomial 52, [7, 84], ⟨248, true, (64987/500000)⟩⟩]
def state29 : List Endpoint := [⟨248, true, (64987/500000)⟩, ⟨568, true, (355199/1000000)⟩, ⟨389, true, (166529/500000)⟩, ⟨138, true, (66417/200000)⟩, ⟨249, true, (433779/1000000)⟩, ⟨17, false, (246531/500000)⟩, ⟨59, true, (50993/125000)⟩, ⟨15, true, (199751/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 55, [40, 83], ⟨127, true, (90801/500000)⟩⟩, ⟨.polynomial 57, [40, 82], ⟨279, true, (77421/500000)⟩⟩, ⟨.polynomial 89, [8, 54], ⟨579, true, (11727/62500)⟩⟩, ⟨.polynomial 90, [10], ⟨13, true, (199751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [89, 17, 114, 53, 113, 42, 66], ⟨567, true, (4417/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [89, 105, 26, 54, 48, 35, 103], ⟨347, true, (145049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 106, 27, 55, 14, 6, 99], ⟨478, true, (141327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [90, 106, 115, 40, 16, 36, 34], ⟨369, true, (3827/20000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (3827/20000)⟩, ⟨478, true, (141327/1000000)⟩, ⟨347, true, (145049/1000000)⟩, ⟨567, true, (4417/31250)⟩, ⟨13, true, (199751/500000)⟩, ⟨579, true, (11727/62500)⟩, ⟨279, true, (77421/500000)⟩, ⟨127, true, (90801/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [91, 107, 116, 41, 50, 12, 99], ⟨469, true, (234463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [92, 108, 117, 42, 15, 46, 98], ⟨569, true, (46161/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [93, 109, 118, 43, 49, 8, 57], ⟨679, true, (6619/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [91, 5, 121, 59, 18, 107, 105], ⟨157, true, (108867/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [87, 30, 120, 121, 46, 28, 71], ⟨268, true, (199037/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [87, 3, 117, 122, 24, 23], ⟨26, true, (49657/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [88, 4, 118, 123, 127, 23], ⟨36, true, (132173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [89, 5, 119, 124, 125, 68, 32], ⟨467, true, (5471/50000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (5471/50000)⟩, ⟨36, true, (132173/1000000)⟩, ⟨26, true, (49657/500000)⟩, ⟨268, true, (199037/1000000)⟩, ⟨157, true, (108867/500000)⟩, ⟨679, true, (6619/40000)⟩, ⟨569, true, (46161/200000)⟩, ⟨469, true, (234463/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨467, true, (5471/50000)⟩, ⟨36, true, (132173/1000000)⟩, ⟨26, true, (49657/500000)⟩, ⟨268, true, (199037/1000000)⟩, ⟨157, true, (108867/500000)⟩, ⟨679, true, (6619/40000)⟩, ⟨469, true, (234463/1000000)⟩, ⟨369, true, (3827/20000)⟩, ⟨478, true, (141327/1000000)⟩, ⟨347, true, (145049/1000000)⟩, ⟨567, true, (4417/31250)⟩, ⟨13, true, (199751/500000)⟩, ⟨579, true, (11727/62500)⟩, ⟨279, true, (77421/500000)⟩, ⟨127, true, (90801/500000)⟩, ⟨248, true, (64987/500000)⟩, ⟨568, true, (355199/1000000)⟩, ⟨389, true, (166529/500000)⟩, ⟨138, true, (66417/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨59, true, (50993/125000)⟩, ⟨29, true, (321599/1000000)⟩, ⟨24, true, (69001/200000)⟩, ⟨137, true, (57663/500000)⟩, ⟨479, true, (192731/1000000)⟩, ⟨269, true, (65203/500000)⟩, ⟨489, true, (144661/1000000)⟩, ⟨57, true, (5259/40000)⟩, ⟨357, true, (98431/1000000)⟩, ⟨589, true, (28349/200000)⟩, ⟨578, true, (124411/1000000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨358, true, (1606/15625)⟩, ⟨123, true, (142161/1000000)⟩, ⟨168, true, (315097/1000000)⟩, ⟨256, true, (36741/100000)⟩, ⟨17, true, (315097/1000000)⟩, ⟨38, true, (70341/500000)⟩, ⟨278, true, (127533/1000000)⟩, ⟨237, true, (52243/500000)⟩, ⟨167, true, (129097/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 28, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 47, 51, 54, 56, 60, 61, 62, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [19, 41, 88, 91, 90, 32], ⟨68, true, (32477/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [20, 42, 89, 92, 98, 35, 41], ⟨236, true, (104439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [58, 37, 1, 93, 22, 74, 31], ⟨569, true, (57703/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [59, 73, 35, 40, 98, 80, 79], ⟨457, true, (54901/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [57, 8, 18, 87, 68, 61, 93], ⟨79, false, (34503/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,5, false⟩, [57, 17, 18, 88, 72, 25], ⟨57, false, (206253/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [58, 18, 19, 89, 91, 39, 23], ⟨378, true, (124661/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [58, 38, 20, 46, 89, 42, 78], ⟨167, true, (26447/200000)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (26447/200000)⟩, ⟨378, true, (124661/1000000)⟩, ⟨57, false, (206253/500000)⟩, ⟨79, false, (34503/62500)⟩, ⟨457, true, (54901/500000)⟩, ⟨569, true, (57703/250000)⟩, ⟨236, true, (104439/1000000)⟩, ⟨68, true, (32477/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [57, 32, 86, 17, 105, 30, 29], ⟨27, true, (10093/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [57, 21, 87, 37, 7, 45, 34], ⟨267, true, (17539/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [53, 79, 40, 20, 82, 81, 56], ⟨179, true, (5087/50000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [58, 80, 81, 3, 22, 12, 49], ⟨37, true, (186639/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [59, 81, 82, 4, 46, 10, 97], ⟨237, true, (26203/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [60, 82, 83, 5, 55, 16], ⟨278, true, (402/3125)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [61, 83, 84, 6, 87, 30], ⟨578, true, (12481/100000)⟩⟩, ⟨.polynomial 59, [33, 71], ⟨38, true, (143293/1000000)⟩⟩]
def state33 : List Endpoint := [⟨38, true, (143293/1000000)⟩, ⟨578, true, (12481/100000)⟩, ⟨278, true, (402/3125)⟩, ⟨237, true, (26203/250000)⟩, ⟨37, true, (186639/1000000)⟩, ⟨179, true, (5087/50000)⟩, ⟨267, true, (17539/125000)⟩, ⟨27, true, (10093/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [7, 43, 99], ⟨25, true, (385963/1000000)⟩⟩, ⟨.polynomial 91, [19, 108, 99], ⟨12, true, (142657/500000)⟩⟩, ⟨.polynomial 92, [20, 105, 43], ⟨29, true, (2017/6250)⟩⟩, ⟨.polynomial 63, [7, 112, 28], ⟨34, true, (26543/62500)⟩⟩, ⟨.polynomial 64, [21, 107, 27], ⟨39, true, (416523/1000000)⟩⟩, ⟨.polynomial 66, [114, 53, 29], ⟨48, true, (200627/500000)⟩⟩, ⟨.polynomial 67, [116, 109, 28], ⟨49, true, (420463/1000000)⟩⟩, ⟨.polynomial 68, [115, 110, 20], ⟨59, true, (104203/250000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (104203/250000)⟩, ⟨49, true, (420463/1000000)⟩, ⟨48, true, (200627/500000)⟩, ⟨39, true, (416523/1000000)⟩, ⟨34, true, (26543/62500)⟩, ⟨29, true, (2017/6250)⟩, ⟨12, true, (142657/500000)⟩, ⟨25, true, (385963/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 69, [115, 112, 16], ⟨17, true, (63647/200000)⟩⟩, ⟨.polynomial 71, [113, 112, 30], ⟨79, true, (14059/40000)⟩⟩, ⟨.polynomial 72, [109, 40, 30], ⟨125, true, (30771/62500)⟩⟩, ⟨.polynomial 73, [110, 17, 37], ⟨256, true, (5854/15625)⟩⟩, ⟨.polynomial 74, [111, 41, 40], ⟨259, true, (217737/500000)⟩⟩, ⟨.polynomial 75, [52, 22, 99], ⟨138, true, (332987/1000000)⟩⟩, ⟨.polynomial 93, [23, 108, 61], ⟨389, true, (8349/25000)⟩⟩, ⟨.polynomial 94, [31, 39, 100], ⟨468, true, (343747/1000000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (343747/1000000)⟩, ⟨389, true, (8349/25000)⟩, ⟨138, true, (332987/1000000)⟩, ⟨259, true, (217737/500000)⟩, ⟨256, true, (5854/15625)⟩, ⟨125, true, (30771/62500)⟩, ⟨79, true, (14059/40000)⟩, ⟨17, true, (63647/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨468, true, (343747/1000000)⟩, ⟨389, true, (8349/25000)⟩, ⟨138, true, (332987/1000000)⟩, ⟨259, true, (217737/500000)⟩, ⟨256, true, (5854/15625)⟩, ⟨125, true, (30771/62500)⟩, ⟨79, true, (14059/40000)⟩, ⟨17, true, (63647/200000)⟩, ⟨59, true, (104203/250000)⟩, ⟨49, true, (420463/1000000)⟩, ⟨48, true, (200627/500000)⟩, ⟨39, true, (416523/1000000)⟩, ⟨34, true, (26543/62500)⟩, ⟨29, true, (2017/6250)⟩, ⟨12, true, (142657/500000)⟩, ⟨25, true, (385963/1000000)⟩, ⟨38, true, (143293/1000000)⟩, ⟨578, true, (12481/100000)⟩, ⟨278, true, (402/3125)⟩, ⟨237, true, (26203/250000)⟩, ⟨37, true, (186639/1000000)⟩, ⟨179, true, (5087/50000)⟩, ⟨27, true, (10093/62500)⟩, ⟨167, true, (26447/200000)⟩, ⟨378, true, (124661/1000000)⟩, ⟨57, false, (206253/500000)⟩, ⟨79, false, (34503/62500)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨268, true, (199037/1000000)⟩, ⟨369, true, (3827/20000)⟩, ⟨567, true, (4417/31250)⟩, ⟨13, true, (199751/500000)⟩, ⟨279, true, (77421/500000)⟩, ⟨248, true, (64987/500000)⟩, ⟨17, false, (246531/500000)⟩, ⟨489, true, (144661/1000000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨358, true, (1606/15625)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 35, 39, 42, 43, 45, 47, 51, 58, 63, 64, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 76, [31, 17, 67], ⟨568, true, (179577/500000)⟩⟩, ⟨.polynomial 77, [24, 69, 68], ⟨168, true, (63647/200000)⟩⟩, ⟨.polynomial 1, [97, 90, 16, 18, 62], ⟨28, true, (79869/500000)⟩⟩, ⟨.polynomial 78, [18, 88, 16, 93, 58], ⟨26, true, (99861/1000000)⟩⟩, ⟨.polynomial 79, [98, 89, 15, 94, 59], ⟨36, true, (133329/1000000)⟩⟩, ⟨.polynomial 4, [100, 45, 19, 88, 68], ⟨123, true, (71341/500000)⟩⟩, ⟨.polynomial 100, [88, 46, 40, 11, 58], ⟨258, true, (157499/1000000)⟩⟩, ⟨.polynomial 80, [102, 85, 19, 90, 66], ⟨234, true, (96793/1000000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (96793/1000000)⟩, ⟨258, true, (157499/1000000)⟩, ⟨123, true, (71341/500000)⟩, ⟨36, true, (133329/1000000)⟩, ⟨26, true, (99861/1000000)⟩, ⟨28, true, (79869/500000)⟩, ⟨168, true, (63647/200000)⟩, ⟨568, true, (179577/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 6, [103, 47, 102, 91, 67], ⟨235, true, (29563/250000)⟩⟩, ⟨.polynomial 95, [104, 10, 20, 92, 68], ⟨239, true, (877/6250)⟩⟩, ⟨.polynomial 7, [89, 12, 88, 87, 58], ⟨358, true, (103121/1000000)⟩⟩, ⟨.polynomial 101, [43, 81, 98, 88, 67], ⟨139, true, (130931/1000000)⟩⟩, ⟨.polynomial 102, [17, 81, 92, 82, 54], ⟨129, true, (3691/31250)⟩⟩, ⟨.polynomial 15, [84, 80, 12, 81, 58], ⟨578, true, (125581/1000000)⟩⟩, ⟨.polynomial 16, [22, 50, 98, 87, 71], ⟨589, true, (74463/500000)⟩⟩, ⟨.polynomial 83, [6, 106, 96, 27, 34, 108, 81], ⟨357, true, (99653/1000000)⟩⟩]
def state37 : List Endpoint := [⟨357, true, (99653/1000000)⟩, ⟨589, true, (74463/500000)⟩, ⟨578, true, (125581/1000000)⟩, ⟨129, true, (3691/31250)⟩, ⟨139, true, (130931/1000000)⟩, ⟨358, true, (103121/1000000)⟩, ⟨239, true, (877/6250)⟩, ⟨235, true, (29563/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [98, 23, 91, 38, 21, 107, 68], ⟨57, true, (133329/1000000)⟩⟩, ⟨.polynomial 96, [91, 23, 2, 108, 90, 55, 42], ⟨489, true, (150449/1000000)⟩⟩, ⟨.polynomial 22, [98, 102, 87, 15, 5, 46, 72], ⟨269, true, (65457/500000)⟩⟩, ⟨.polynomial 85, [17, 27, 18, 106, 90, 104, 72], ⟨156, true, (109847/500000)⟩⟩, ⟨.polynomial 27, [111, 23, 26, 102, 29, 101, 85], ⟨479, true, (24651/125000)⟩⟩, ⟨.polynomial 98, [109, 97, 65, 41, 108, 45, 74], ⟨137, true, (58121/500000)⟩⟩, ⟨.polynomial 99, [104, 89, 49, 51, 103, 22, 63], ⟨247, true, (9457/100000)⟩⟩, ⟨.polynomial 34, [45, 114, 0], ⟨24, true, (174529/500000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (174529/500000)⟩, ⟨247, true, (9457/100000)⟩, ⟨137, true, (58121/500000)⟩, ⟨479, true, (24651/125000)⟩, ⟨156, true, (109847/500000)⟩, ⟨269, true, (65457/500000)⟩, ⟨489, true, (150449/1000000)⟩, ⟨57, true, (133329/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 88, [46, 7, 105], ⟨25, true, (387817/1000000)⟩⟩, ⟨.polynomial 35, [21, 110, 6], ⟨29, true, (12951/40000)⟩⟩, ⟨.polynomial 37, [21, 111, 56], ⟨39, true, (417679/1000000)⟩⟩, ⟨.polynomial 41, [117, 116, 7], ⟨15, true, (202847/500000)⟩⟩, ⟨.polynomial 46, [5, 61, 7], ⟨249, true, (22331/50000)⟩⟩, ⟨.polynomial 49, [7, 53, 97], ⟨138, true, (333903/1000000)⟩⟩, ⟨.polynomial 51, [61, 16, 97], ⟨568, true, (14397/40000)⟩⟩, ⟨.polynomial 52, [41, 97], ⟨248, true, (130613/1000000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (130613/1000000)⟩, ⟨568, true, (14397/40000)⟩, ⟨138, true, (333903/1000000)⟩, ⟨249, true, (22331/50000)⟩, ⟨15, true, (202847/500000)⟩, ⟨39, true, (417679/1000000)⟩, ⟨29, true, (12951/40000)⟩, ⟨25, true, (387817/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [39, 96], ⟨127, true, (18341/100000)⟩⟩, ⟨.polynomial 57, [39, 95], ⟨279, true, (157179/1000000)⟩⟩, ⟨.polynomial 89, [42, 60], ⟨579, true, (38377/200000)⟩⟩, ⟨.polynomial 90, [7], ⟨13, true, (202847/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [102, 13, 127, 58, 126, 40, 79], ⟨567, true, (71259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [102, 118, 20, 59, 49, 29, 116], ⟨347, true, (147239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [103, 119, 21, 60, 48, 6, 112], ⟨478, true, (28363/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [103, 119, 128, 35, 12, 29, 27], ⟨369, true, (7779/40000)⟩⟩]
def state40 : List Endpoint := [⟨369, true, (7779/40000)⟩, ⟨478, true, (28363/200000)⟩, ⟨347, true, (147239/1000000)⟩, ⟨567, true, (71259/500000)⟩, ⟨13, true, (202847/500000)⟩, ⟨579, true, (38377/200000)⟩, ⟨279, true, (157179/1000000)⟩, ⟨127, true, (18341/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [104, 120, 129, 36, 49, 11, 112], ⟨469, true, (119573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [105, 121, 130, 37, 49, 44, 111], ⟨569, true, (235971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [106, 122, 131, 38, 48, 8, 63], ⟨679, true, (20903/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [104, 5, 134, 63, 15, 120, 118], ⟨157, true, (219571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [100, 24, 133, 134, 41, 37, 84], ⟨268, true, (201/1000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [100, 3, 130, 135, 20, 19], ⟨26, true, (100271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [101, 4, 131, 136, 140, 19], ⟨36, true, (33373/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [102, 5, 132, 137, 138, 74, 26], ⟨467, true, (110051/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (110051/1000000)⟩, ⟨36, true, (33373/250000)⟩, ⟨26, true, (100271/1000000)⟩, ⟨268, true, (201/1000)⟩, ⟨157, true, (219571/1000000)⟩, ⟨679, true, (20903/125000)⟩, ⟨569, true, (235971/1000000)⟩, ⟨469, true, (119573/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨467, true, (110051/1000000)⟩, ⟨36, true, (33373/250000)⟩, ⟨26, true, (100271/1000000)⟩, ⟨268, true, (201/1000)⟩, ⟨157, true, (219571/1000000)⟩, ⟨679, true, (20903/125000)⟩, ⟨469, true, (119573/500000)⟩, ⟨369, true, (7779/40000)⟩, ⟨478, true, (28363/200000)⟩, ⟨347, true, (147239/1000000)⟩, ⟨567, true, (71259/500000)⟩, ⟨13, true, (202847/500000)⟩, ⟨579, true, (38377/200000)⟩, ⟨279, true, (157179/1000000)⟩, ⟨127, true, (18341/100000)⟩, ⟨248, true, (130613/1000000)⟩, ⟨568, true, (14397/40000)⟩, ⟨138, true, (333903/1000000)⟩, ⟨29, true, (12951/40000)⟩, ⟨24, true, (174529/500000)⟩, ⟨137, true, (58121/500000)⟩, ⟨479, true, (24651/125000)⟩, ⟨269, true, (65457/500000)⟩, ⟨489, true, (150449/1000000)⟩, ⟨57, true, (133329/1000000)⟩, ⟨357, true, (99653/1000000)⟩, ⟨589, true, (74463/500000)⟩, ⟨578, true, (125581/1000000)⟩, ⟨358, true, (103121/1000000)⟩, ⟨123, true, (71341/500000)⟩, ⟨168, true, (63647/200000)⟩, ⟨389, true, (8349/25000)⟩, ⟨256, true, (5854/15625)⟩, ⟨59, true, (104203/250000)⟩, ⟨38, true, (143293/1000000)⟩, ⟨278, true, (402/3125)⟩, ⟨237, true, (26203/250000)⟩, ⟨167, true, (26447/200000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 26, 27, 29, 30, 31, 32, 33, 34, 37, 42, 46, 49, 52, 56, 64, 66, 67, 71, 75, 76, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [40, 37, 89, 92, 98, 29, 36], ⟨236, true, (52299/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [58, 31, 40, 93, 34, 74, 27], ⟨569, true, (236759/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [56, 6, 16, 86, 67, 60, 92], ⟨79, false, (275921/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,5, false⟩, [56, 15, 16, 87, 71, 36], ⟨57, false, (40927/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [57, 16, 17, 88, 90, 32, 35], ⟨378, true, (124873/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [57, 46, 18, 40, 88, 35, 77], ⟨167, true, (13339/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [56, 27, 85, 15, 104, 25, 24], ⟨27, true, (81469/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [56, 19, 86, 32, 6, 39, 29], ⟨267, true, (28287/200000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (28287/200000)⟩, ⟨27, true, (81469/500000)⟩, ⟨167, true, (13339/100000)⟩, ⟨378, true, (124873/1000000)⟩, ⟨57, false, (40927/100000)⟩, ⟨79, false, (275921/500000)⟩, ⟨569, true, (236759/1000000)⟩, ⟨236, true, (52299/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [52, 78, 35, 18, 81, 80, 55], ⟨179, true, (101813/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [57, 79, 80, 3, 20, 10, 43], ⟨37, true, (18929/100000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [58, 80, 81, 4, 39, 9, 96], ⟨237, true, (6559/62500)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [59, 81, 82, 5, 54, 14], ⟨278, true, (129023/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [60, 82, 83, 6, 86, 28], ⟨578, true, (125731/1000000)⟩⟩, ⟨.polynomial 59, [30, 70], ⟨38, true, (144077/1000000)⟩⟩, ⟨.polynomial 62, [7, 38, 98], ⟨25, true, (389267/1000000)⟩⟩, ⟨.polynomial 91, [17, 107, 98], ⟨12, true, (286271/1000000)⟩⟩]
def state43 : List Endpoint := [⟨12, true, (286271/1000000)⟩, ⟨25, true, (389267/1000000)⟩, ⟨38, true, (144077/1000000)⟩, ⟨578, true, (125731/1000000)⟩, ⟨278, true, (129023/1000000)⟩, ⟨237, true, (6559/62500)⟩, ⟨37, true, (18929/100000)⟩, ⟨179, true, (101813/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 92, [18, 104, 38], ⟨29, true, (64837/200000)⟩⟩, ⟨.polynomial 63, [7, 111, 26], ⟨34, true, (429529/1000000)⟩⟩, ⟨.polynomial 64, [19, 106, 25], ⟨39, true, (420967/1000000)⟩⟩, ⟨.polynomial 66, [113, 61, 27], ⟨48, true, (200871/500000)⟩⟩, ⟨.polynomial 67, [115, 108, 26], ⟨49, true, (212573/500000)⟩⟩, ⟨.polynomial 68, [114, 109, 19], ⟨59, true, (422759/1000000)⟩⟩, ⟨.polynomial 69, [114, 111, 16], ⟨17, true, (31939/100000)⟩⟩, ⟨.polynomial 71, [112, 111, 28], ⟨79, true, (44153/125000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (44153/125000)⟩, ⟨17, true, (31939/100000)⟩, ⟨59, true, (422759/1000000)⟩, ⟨49, true, (212573/500000)⟩, ⟨48, true, (200871/500000)⟩, ⟨39, true, (420967/1000000)⟩, ⟨34, true, (429529/1000000)⟩, ⟨29, true, (64837/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [108, 38, 28], ⟨125, true, (495981/1000000)⟩⟩, ⟨.polynomial 73, [109, 17, 35], ⟨256, true, (376953/1000000)⟩⟩, ⟨.polynomial 74, [110, 39, 38], ⟨259, true, (27629/62500)⟩⟩, ⟨.polynomial 75, [47, 22, 98], ⟨138, true, (66823/200000)⟩⟩, ⟨.polynomial 93, [23, 107, 69], ⟨389, true, (83543/250000)⟩⟩, ⟨.polynomial 94, [29, 37, 99], ⟨468, true, (172433/500000)⟩⟩, ⟨.polynomial 76, [40, 17, 100], ⟨568, true, (361249/1000000)⟩⟩, ⟨.polynomial 77, [25, 102, 101], ⟨168, true, (31939/100000)⟩⟩]
def state45 : List Endpoint := [⟨168, true, (31939/100000)⟩, ⟨568, true, (361249/1000000)⟩, ⟨468, true, (172433/500000)⟩, ⟨389, true, (83543/250000)⟩, ⟨138, true, (66823/200000)⟩, ⟨259, true, (27629/62500)⟩, ⟨256, true, (376953/1000000)⟩, ⟨125, true, (495981/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨168, true, (31939/100000)⟩, ⟨568, true, (361249/1000000)⟩, ⟨468, true, (172433/500000)⟩, ⟨389, true, (83543/250000)⟩, ⟨138, true, (66823/200000)⟩, ⟨259, true, (27629/62500)⟩, ⟨256, true, (376953/1000000)⟩, ⟨125, true, (495981/1000000)⟩, ⟨79, true, (44153/125000)⟩, ⟨17, true, (31939/100000)⟩, ⟨59, true, (422759/1000000)⟩, ⟨49, true, (212573/500000)⟩, ⟨48, true, (200871/500000)⟩, ⟨39, true, (420967/1000000)⟩, ⟨34, true, (429529/1000000)⟩, ⟨29, true, (64837/200000)⟩, ⟨12, true, (286271/1000000)⟩, ⟨25, true, (389267/1000000)⟩, ⟨38, true, (144077/1000000)⟩, ⟨278, true, (129023/1000000)⟩, ⟨237, true, (6559/62500)⟩, ⟨37, true, (18929/100000)⟩, ⟨179, true, (101813/1000000)⟩, ⟨27, true, (81469/500000)⟩, ⟨167, true, (13339/100000)⟩, ⟨378, true, (124873/1000000)⟩, ⟨57, false, (40927/100000)⟩, ⟨79, false, (275921/500000)⟩, ⟨268, true, (201/1000)⟩, ⟨369, true, (7779/40000)⟩, ⟨567, true, (71259/500000)⟩, ⟨13, true, (202847/500000)⟩, ⟨248, true, (130613/1000000)⟩, ⟨489, true, (150449/1000000)⟩, ⟨358, true, (103121/1000000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 35, 39, 42, 43, 47, 55, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 1, [95, 88, 16, 18, 60], ⟨28, true, (32057/200000)⟩⟩, ⟨.polynomial 78, [18, 86, 16, 91, 56], ⟨26, true, (100533/1000000)⟩⟩, ⟨.polynomial 79, [96, 87, 15, 92, 57], ⟨36, true, (26791/200000)⟩⟩, ⟨.polynomial 4, [98, 43, 19, 86, 66], ⟨123, true, (28573/200000)⟩⟩, ⟨.polynomial 100, [86, 44, 36, 11, 56], ⟨258, true, (158401/1000000)⟩⟩, ⟨.polynomial 80, [100, 83, 19, 88, 64], ⟨234, true, (48849/500000)⟩⟩, ⟨.polynomial 6, [101, 40, 100, 89, 65], ⟨235, true, (23663/200000)⟩⟩, ⟨.polynomial 95, [102, 10, 20, 90, 66], ⟨239, true, (14119/100000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (14119/100000)⟩, ⟨235, true, (23663/200000)⟩, ⟨234, true, (48849/500000)⟩, ⟨258, true, (158401/1000000)⟩, ⟨123, true, (28573/200000)⟩, ⟨36, true, (26791/200000)⟩, ⟨26, true, (100533/1000000)⟩, ⟨28, true, (32057/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 7, [87, 12, 86, 85, 56], ⟨358, true, (1291/12500)⟩⟩, ⟨.polynomial 101, [40, 79, 96, 86, 65], ⟨139, true, (131803/1000000)⟩⟩, ⟨.polynomial 102, [17, 79, 90, 80, 52], ⟨129, true, (118847/1000000)⟩⟩, ⟨.polynomial 15, [82, 78, 12, 79, 56], ⟨578, true, (125989/1000000)⟩⟩, ⟨.polynomial 16, [22, 45, 96, 85, 69], ⟨589, true, (19109/125000)⟩⟩, ⟨.polynomial 83, [6, 104, 94, 27, 33, 106, 79], ⟨357, true, (100347/1000000)⟩⟩, ⟨.polynomial 103, [94, 24, 83, 31, 3, 104, 70], ⟨269, true, (13117/100000)⟩⟩, ⟨.polynomial 84, [97, 24, 90, 38, 22, 106, 67], ⟨57, true, (33533/250000)⟩⟩]
def state47 : List Endpoint := [⟨57, true, (33533/250000)⟩, ⟨269, true, (13117/100000)⟩, ⟨357, true, (100347/1000000)⟩, ⟨589, true, (19109/125000)⟩, ⟨578, true, (125989/1000000)⟩, ⟨129, true, (118847/1000000)⟩, ⟨139, true, (131803/1000000)⟩, ⟨358, true, (1291/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 96, [90, 24, 3, 107, 89, 55, 42], ⟨489, true, (152933/1000000)⟩⟩, ⟨.polynomial 85, [17, 27, 18, 104, 88, 102, 70], ⟨156, true, (222633/1000000)⟩⟩, ⟨.polynomial 27, [109, 23, 26, 100, 29, 99, 83], ⟨479, true, (39827/200000)⟩⟩, ⟨.polynomial 98, [107, 95, 63, 40, 106, 44, 72], ⟨137, true, (116681/1000000)⟩⟩, ⟨.polynomial 99, [102, 87, 55, 48, 101, 22, 61], ⟨247, true, (9501/100000)⟩⟩, ⟨.polynomial 34, [44, 112, 0], ⟨24, true, (87737/250000)⟩⟩, ⟨.polynomial 88, [45, 6, 103], ⟨25, true, (39007/100000)⟩⟩, ⟨.polynomial 35, [21, 108, 8], ⟨29, true, (324703/1000000)⟩⟩]
def state48 : List Endpoint := [⟨29, true, (324703/1000000)⟩, ⟨25, true, (39007/100000)⟩, ⟨24, true, (87737/250000)⟩, ⟨247, true, (9501/100000)⟩, ⟨137, true, (116681/1000000)⟩, ⟨479, true, (39827/200000)⟩, ⟨156, true, (222633/1000000)⟩, ⟨489, true, (152933/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [21, 109, 53], ⟨39, true, (42143/100000)⟩⟩, ⟨.polynomial 41, [115, 114, 7], ⟨15, true, (408633/1000000)⟩⟩, ⟨.polynomial 49, [6, 51, 94], ⟨138, true, (167277/500000)⟩⟩, ⟨.polynomial 51, [57, 15, 94], ⟨568, true, (361507/1000000)⟩⟩, ⟨.polynomial 52, [40, 94], ⟨248, true, (32693/250000)⟩⟩, ⟨.polynomial 55, [38, 93], ⟨127, true, (46019/250000)⟩⟩, ⟨.polynomial 57, [38, 92], ⟨279, true, (157961/1000000)⟩⟩, ⟨.polynomial 89, [41, 58], ⟨579, true, (48677/250000)⟩⟩]
def state49 : List Endpoint := [⟨579, true, (48677/250000)⟩, ⟨279, true, (157961/1000000)⟩, ⟨127, true, (46019/250000)⟩, ⟨248, true, (32693/250000)⟩, ⟨568, true, (361507/1000000)⟩, ⟨138, true, (167277/500000)⟩, ⟨15, true, (408633/1000000)⟩, ⟨39, true, (42143/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 90, [6], ⟨13, true, (408633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [99, 12, 124, 56, 123, 39, 76], ⟨567, true, (142931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [99, 115, 18, 57, 48, 28, 113], ⟨347, true, (148517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [100, 116, 19, 58, 47, 6, 109], ⟨478, true, (28391/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [100, 116, 125, 34, 11, 28, 26], ⟨369, true, (39193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [101, 117, 126, 35, 47, 42, 107], ⟨569, true, (238661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [102, 118, 127, 36, 46, 7, 60], ⟨679, true, (2622/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [100, 4, 130, 60, 13, 116, 114], ⟨157, true, (27567/125000)⟩⟩]
def state50 : List Endpoint := [⟨157, true, (27567/125000)⟩, ⟨679, true, (2622/15625)⟩, ⟨569, true, (238661/1000000)⟩, ⟨369, true, (39193/200000)⟩, ⟨478, true, (28391/200000)⟩, ⟨347, true, (148517/1000000)⟩, ⟨567, true, (142931/1000000)⟩, ⟨13, true, (408633/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨157, true, (27567/125000)⟩, ⟨679, true, (2622/15625)⟩, ⟨569, true, (238661/1000000)⟩, ⟨369, true, (39193/200000)⟩, ⟨478, true, (28391/200000)⟩, ⟨347, true, (148517/1000000)⟩, ⟨567, true, (142931/1000000)⟩, ⟨13, true, (408633/1000000)⟩, ⟨579, true, (48677/250000)⟩, ⟨279, true, (157961/1000000)⟩, ⟨127, true, (46019/250000)⟩, ⟨248, true, (32693/250000)⟩, ⟨568, true, (361507/1000000)⟩, ⟨138, true, (167277/500000)⟩, ⟨39, true, (42143/100000)⟩, ⟨29, true, (324703/1000000)⟩, ⟨25, true, (39007/100000)⟩, ⟨24, true, (87737/250000)⟩, ⟨137, true, (116681/1000000)⟩, ⟨479, true, (39827/200000)⟩, ⟨156, true, (222633/1000000)⟩, ⟨489, true, (152933/1000000)⟩, ⟨57, true, (33533/250000)⟩, ⟨269, true, (13117/100000)⟩, ⟨357, true, (100347/1000000)⟩, ⟨589, true, (19109/125000)⟩, ⟨578, true, (125989/1000000)⟩, ⟨358, true, (1291/12500)⟩, ⟨258, true, (158401/1000000)⟩, ⟨123, true, (28573/200000)⟩, ⟨28, true, (32057/200000)⟩, ⟨168, true, (31939/100000)⟩, ⟨389, true, (83543/250000)⟩, ⟨256, true, (376953/1000000)⟩, ⟨59, true, (422759/1000000)⟩, ⟨49, true, (212573/500000)⟩, ⟨38, true, (144077/1000000)⟩, ⟨278, true, (129023/1000000)⟩, ⟨237, true, (6559/62500)⟩, ⟨167, true, (13339/100000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 35, 36, 39, 40, 43, 46, 50, 51, 58, 59, 60, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [61, 20, 94, 95, 30, 28, 45], ⟨268, true, (40333/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [61, 3, 91, 96, 17, 16], ⟨26, true, (100719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [62, 4, 92, 97, 101, 16], ⟨36, true, (6701/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [63, 5, 93, 98, 99, 43, 22], ⟨467, true, (110323/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [46, 43, 95, 98, 104, 33, 42], ⟨236, true, (52329/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [64, 36, 46, 99, 40, 82, 26], ⟨469, true, (120643/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [65, 37, 47, 100, 40, 81, 31], ⟨569, true, (120133/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [63, 7, 17, 93, 74, 67, 99], ⟨79, false, (551733/1000000)⟩⟩]
def state51 : List Endpoint := [⟨79, false, (551733/1000000)⟩, ⟨569, true, (120133/500000)⟩, ⟨469, true, (120643/500000)⟩, ⟨236, true, (52329/500000)⟩, ⟨467, true, (110323/1000000)⟩, ⟨36, true, (6701/50000)⟩, ⟨26, true, (100719/1000000)⟩, ⟨268, true, (40333/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,5, false⟩, [63, 16, 17, 94, 78, 42], ⟨57, false, (203909/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [64, 17, 18, 95, 97, 36, 41], ⟨378, true, (124943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [64, 53, 19, 47, 95, 41, 84], ⟨167, true, (133799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [63, 30, 92, 16, 111, 28, 26], ⟨27, true, (6547/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [63, 20, 93, 36, 7, 45, 35], ⟨267, true, (141821/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [59, 85, 39, 19, 88, 87, 62], ⟨179, true, (101839/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [64, 86, 87, 3, 21, 11, 50], ⟨37, true, (5949/31250)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [65, 87, 88, 4, 44, 10, 103], ⟨237, true, (3281/31250)⟩⟩]
def state52 : List Endpoint := [⟨237, true, (3281/31250)⟩, ⟨37, true, (5949/31250)⟩, ⟨179, true, (101839/1000000)⟩, ⟨267, true, (141821/1000000)⟩, ⟨27, true, (6547/40000)⟩, ⟨167, true, (133799/1000000)⟩, ⟨378, true, (124943/1000000)⟩, ⟨57, false, (203909/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [66, 88, 89, 5, 61, 15], ⟨278, true, (2018/15625)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [67, 89, 90, 6, 93, 29], ⟨578, true, (126039/1000000)⟩⟩, ⟨.polynomial 59, [31, 77], ⟨38, true, (72179/500000)⟩⟩, ⟨.polynomial 62, [7, 41, 105], ⟨25, true, (390807/1000000)⟩⟩, ⟨.polynomial 91, [18, 114, 105], ⟨12, true, (286719/1000000)⟩⟩, ⟨.polynomial 92, [19, 111, 44], ⟨29, true, (324889/1000000)⟩⟩, ⟨.polynomial 63, [7, 118, 27], ⟨34, true, (86377/200000)⟩⟩, ⟨.polynomial 64, [20, 113, 26], ⟨39, true, (84597/200000)⟩⟩]
def state53 : List Endpoint := [⟨39, true, (84597/200000)⟩, ⟨34, true, (86377/200000)⟩, ⟨29, true, (324889/1000000)⟩, ⟨12, true, (286719/1000000)⟩, ⟨25, true, (390807/1000000)⟩, ⟨38, true, (72179/500000)⟩, ⟨578, true, (126039/1000000)⟩, ⟨278, true, (2018/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 66, [120, 68, 28], ⟨48, true, (200941/500000)⟩⟩, ⟨.polynomial 67, [122, 115, 19], ⟨49, true, (213643/500000)⟩⟩, ⟨.polynomial 68, [121, 116, 19], ⟨59, true, (213133/500000)⟩⟩, ⟨.polynomial 69, [121, 118, 16], ⟨17, true, (319799/1000000)⟩⟩, ⟨.polynomial 71, [119, 118, 29], ⟨79, true, (22113/62500)⟩⟩, ⟨.polynomial 72, [115, 39, 29], ⟨125, true, (124403/250000)⟩⟩, ⟨.polynomial 73, [116, 17, 36], ⟨256, true, (47219/125000)⟩⟩, ⟨.polynomial 74, [117, 40, 39], ⟨259, true, (445669/1000000)⟩⟩]
def state54 : List Endpoint := [⟨259, true, (445669/1000000)⟩, ⟨256, true, (47219/125000)⟩, ⟨125, true, (124403/250000)⟩, ⟨79, true, (22113/62500)⟩, ⟨17, true, (319799/1000000)⟩, ⟨59, true, (213133/500000)⟩, ⟨49, true, (213643/500000)⟩, ⟨48, true, (200941/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨259, true, (445669/1000000)⟩, ⟨256, true, (47219/125000)⟩, ⟨125, true, (124403/250000)⟩, ⟨79, true, (22113/62500)⟩, ⟨17, true, (319799/1000000)⟩, ⟨59, true, (213133/500000)⟩, ⟨49, true, (213643/500000)⟩, ⟨48, true, (200941/500000)⟩, ⟨39, true, (84597/200000)⟩, ⟨34, true, (86377/200000)⟩, ⟨29, true, (324889/1000000)⟩, ⟨12, true, (286719/1000000)⟩, ⟨25, true, (390807/1000000)⟩, ⟨38, true, (72179/500000)⟩, ⟨578, true, (126039/1000000)⟩, ⟨278, true, (2018/15625)⟩, ⟨237, true, (3281/31250)⟩, ⟨37, true, (5949/31250)⟩, ⟨179, true, (101839/1000000)⟩, ⟨27, true, (6547/40000)⟩, ⟨167, true, (133799/1000000)⟩, ⟨378, true, (124943/1000000)⟩, ⟨57, false, (203909/500000)⟩, ⟨79, false, (551733/1000000)⟩, ⟨569, true, (120133/500000)⟩, ⟨467, true, (110323/1000000)⟩, ⟨268, true, (40333/200000)⟩, ⟨369, true, (39193/200000)⟩, ⟨478, true, (28391/200000)⟩, ⟨567, true, (142931/1000000)⟩, ⟨13, true, (408633/1000000)⟩, ⟨248, true, (32693/250000)⟩, ⟨137, true, (116681/1000000)⟩, ⟨489, true, (152933/1000000)⟩, ⟨358, true, (1291/12500)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 31, 35, 36, 38, 39, 43, 50, 53, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 75, [32, 21, 68], ⟨138, true, (10457/31250)⟩⟩, ⟨.polynomial 93, [22, 77, 39], ⟨389, true, (167121/500000)⟩⟩, ⟨.polynomial 94, [27, 30, 69], ⟨468, true, (172639/500000)⟩⟩, ⟨.polynomial 76, [32, 17, 70], ⟨568, true, (36197/100000)⟩⟩, ⟨.polynomial 77, [24, 72, 71], ⟨168, true, (319799/1000000)⟩⟩, ⟨.polynomial 1, [100, 93, 16, 18, 65], ⟨28, true, (32101/200000)⟩⟩, ⟨.polynomial 78, [18, 91, 16, 96, 61], ⟨26, true, (100849/1000000)⟩⟩, ⟨.polynomial 79, [101, 92, 15, 97, 62], ⟨36, true, (839/6250)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (839/6250)⟩, ⟨26, true, (100849/1000000)⟩, ⟨28, true, (32101/200000)⟩, ⟨168, true, (319799/1000000)⟩, ⟨568, true, (36197/100000)⟩, ⟨468, true, (172639/500000)⟩, ⟨389, true, (167121/500000)⟩, ⟨138, true, (10457/31250)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 4, [103, 48, 19, 91, 71], ⟨123, true, (142951/1000000)⟩⟩, ⟨.polynomial 100, [91, 49, 40, 11, 61], ⟨258, true, (31747/200000)⟩⟩, ⟨.polynomial 80, [105, 88, 19, 93, 69], ⟨234, true, (98139/1000000)⟩⟩, ⟨.polynomial 6, [106, 45, 105, 94, 70], ⟨235, true, (14793/125000)⟩⟩, ⟨.polynomial 95, [107, 10, 20, 95, 71], ⟨239, true, (141581/1000000)⟩⟩, ⟨.polynomial 7, [92, 12, 91, 90, 61], ⟨358, true, (12919/125000)⟩⟩, ⟨.polynomial 101, [44, 84, 101, 91, 70], ⟨139, true, (132217/1000000)⟩⟩, ⟨.polynomial 102, [17, 84, 95, 85, 57], ⟨129, true, (119177/1000000)⟩⟩]
def state56 : List Endpoint := [⟨129, true, (119177/1000000)⟩, ⟨139, true, (132217/1000000)⟩, ⟨358, true, (12919/125000)⟩, ⟨239, true, (141581/1000000)⟩, ⟨235, true, (14793/125000)⟩, ⟨234, true, (98139/1000000)⟩, ⟨258, true, (31747/200000)⟩, ⟨123, true, (142951/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 15, [87, 83, 12, 84, 61], ⟨578, true, (12613/100000)⟩⟩, ⟨.polynomial 16, [22, 50, 101, 90, 74], ⟨589, true, (38691/250000)⟩⟩, ⟨.polynomial 83, [6, 109, 99, 27, 34, 111, 84], ⟨357, true, (2517/25000)⟩⟩, ⟨.polynomial 103, [99, 24, 88, 31, 3, 109, 75], ⟨269, true, (16491/125000)⟩⟩, ⟨.polynomial 84, [102, 24, 95, 39, 22, 111, 72], ⟨57, true, (33621/250000)⟩⟩, ⟨.polynomial 96, [95, 24, 3, 112, 94, 60, 43], ⟨489, true, (77021/500000)⟩⟩, ⟨.polynomial 85, [17, 27, 18, 109, 93, 107, 75], ⟨156, true, (112093/500000)⟩⟩, ⟨.polynomial 27, [114, 23, 26, 105, 29, 104, 88], ⟨479, true, (40009/200000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (40009/200000)⟩, ⟨156, true, (112093/500000)⟩, ⟨489, true, (77021/500000)⟩, ⟨57, true, (33621/250000)⟩, ⟨269, true, (16491/125000)⟩, ⟨357, true, (2517/25000)⟩, ⟨589, true, (38691/250000)⟩, ⟨578, true, (12613/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 98, [112, 100, 68, 41, 111, 45, 77], ⟨137, true, (58429/500000)⟩⟩, ⟨.polynomial 99, [107, 92, 60, 51, 106, 22, 66], ⟨247, true, (95163/1000000)⟩⟩, ⟨.polynomial 34, [45, 117, 0], ⟨24, true, (175919/500000)⟩⟩, ⟨.polynomial 88, [46, 6, 108], ⟨25, true, (391159/1000000)⟩⟩, ⟨.polynomial 35, [21, 113, 8], ⟨29, true, (325777/1000000)⟩⟩, ⟨.polynomial 37, [21, 114, 56], ⟨39, true, (84641/200000)⟩⟩, ⟨.polynomial 41, [120, 119, 7], ⟨15, true, (205093/500000)⟩⟩, ⟨.polynomial 49, [6, 52, 99], ⟨138, true, (334801/1000000)⟩⟩]
def state58 : List Endpoint := [⟨138, true, (334801/1000000)⟩, ⟨15, true, (205093/500000)⟩, ⟨39, true, (84641/200000)⟩, ⟨29, true, (325777/1000000)⟩, ⟨25, true, (391159/1000000)⟩, ⟨24, true, (175919/500000)⟩, ⟨247, true, (95163/1000000)⟩, ⟨137, true, (58429/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [61, 15, 99], ⟨568, true, (362061/1000000)⟩⟩, ⟨.polynomial 52, [40, 99], ⟨248, true, (130817/1000000)⟩⟩, ⟨.polynomial 55, [38, 98], ⟨127, true, (23039/125000)⟩⟩, ⟨.polynomial 57, [38, 97], ⟨279, true, (158223/1000000)⟩⟩, ⟨.polynomial 89, [41, 59], ⟨579, true, (12273/62500)⟩⟩, ⟨.polynomial 90, [6], ⟨13, true, (205093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [104, 12, 129, 57, 128, 39, 81], ⟨567, true, (35773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [104, 120, 18, 58, 48, 28, 118], ⟨347, true, (149139/1000000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (149139/1000000)⟩, ⟨567, true, (35773/250000)⟩, ⟨13, true, (205093/500000)⟩, ⟨579, true, (12273/62500)⟩, ⟨279, true, (158223/1000000)⟩, ⟨127, true, (23039/125000)⟩, ⟨248, true, (130817/1000000)⟩, ⟨568, true, (362061/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [105, 121, 19, 59, 47, 6, 114], ⟨478, true, (71001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [105, 121, 130, 34, 11, 28, 26], ⟨369, true, (98333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [106, 122, 131, 35, 45, 6, 60], ⟨679, true, (33601/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [104, 3, 134, 60, 12, 120, 118], ⟨157, true, (221031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [100, 21, 133, 134, 38, 34, 84], ⟨268, true, (201917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [100, 69, 130, 135, 17, 16], ⟨26, true, (3157/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [101, 70, 131, 136, 140, 16], ⟨36, true, (134271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [102, 71, 132, 137, 138, 82, 23], ⟨467, true, (110451/1000000)⟩⟩]
def state60 : List Endpoint := [⟨467, true, (110451/1000000)⟩, ⟨36, true, (134271/1000000)⟩, ⟨26, true, (3157/31250)⟩, ⟨268, true, (201917/1000000)⟩, ⟨157, true, (221031/1000000)⟩, ⟨679, true, (33601/200000)⟩, ⟨369, true, (98333/500000)⟩, ⟨478, true, (71001/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨467, true, (110451/1000000)⟩, ⟨36, true, (134271/1000000)⟩, ⟨26, true, (3157/31250)⟩, ⟨268, true, (201917/1000000)⟩, ⟨157, true, (221031/1000000)⟩, ⟨679, true, (33601/200000)⟩, ⟨369, true, (98333/500000)⟩, ⟨478, true, (71001/500000)⟩, ⟨347, true, (149139/1000000)⟩, ⟨567, true, (35773/250000)⟩, ⟨13, true, (205093/500000)⟩, ⟨579, true, (12273/62500)⟩, ⟨279, true, (158223/1000000)⟩, ⟨127, true, (23039/125000)⟩, ⟨248, true, (130817/1000000)⟩, ⟨568, true, (362061/1000000)⟩, ⟨138, true, (334801/1000000)⟩, ⟨15, true, (205093/500000)⟩, ⟨29, true, (325777/1000000)⟩, ⟨24, true, (175919/500000)⟩, ⟨137, true, (58429/500000)⟩, ⟨479, true, (40009/200000)⟩, ⟨489, true, (77021/500000)⟩, ⟨57, true, (33621/250000)⟩, ⟨269, true, (16491/125000)⟩, ⟨357, true, (2517/25000)⟩, ⟨589, true, (38691/250000)⟩, ⟨578, true, (12613/100000)⟩, ⟨358, true, (12919/125000)⟩, ⟨123, true, (142951/1000000)⟩, ⟨168, true, (319799/1000000)⟩, ⟨389, true, (167121/500000)⟩, ⟨256, true, (47219/125000)⟩, ⟨59, true, (213133/500000)⟩, ⟨49, true, (213643/500000)⟩, ⟨38, true, (72179/500000)⟩, ⟨278, true, (2018/15625)⟩, ⟨237, true, (3281/31250)⟩, ⟨167, true, (133799/1000000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 34, 39, 43, 46, 49, 53, 54, 61, 63, 64, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [41, 38, 90, 93, 99, 29, 37], ⟨236, true, (104683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [59, 31, 41, 94, 35, 77, 23], ⟨469, true, (15157/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [60, 32, 42, 95, 35, 76, 28], ⟨569, true, (30271/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [58, 7, 16, 88, 69, 62, 94], ⟨79, false, (551677/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,5, false⟩, [58, 15, 16, 89, 73, 37], ⟨57, false, (81429/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [59, 16, 17, 90, 92, 33, 36], ⟨378, true, (12497/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [59, 48, 18, 42, 90, 36, 79], ⟨167, true, (133941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [58, 28, 87, 15, 106, 26, 25], ⟨27, true, (164143/1000000)⟩⟩]
def state61 : List Endpoint := [⟨27, true, (164143/1000000)⟩, ⟨167, true, (133941/1000000)⟩, ⟨378, true, (12497/100000)⟩, ⟨57, false, (81429/200000)⟩, ⟨79, false, (551677/1000000)⟩, ⟨569, true, (30271/125000)⟩, ⟨469, true, (15157/62500)⟩, ⟨236, true, (104683/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [58, 19, 88, 33, 7, 40, 32], ⟨267, true, (35513/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [54, 80, 36, 18, 83, 82, 57], ⟨179, true, (101849/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [59, 81, 82, 3, 20, 11, 45], ⟨37, true, (47721/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [60, 82, 83, 4, 40, 10, 98], ⟨237, true, (105013/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [61, 83, 84, 5, 56, 15], ⟨278, true, (129201/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,8, true⟩, [62, 84, 85, 6, 88, 28], ⟨578, true, (126147/1000000)⟩⟩, ⟨.polynomial 59, [30, 72], ⟨38, true, (28893/200000)⟩⟩, ⟨.polynomial 62, [7, 38, 100], ⟨25, true, (391627/1000000)⟩⟩]
def state62 : List Endpoint := [⟨25, true, (391627/1000000)⟩, ⟨38, true, (28893/200000)⟩, ⟨578, true, (126147/1000000)⟩, ⟨278, true, (129201/1000000)⟩, ⟨237, true, (105013/1000000)⟩, ⟨37, true, (47721/250000)⟩, ⟨179, true, (101849/1000000)⟩, ⟨267, true, (35513/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 91, [18, 109, 100], ⟨12, true, (17939/62500)⟩⟩, ⟨.polynomial 92, [19, 106, 41], ⟨29, true, (5093/15625)⟩⟩, ⟨.polynomial 63, [7, 113, 26], ⟨34, true, (433023/1000000)⟩⟩, ⟨.polynomial 64, [20, 108, 25], ⟨39, true, (423937/1000000)⟩⟩, ⟨.polynomial 66, [115, 63, 27], ⟨48, true, (401929/1000000)⟩⟩, ⟨.polynomial 67, [117, 110, 19], ⟨49, true, (13391/31250)⟩⟩, ⟨.polynomial 68, [116, 111, 19], ⟨59, true, (53521/125000)⟩⟩, ⟨.polynomial 69, [116, 113, 16], ⟨17, true, (319941/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (319941/1000000)⟩, ⟨59, true, (53521/125000)⟩, ⟨49, true, (13391/31250)⟩, ⟨48, true, (401929/1000000)⟩, ⟨39, true, (423937/1000000)⟩, ⟨34, true, (433023/1000000)⟩, ⟨29, true, (5093/15625)⟩, ⟨12, true, (17939/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 71, [114, 113, 29], ⟨79, true, (70801/200000)⟩⟩, ⟨.polynomial 72, [110, 38, 29], ⟨125, true, (498343/1000000)⟩⟩, ⟨.polynomial 73, [111, 17, 35], ⟨256, true, (11817/31250)⟩⟩, ⟨.polynomial 74, [112, 39, 38], ⟨259, true, (447591/1000000)⟩⟩, ⟨.polynomial 75, [48, 22, 100], ⟨138, true, (83707/250000)⟩⟩, ⟨.polynomial 93, [23, 109, 71], ⟨389, true, (334269/1000000)⟩⟩, ⟨.polynomial 94, [30, 37, 101], ⟨468, true, (345453/1000000)⟩⟩, ⟨.polynomial 76, [40, 17, 102], ⟨568, true, (362239/1000000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (362239/1000000)⟩, ⟨468, true, (345453/1000000)⟩, ⟨389, true, (334269/1000000)⟩, ⟨138, true, (83707/250000)⟩, ⟨259, true, (447591/1000000)⟩, ⟨256, true, (11817/31250)⟩, ⟨125, true, (498343/1000000)⟩, ⟨79, true, (70801/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨568, true, (362239/1000000)⟩, ⟨468, true, (345453/1000000)⟩, ⟨389, true, (334269/1000000)⟩, ⟨138, true, (83707/250000)⟩, ⟨259, true, (447591/1000000)⟩, ⟨256, true, (11817/31250)⟩, ⟨125, true, (498343/1000000)⟩, ⟨79, true, (70801/200000)⟩, ⟨17, true, (319941/1000000)⟩, ⟨59, true, (53521/125000)⟩, ⟨49, true, (13391/31250)⟩, ⟨48, true, (401929/1000000)⟩, ⟨39, true, (423937/1000000)⟩, ⟨34, true, (433023/1000000)⟩, ⟨29, true, (5093/15625)⟩, ⟨12, true, (17939/62500)⟩, ⟨25, true, (391627/1000000)⟩, ⟨38, true, (28893/200000)⟩, ⟨278, true, (129201/1000000)⟩, ⟨237, true, (105013/1000000)⟩, ⟨37, true, (47721/250000)⟩, ⟨179, true, (101849/1000000)⟩, ⟨27, true, (164143/1000000)⟩, ⟨167, true, (133941/1000000)⟩, ⟨378, true, (12497/100000)⟩, ⟨57, false, (81429/200000)⟩, ⟨79, false, (551677/1000000)⟩, ⟨569, true, (30271/125000)⟩, ⟨268, true, (201917/1000000)⟩, ⟨369, true, (98333/500000)⟩, ⟨478, true, (71001/500000)⟩, ⟨13, true, (205093/500000)⟩, ⟨248, true, (130817/1000000)⟩, ⟨15, true, (205093/500000)⟩, ⟨489, true, (77021/500000)⟩, ⟨358, true, (12919/125000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 35, 38, 39, 42, 46, 49, 54, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 77, [23, 69, 68], ⟨168, true, (319941/1000000)⟩⟩, ⟨.polynomial 1, [97, 90, 16, 18, 62], ⟨28, true, (160619/1000000)⟩⟩, ⟨.polynomial 78, [18, 88, 16, 93, 58], ⟨26, true, (20223/200000)⟩⟩, ⟨.polynomial 79, [98, 89, 15, 94, 59], ⟨36, true, (67187/500000)⟩⟩, ⟨.polynomial 4, [100, 45, 19, 88, 68], ⟨123, true, (143009/1000000)⟩⟩, ⟨.polynomial 100, [88, 46, 37, 11, 58], ⟨258, true, (158869/1000000)⟩⟩, ⟨.polynomial 80, [102, 85, 19, 90, 66], ⟨234, true, (6147/62500)⟩⟩, ⟨.polynomial 6, [103, 42, 102, 91, 67], ⟨235, true, (59179/500000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (59179/500000)⟩, ⟨234, true, (6147/62500)⟩, ⟨258, true, (158869/1000000)⟩, ⟨123, true, (143009/1000000)⟩, ⟨36, true, (67187/500000)⟩, ⟨26, true, (20223/200000)⟩, ⟨28, true, (160619/1000000)⟩, ⟨168, true, (319941/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 95, [104, 10, 20, 92, 68], ⟨239, true, (35441/250000)⟩⟩, ⟨.polynomial 7, [89, 12, 88, 87, 58], ⟨358, true, (5169/50000)⟩⟩, ⟨.polynomial 101, [41, 81, 98, 88, 67], ⟨139, true, (33109/250000)⟩⟩, ⟨.polynomial 102, [17, 81, 92, 82, 54], ⟨129, true, (29831/250000)⟩⟩, ⟨.polynomial 16, [21, 46, 97, 86, 70], ⟨589, true, (77839/500000)⟩⟩, ⟨.polynomial 83, [5, 105, 95, 26, 32, 107, 80], ⟨357, true, (100841/1000000)⟩⟩, ⟨.polynomial 103, [95, 23, 84, 30, 2, 105, 71], ⟨269, true, (33083/250000)⟩⟩, ⟨.polynomial 84, [98, 23, 91, 37, 21, 107, 68], ⟨57, true, (67327/500000)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (67327/500000)⟩, ⟨269, true, (33083/250000)⟩, ⟨357, true, (100841/1000000)⟩, ⟨589, true, (77839/500000)⟩, ⟨129, true, (29831/250000)⟩, ⟨139, true, (33109/250000)⟩, ⟨358, true, (5169/50000)⟩, ⟨239, true, (35441/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 96, [91, 23, 3, 108, 90, 56, 41], ⟨489, true, (154551/1000000)⟩⟩, ⟨.polynomial 85, [16, 26, 17, 105, 89, 103, 71], ⟨156, true, (112489/500000)⟩⟩, ⟨.polynomial 27, [110, 22, 25, 101, 28, 100, 84], ⟨479, true, (40103/200000)⟩⟩, ⟨.polynomial 98, [108, 96, 64, 39, 107, 43, 73], ⟨137, true, (116943/1000000)⟩⟩, ⟨.polynomial 99, [103, 88, 56, 48, 102, 21, 62], ⟨247, true, (11903/125000)⟩⟩, ⟨.polynomial 104, [115, 90, 97, 61, 54, 51, 80], ⟨578, true, (126259/1000000)⟩⟩, ⟨.polynomial 34, [44, 114, 1], ⟨24, true, (352367/1000000)⟩⟩, ⟨.polynomial 88, [45, 7, 105], ⟨25, true, (391797/1000000)⟩⟩]
def state67 : List Endpoint := [⟨25, true, (391797/1000000)⟩, ⟨24, true, (352367/1000000)⟩, ⟨578, true, (126259/1000000)⟩, ⟨247, true, (11903/125000)⟩, ⟨137, true, (116943/1000000)⟩, ⟨479, true, (40103/200000)⟩, ⟨156, true, (112489/500000)⟩, ⟨489, true, (154551/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 35, [21, 110, 9], ⟨29, true, (326447/1000000)⟩⟩, ⟨.polynomial 37, [21, 111, 54], ⟨39, true, (10601/25000)⟩⟩, ⟨.polynomial 41, [117, 116, 8], ⟨15, true, (205489/500000)⟩⟩, ⟨.polynomial 49, [7, 51, 96], ⟨138, true, (334913/1000000)⟩⟩, ⟨.polynomial 52, [39, 95], ⟨248, true, (130833/1000000)⟩⟩, ⟨.polynomial 55, [37, 94], ⟨127, true, (92197/500000)⟩⟩, ⟨.polynomial 57, [37, 93], ⟨279, true, (158311/1000000)⟩⟩, ⟨.polynomial 89, [40, 57], ⟨579, true, (49317/250000)⟩⟩]
def state68 : List Endpoint := [⟨579, true, (49317/250000)⟩, ⟨279, true, (158311/1000000)⟩, ⟨127, true, (92197/500000)⟩, ⟨248, true, (130833/1000000)⟩, ⟨138, true, (334913/1000000)⟩, ⟨15, true, (205489/500000)⟩, ⟨39, true, (10601/25000)⟩, ⟨29, true, (326447/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 90, [5], ⟨13, true, (205489/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [100, 12, 125, 55, 124, 38, 77], ⟨567, true, (71589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [100, 116, 18, 56, 47, 27, 114], ⟨347, true, (149443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [101, 117, 19, 57, 46, 6, 110], ⟨478, true, (142021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [101, 117, 126, 33, 10, 27, 25], ⟨369, true, (197009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [102, 118, 127, 34, 44, 6, 58], ⟨679, true, (21009/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [100, 3, 130, 58, 11, 116, 114], ⟨157, true, (1383/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [96, 21, 129, 130, 37, 33, 80], ⟨268, true, (50507/250000)⟩⟩]
def state69 : List Endpoint := [⟨268, true, (50507/250000)⟩, ⟨157, true, (1383/6250)⟩, ⟨679, true, (21009/125000)⟩, ⟨369, true, (197009/1000000)⟩, ⟨478, true, (142021/1000000)⟩, ⟨347, true, (149443/1000000)⟩, ⟨567, true, (71589/500000)⟩, ⟨13, true, (205489/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨268, true, (50507/250000)⟩, ⟨157, true, (1383/6250)⟩, ⟨679, true, (21009/125000)⟩, ⟨369, true, (197009/1000000)⟩, ⟨478, true, (142021/1000000)⟩, ⟨347, true, (149443/1000000)⟩, ⟨567, true, (71589/500000)⟩, ⟨13, true, (205489/500000)⟩, ⟨579, true, (49317/250000)⟩, ⟨279, true, (158311/1000000)⟩, ⟨127, true, (92197/500000)⟩, ⟨248, true, (130833/1000000)⟩, ⟨138, true, (334913/1000000)⟩, ⟨15, true, (205489/500000)⟩, ⟨39, true, (10601/25000)⟩, ⟨29, true, (326447/1000000)⟩, ⟨25, true, (391797/1000000)⟩, ⟨24, true, (352367/1000000)⟩, ⟨578, true, (126259/1000000)⟩, ⟨137, true, (116943/1000000)⟩, ⟨479, true, (40103/200000)⟩, ⟨489, true, (154551/1000000)⟩, ⟨57, true, (67327/500000)⟩, ⟨269, true, (33083/250000)⟩, ⟨357, true, (100841/1000000)⟩, ⟨589, true, (77839/500000)⟩, ⟨358, true, (5169/50000)⟩, ⟨123, true, (143009/1000000)⟩, ⟨168, true, (319941/1000000)⟩, ⟨389, true, (334269/1000000)⟩, ⟨256, true, (11817/31250)⟩, ⟨59, true, (53521/125000)⟩, ⟨49, true, (13391/31250)⟩, ⟨38, true, (28893/200000)⟩, ⟨278, true, (129201/1000000)⟩, ⟨237, true, (105013/1000000)⟩, ⟨167, true, (133941/1000000)⟩, ⟨569, true, (30271/125000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 30, 35, 39, 42, 45, 49, 50, 57, 58, 59, 63, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [58, 37, 88, 93, 16, 15], ⟨26, true, (12651/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [59, 38, 89, 94, 98, 15], ⟨36, true, (33597/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [60, 39, 90, 95, 96, 40, 22], ⟨467, true, (110517/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [43, 39, 92, 95, 101, 30, 38], ⟨236, true, (52349/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [61, 32, 43, 96, 36, 79, 25], ⟨469, true, (243159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [62, 33, 44, 97, 36, 78, 30], ⟨569, true, (15197/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [60, 7, 16, 90, 71, 64, 96], ⟨79, false, (551649/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,5, false⟩, [60, 15, 16, 91, 75, 38], ⟨57, false, (40683/100000)⟩⟩]
def state70 : List Endpoint := [⟨57, false, (40683/100000)⟩, ⟨79, false, (551649/1000000)⟩, ⟨569, true, (15197/62500)⟩, ⟨469, true, (243159/1000000)⟩, ⟨236, true, (52349/500000)⟩, ⟨467, true, (110517/1000000)⟩, ⟨36, true, (33597/250000)⟩, ⟨26, true, (12651/125000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [61, 16, 17, 92, 94, 34, 37], ⟨378, true, (6249/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [61, 50, 18, 43, 92, 37, 81], ⟨167, true, (133989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [60, 30, 89, 15, 108, 27, 25], ⟨27, true, (164409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [60, 19, 90, 35, 7, 41, 34], ⟨267, true, (142171/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [56, 82, 30, 18, 85, 84, 59], ⟨179, true, (50927/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [61, 83, 84, 3, 20, 11, 46], ⟨37, true, (191131/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [62, 84, 85, 4, 41, 10, 100], ⟨237, true, (26257/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [63, 85, 86, 5, 58, 15], ⟨278, true, (129223/1000000)⟩⟩]
def state71 : List Endpoint := [⟨278, true, (129223/1000000)⟩, ⟨237, true, (26257/250000)⟩, ⟨37, true, (191131/1000000)⟩, ⟨179, true, (50927/500000)⟩, ⟨267, true, (142171/1000000)⟩, ⟨27, true, (164409/1000000)⟩, ⟨167, true, (133989/1000000)⟩, ⟨378, true, (6249/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [28, 73], ⟨38, true, (144513/1000000)⟩⟩, ⟨.polynomial 62, [6, 39, 101], ⟨25, true, (392063/1000000)⟩⟩, ⟨.polynomial 91, [17, 110, 101], ⟨12, true, (35901/125000)⟩⟩, ⟨.polynomial 92, [18, 107, 42], ⟨29, true, (16327/50000)⟩⟩, ⟨.polynomial 63, [6, 114, 25], ⟨34, true, (216787/500000)⟩⟩, ⟨.polynomial 64, [19, 109, 24], ⟨39, true, (424397/1000000)⟩⟩, ⟨.polynomial 66, [116, 64, 26], ⟨48, true, (100487/250000)⟩⟩, ⟨.polynomial 67, [118, 111, 18], ⟨49, true, (429159/1000000)⟩⟩]
def state72 : List Endpoint := [⟨49, true, (429159/1000000)⟩, ⟨48, true, (100487/250000)⟩, ⟨39, true, (424397/1000000)⟩, ⟨34, true, (216787/500000)⟩, ⟨29, true, (16327/50000)⟩, ⟨12, true, (35901/125000)⟩, ⟨25, true, (392063/1000000)⟩, ⟨38, true, (144513/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 68, [117, 112, 18], ⟨59, true, (13411/31250)⟩⟩, ⟨.polynomial 69, [117, 114, 15], ⟨17, true, (319989/1000000)⟩⟩, ⟨.polynomial 71, [115, 114, 28], ⟨79, true, (44259/125000)⟩⟩, ⟨.polynomial 72, [111, 37, 28], ⟨125, true, (249337/500000)⟩⟩, ⟨.polynomial 73, [112, 16, 34], ⟨256, true, (378349/1000000)⟩⟩, ⟨.polynomial 74, [113, 38, 37], ⟨259, true, (448579/1000000)⟩⟩, ⟨.polynomial 75, [49, 21, 101], ⟨138, true, (334923/1000000)⟩⟩, ⟨.polynomial 93, [22, 110, 72], ⟨389, true, (334279/1000000)⟩⟩]
def state73 : List Endpoint := [⟨389, true, (334279/1000000)⟩, ⟨138, true, (334923/1000000)⟩, ⟨259, true, (448579/1000000)⟩, ⟨256, true, (378349/1000000)⟩, ⟨125, true, (249337/500000)⟩, ⟨79, true, (44259/125000)⟩, ⟨17, true, (319989/1000000)⟩, ⟨59, true, (13411/31250)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨389, true, (334279/1000000)⟩, ⟨138, true, (334923/1000000)⟩, ⟨259, true, (448579/1000000)⟩, ⟨256, true, (378349/1000000)⟩, ⟨125, true, (249337/500000)⟩, ⟨79, true, (44259/125000)⟩, ⟨17, true, (319989/1000000)⟩, ⟨59, true, (13411/31250)⟩, ⟨49, true, (429159/1000000)⟩, ⟨48, true, (100487/250000)⟩, ⟨39, true, (424397/1000000)⟩, ⟨34, true, (216787/500000)⟩, ⟨29, true, (16327/50000)⟩, ⟨12, true, (35901/125000)⟩, ⟨25, true, (392063/1000000)⟩, ⟨38, true, (144513/1000000)⟩, ⟨278, true, (129223/1000000)⟩, ⟨237, true, (26257/250000)⟩, ⟨37, true, (191131/1000000)⟩, ⟨179, true, (50927/500000)⟩, ⟨27, true, (164409/1000000)⟩, ⟨167, true, (133989/1000000)⟩, ⟨378, true, (6249/50000)⟩, ⟨57, false, (40683/100000)⟩, ⟨79, false, (551649/1000000)⟩, ⟨569, true, (15197/62500)⟩, ⟨467, true, (110517/1000000)⟩, ⟨268, true, (50507/250000)⟩, ⟨369, true, (197009/1000000)⟩, ⟨478, true, (142021/1000000)⟩, ⟨567, true, (71589/500000)⟩, ⟨13, true, (205489/500000)⟩, ⟨248, true, (130833/1000000)⟩, ⟨15, true, (205489/500000)⟩, ⟨578, true, (126259/1000000)⟩, ⟨489, true, (154551/1000000)⟩, ⟨358, true, (5169/50000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 32, 35, 36, 38, 39, 43, 45, 50, 53, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 94, [26, 29, 68], ⟨468, true, (172769/500000)⟩⟩, ⟨.polynomial 76, [31, 35, 69], ⟨568, true, (362437/1000000)⟩⟩, ⟨.polynomial 77, [23, 71, 70], ⟨168, true, (319989/1000000)⟩⟩, ⟨.polynomial 1, [99, 92, 16, 18, 64], ⟨28, true, (4017/25000)⟩⟩, ⟨.polynomial 78, [18, 90, 16, 95, 60], ⟨26, true, (101259/1000000)⟩⟩, ⟨.polynomial 79, [100, 91, 15, 96, 61], ⟨36, true, (67219/500000)⟩⟩, ⟨.polynomial 4, [102, 48, 19, 90, 70], ⟨123, true, (35761/250000)⟩⟩, ⟨.polynomial 100, [90, 49, 39, 11, 60], ⟨258, true, (9933/62500)⟩⟩]
def state74 : List Endpoint := [⟨258, true, (9933/62500)⟩, ⟨123, true, (35761/250000)⟩, ⟨36, true, (67219/500000)⟩, ⟨26, true, (101259/1000000)⟩, ⟨28, true, (4017/25000)⟩, ⟨168, true, (319989/1000000)⟩, ⟨568, true, (362437/1000000)⟩, ⟨468, true, (172769/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 80, [104, 87, 19, 92, 68], ⟨234, true, (19691/200000)⟩⟩, ⟨.polynomial 6, [105, 45, 104, 93, 69], ⟨235, true, (118363/1000000)⟩⟩, ⟨.polynomial 95, [106, 10, 20, 94, 70], ⟨239, true, (35463/250000)⟩⟩, ⟨.polynomial 7, [91, 12, 90, 89, 61], ⟨358, true, (51697/500000)⟩⟩, ⟨.polynomial 101, [43, 83, 100, 90, 69], ⟨139, true, (33137/250000)⟩⟩, ⟨.polynomial 102, [17, 83, 94, 84, 57], ⟨129, true, (119391/1000000)⟩⟩, ⟨.polynomial 16, [21, 49, 99, 88, 72], ⟨589, true, (156119/1000000)⟩⟩, ⟨.polynomial 83, [5, 107, 97, 26, 32, 109, 82], ⟨357, true, (2523/25000)⟩⟩]
def state75 : List Endpoint := [⟨357, true, (2523/25000)⟩, ⟨589, true, (156119/1000000)⟩, ⟨129, true, (119391/1000000)⟩, ⟨139, true, (33137/250000)⟩, ⟨358, true, (51697/500000)⟩, ⟨239, true, (35463/250000)⟩, ⟨235, true, (118363/1000000)⟩, ⟨234, true, (19691/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 103, [97, 23, 86, 30, 2, 107, 73], ⟨269, true, (66271/500000)⟩⟩, ⟨.polynomial 84, [100, 23, 93, 37, 21, 109, 70], ⟨57, true, (26947/200000)⟩⟩, ⟨.polynomial 96, [93, 23, 3, 110, 92, 59, 41], ⟨489, true, (77393/500000)⟩⟩, ⟨.polynomial 85, [16, 26, 17, 107, 91, 105, 73], ⟨156, true, (225381/1000000)⟩⟩, ⟨.polynomial 27, [112, 22, 25, 103, 28, 102, 86], ⟨479, true, (200751/1000000)⟩⟩, ⟨.polynomial 98, [110, 98, 67, 39, 109, 43, 75], ⟨137, true, (116983/1000000)⟩⟩, ⟨.polynomial 99, [105, 90, 59, 49, 104, 21, 65], ⟨247, true, (95251/1000000)⟩⟩, ⟨.polynomial 104, [117, 92, 99, 64, 56, 52, 82], ⟨578, true, (126419/1000000)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (126419/1000000)⟩, ⟨247, true, (95251/1000000)⟩, ⟨137, true, (116983/1000000)⟩, ⟨479, true, (200751/1000000)⟩, ⟨156, true, (225381/1000000)⟩, ⟨489, true, (77393/500000)⟩, ⟨57, true, (26947/200000)⟩, ⟨269, true, (66271/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 34, [44, 116, 1], ⟨24, true, (17633/50000)⟩⟩, ⟨.polynomial 88, [45, 7, 107], ⟨25, true, (24509/62500)⟩⟩, ⟨.polynomial 35, [21, 112, 9], ⟨29, true, (326801/1000000)⟩⟩, ⟨.polynomial 37, [21, 113, 55], ⟨39, true, (424447/1000000)⟩⟩, ⟨.polynomial 41, [119, 118, 8], ⟨15, true, (411381/1000000)⟩⟩, ⟨.polynomial 49, [7, 51, 98], ⟨138, true, (334963/1000000)⟩⟩, ⟨.polynomial 52, [39, 97], ⟨248, true, (130839/1000000)⟩⟩, ⟨.polynomial 55, [37, 96], ⟨127, true, (184421/1000000)⟩⟩]
def state77 : List Endpoint := [⟨127, true, (184421/1000000)⟩, ⟨248, true, (130839/1000000)⟩, ⟨138, true, (334963/1000000)⟩, ⟨15, true, (411381/1000000)⟩, ⟨39, true, (424447/1000000)⟩, ⟨29, true, (326801/1000000)⟩, ⟨25, true, (24509/62500)⟩, ⟨24, true, (17633/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 57, [37, 95], ⟨279, true, (158341/1000000)⟩⟩, ⟨.polynomial 89, [40, 57], ⟨579, true, (197733/1000000)⟩⟩, ⟨.polynomial 90, [5], ⟨13, true, (411381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [102, 12, 127, 55, 126, 38, 80], ⟨567, true, (5729/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [102, 118, 18, 56, 47, 27, 116], ⟨347, true, (18699/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [103, 119, 19, 57, 46, 6, 112], ⟨478, true, (142029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [103, 119, 128, 33, 10, 27, 25], ⟨369, true, (197179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [104, 120, 129, 34, 44, 6, 58], ⟨679, true, (33619/200000)⟩⟩]
def state78 : List Endpoint := [⟨679, true, (33619/200000)⟩, ⟨369, true, (197179/1000000)⟩, ⟨478, true, (142029/1000000)⟩, ⟨347, true, (18699/125000)⟩, ⟨567, true, (5729/40000)⟩, ⟨13, true, (411381/1000000)⟩, ⟨579, true, (197733/1000000)⟩, ⟨279, true, (158341/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨679, true, (33619/200000)⟩, ⟨369, true, (197179/1000000)⟩, ⟨478, true, (142029/1000000)⟩, ⟨347, true, (18699/125000)⟩, ⟨567, true, (5729/40000)⟩, ⟨13, true, (411381/1000000)⟩, ⟨579, true, (197733/1000000)⟩, ⟨279, true, (158341/1000000)⟩, ⟨127, true, (184421/1000000)⟩, ⟨138, true, (334963/1000000)⟩, ⟨15, true, (411381/1000000)⟩, ⟨39, true, (424447/1000000)⟩, ⟨29, true, (326801/1000000)⟩, ⟨25, true, (24509/62500)⟩, ⟨24, true, (17633/50000)⟩, ⟨578, true, (126419/1000000)⟩, ⟨479, true, (200751/1000000)⟩, ⟨156, true, (225381/1000000)⟩, ⟨489, true, (77393/500000)⟩, ⟨57, true, (26947/200000)⟩, ⟨269, true, (66271/500000)⟩, ⟨357, true, (2523/25000)⟩, ⟨589, true, (156119/1000000)⟩, ⟨358, true, (51697/500000)⟩, ⟨258, true, (9933/62500)⟩, ⟨123, true, (35761/250000)⟩, ⟨28, true, (4017/25000)⟩, ⟨168, true, (319989/1000000)⟩, ⟨389, true, (334279/1000000)⟩, ⟨256, true, (378349/1000000)⟩, ⟨59, true, (13411/31250)⟩, ⟨49, true, (429159/1000000)⟩, ⟨38, true, (144513/1000000)⟩, ⟨278, true, (129223/1000000)⟩, ⟨237, true, (26257/250000)⟩, ⟨37, true, (191131/1000000)⟩, ⟨167, true, (133989/1000000)⟩, ⟨569, true, (15197/62500)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨17, false, (246531/500000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨189, true, (137967/1000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 28, 32, 33, 36, 37, 40, 43, 47, 48, 55, 56, 57, 58, 61, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [61, 3, 91, 35, 10, 77, 75], ⟨157, true, (44281/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [58, 18, 90, 91, 27, 25, 44], ⟨268, true, (1263/6250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [58, 39, 87, 92, 15, 14], ⟨26, true, (101307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [59, 40, 88, 93, 97, 14], ⟨36, true, (67223/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [44, 40, 90, 93, 99, 29, 38], ⟨236, true, (104707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [60, 32, 44, 94, 36, 77, 23], ⟨469, true, (60871/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [61, 33, 45, 95, 36, 76, 28], ⟨569, true, (121823/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [59, 13, 14, 88, 90, 30, 35], ⟨378, true, (24997/200000)⟩⟩]
def state79 : List Endpoint := [⟨378, true, (24997/200000)⟩, ⟨569, true, (121823/500000)⟩, ⟨469, true, (60871/250000)⟩, ⟨236, true, (104707/1000000)⟩, ⟨36, true, (67223/500000)⟩, ⟨26, true, (101307/1000000)⟩, ⟨268, true, (1263/6250)⟩, ⟨157, true, (44281/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [59, 49, 15, 41, 88, 35, 77], ⟨167, true, (67003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [59, 25, 85, 12, 104, 23, 21], ⟨27, true, (164549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [59, 16, 86, 31, 5, 39, 30], ⟨267, true, (71117/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [55, 78, 26, 15, 81, 80, 58], ⟨179, true, (101857/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [60, 79, 80, 3, 17, 8, 44], ⟨37, true, (95627/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [61, 80, 81, 4, 56, 11], ⟨278, true, (129233/1000000)⟩⟩, ⟨.polynomial 59, [23, 69], ⟨38, true, (72267/500000)⟩⟩, ⟨.polynomial 62, [5, 34, 96], ⟨25, true, (98071/250000)⟩⟩]
def state80 : List Endpoint := [⟨25, true, (98071/250000)⟩, ⟨38, true, (72267/500000)⟩, ⟨278, true, (129233/1000000)⟩, ⟨37, true, (95627/500000)⟩, ⟨179, true, (101857/1000000)⟩, ⟨267, true, (71117/500000)⟩, ⟨27, true, (164549/1000000)⟩, ⟨167, true, (67003/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨25, true, (98071/250000)⟩, ⟨38, true, (72267/500000)⟩, ⟨278, true, (129233/1000000)⟩, ⟨37, true, (95627/500000)⟩, ⟨179, true, (101857/1000000)⟩, ⟨267, true, (71117/500000)⟩, ⟨27, true, (164549/1000000)⟩, ⟨167, true, (67003/500000)⟩, ⟨378, true, (24997/200000)⟩, ⟨569, true, (121823/500000)⟩, ⟨469, true, (60871/250000)⟩, ⟨36, true, (67223/500000)⟩, ⟨26, true, (101307/1000000)⟩, ⟨157, true, (44281/200000)⟩, ⟨679, true, (33619/200000)⟩, ⟨369, true, (197179/1000000)⟩, ⟨478, true, (142029/1000000)⟩, ⟨347, true, (18699/125000)⟩, ⟨567, true, (5729/40000)⟩, ⟨579, true, (197733/1000000)⟩, ⟨279, true, (158341/1000000)⟩, ⟨127, true, (184421/1000000)⟩, ⟨15, true, (411381/1000000)⟩, ⟨578, true, (126419/1000000)⟩, ⟨479, true, (200751/1000000)⟩, ⟨489, true, (77393/500000)⟩, ⟨269, true, (66271/500000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 31, 32, 34, 36, 54, 55, 57, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 92, [12, 69, 26], ⟨29, true, (326849/1000000)⟩⟩, ⟨.polynomial 63, [4, 76, 18], ⟨34, true, (216923/500000)⟩⟩, ⟨.polynomial 64, [13, 71, 17], ⟨39, true, (3397/8000)⟩⟩, ⟨.polynomial 66, [78, 33, 19], ⟨48, true, (100489/250000)⟩⟩, ⟨.polynomial 67, [80, 73, 14], ⟨49, true, (107371/250000)⟩⟩, ⟨.polynomial 68, [79, 74, 14], ⟨59, true, (214823/500000)⟩⟩, ⟨.polynomial 69, [79, 76, 13], ⟨17, true, (160003/500000)⟩⟩, ⟨.polynomial 71, [77, 76, 21], ⟨79, true, (70819/200000)⟩⟩]
def state81 : List Endpoint := [⟨79, true, (70819/200000)⟩, ⟨17, true, (160003/500000)⟩, ⟨59, true, (214823/500000)⟩, ⟨49, true, (107371/250000)⟩, ⟨48, true, (100489/250000)⟩, ⟨39, true, (3397/8000)⟩, ⟨34, true, (216923/500000)⟩, ⟨29, true, (326849/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 72, [73, 29, 21], ⟨125, true, (249413/500000)⟩⟩, ⟨.polynomial 73, [74, 14, 27], ⟨256, true, (378459/1000000)⟩⟩, ⟨.polynomial 74, [75, 30, 29], ⟨259, true, (224537/500000)⟩⟩, ⟨.polynomial 105, [28, 71, 35], ⟨349, true, (443343/1000000)⟩⟩, ⟨.polynomial 93, [20, 72, 41], ⟨389, true, (83571/250000)⟩⟩, ⟨.polynomial 76, [31, 36, 65], ⟨568, true, (90661/250000)⟩⟩, ⟨.polynomial 77, [21, 67, 66], ⟨168, true, (160003/500000)⟩⟩, ⟨.polynomial 78, [15, 84, 14, 89, 56], ⟨26, true, (101333/1000000)⟩⟩]
def state82 : List Endpoint := [⟨26, true, (101333/1000000)⟩, ⟨168, true, (160003/500000)⟩, ⟨568, true, (90661/250000)⟩, ⟨389, true, (83571/250000)⟩, ⟨349, true, (443343/1000000)⟩, ⟨259, true, (224537/500000)⟩, ⟨256, true, (378459/1000000)⟩, ⟨125, true, (249413/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 79, [94, 85, 13, 90, 57], ⟨36, true, (134471/1000000)⟩⟩, ⟨.polynomial 80, [96, 79, 15, 84, 62], ⟨234, true, (49253/500000)⟩⟩, ⟨.polynomial 95, [97, 5, 15, 85, 63], ⟨239, true, (28379/200000)⟩⟩, ⟨.polynomial 102, [10, 73, 83, 74, 51], ⟨129, true, (59711/500000)⟩⟩, ⟨.polynomial 16, [14, 45, 88, 77, 63], ⟨589, true, (156331/1000000)⟩⟩, ⟨.polynomial 103, [85, 15, 75, 21, 1, 95, 63], ⟨269, true, (132647/1000000)⟩⟩, ⟨.polynomial 84, [88, 15, 81, 28, 13, 97, 60], ⟨57, true, (67387/500000)⟩⟩, ⟨.polynomial 85, [8, 17, 9, 94, 79, 92, 62], ⟨156, true, (28199/125000)⟩⟩]
def state83 : List Endpoint := [⟨156, true, (28199/125000)⟩, ⟨57, true, (67387/500000)⟩, ⟨269, true, (132647/1000000)⟩, ⟨589, true, (156331/1000000)⟩, ⟨129, true, (59711/500000)⟩, ⟨239, true, (28379/200000)⟩, ⟨234, true, (49253/500000)⟩, ⟨36, true, (134471/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 27, [99, 13, 16, 90, 19, 89, 74], ⟨479, true, (200867/1000000)⟩⟩, ⟨.polynomial 106, [91, 85, 52, 6, 90, 13, 60], ⟨247, true, (95291/1000000)⟩⟩, ⟨.polynomial 104, [103, 79, 85, 56, 48, 42, 70], ⟨578, true, (253/2000)⟩⟩, ⟨.polynomial 34, [33, 102, 1], ⟨24, true, (8821/25000)⟩⟩, ⟨.polynomial 88, [34, 5, 93], ⟨25, true, (392323/1000000)⟩⟩, ⟨.polynomial 35, [13, 98, 7], ⟨29, true, (16349/50000)⟩⟩, ⟨.polynomial 37, [13, 99, 45], ⟨39, true, (8493/20000)⟩⟩, ⟨.polynomial 41, [105, 104, 7], ⟨15, true, (51449/125000)⟩⟩]
def state84 : List Endpoint := [⟨15, true, (51449/125000)⟩, ⟨39, true, (8493/20000)⟩, ⟨29, true, (16349/50000)⟩, ⟨25, true, (392323/1000000)⟩, ⟨24, true, (8821/25000)⟩, ⟨578, true, (253/2000)⟩, ⟨247, true, (95291/1000000)⟩, ⟨479, true, (200867/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨15, true, (51449/125000)⟩, ⟨39, true, (8493/20000)⟩, ⟨29, true, (16349/50000)⟩, ⟨25, true, (392323/1000000)⟩, ⟨24, true, (8821/25000)⟩, ⟨578, true, (253/2000)⟩, ⟨247, true, (95291/1000000)⟩, ⟨479, true, (200867/1000000)⟩, ⟨57, true, (67387/500000)⟩, ⟨269, true, (132647/1000000)⟩, ⟨589, true, (156331/1000000)⟩, ⟨234, true, (49253/500000)⟩, ⟨26, true, (101333/1000000)⟩, ⟨168, true, (160003/500000)⟩, ⟨256, true, (378459/1000000)⟩, ⟨79, true, (70819/200000)⟩, ⟨17, true, (160003/500000)⟩, ⟨59, true, (214823/500000)⟩, ⟨48, true, (100489/250000)⟩, ⟨34, true, (216923/500000)⟩, ⟨38, true, (72267/500000)⟩, ⟨278, true, (129233/1000000)⟩, ⟨37, true, (95627/500000)⟩, ⟨179, true, (101857/1000000)⟩, ⟨27, true, (164549/1000000)⟩, ⟨569, true, (121823/500000)⟩, ⟨457, true, (54901/500000)⟩, ⟨68, true, (32477/200000)⟩, ⟨789, true, (116299/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 17, 22, 24, 25, 26, 28, 30, 33, 34, 35, 36, 38, 41, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 52, [18, 45], ⟨248, true, (130841/1000000)⟩⟩, ⟨.polynomial 55, [17, 44], ⟨127, true, (184431/1000000)⟩⟩, ⟨.polynomial 57, [17, 43], ⟨279, true, (158351/1000000)⟩⟩, ⟨.polynomial 90, [3], ⟨13, true, (51449/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [49, 10, 71, 28, 70, 18, 36], ⟨567, true, (143249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [49, 63, 13, 29, 24, 16, 61], ⟨347, true, (29933/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 64, 14, 30, 24, 5, 57], ⟨478, true, (142033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [50, 64, 72, 19, 22, 4, 30], ⟨679, true, (21013/125000)⟩⟩]
def state85 : List Endpoint := [⟨679, true, (21013/125000)⟩, ⟨478, true, (142033/1000000)⟩, ⟨347, true, (29933/200000)⟩, ⟨567, true, (143249/1000000)⟩, ⟨13, true, (51449/125000)⟩, ⟨279, true, (158351/1000000)⟩, ⟨127, true, (184431/1000000)⟩, ⟨248, true, (130841/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [48, 2, 75, 30, 8, 62, 60], ⟨157, true, (221469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [47, 34, 70, 75, 12, 11], ⟨26, true, (101357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [48, 35, 71, 76, 78, 11], ⟨36, true, (67237/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [49, 36, 72, 77, 78, 37, 18], ⟨467, true, (110567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [49, 25, 39, 77, 29, 61, 22], ⟨569, true, (24389/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [48, 41, 10, 34, 70, 26, 61], ⟨167, true, (134011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [48, 21, 67, 8, 83, 18, 16], ⟨27, true, (82311/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,3, false⟩, [48, 61, 62, 1, 11, 4, 35], ⟨37, true, (38263/200000)⟩⟩]
def state86 : List Endpoint := [⟨37, true, (38263/200000)⟩, ⟨27, true, (82311/500000)⟩, ⟨167, true, (134011/1000000)⟩, ⟨569, true, (24389/100000)⟩, ⟨467, true, (110567/1000000)⟩, ⟨36, true, (67237/500000)⟩, ⟨26, true, (101357/1000000)⟩, ⟨157, true, (221469/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨37, true, (38263/200000)⟩, ⟨27, true, (82311/500000)⟩, ⟨167, true, (134011/1000000)⟩, ⟨569, true, (24389/100000)⟩, ⟨467, true, (110567/1000000)⟩, ⟨26, true, (101357/1000000)⟩, ⟨157, true, (221469/1000000)⟩, ⟨679, true, (21013/125000)⟩, ⟨478, true, (142033/1000000)⟩, ⟨347, true, (29933/200000)⟩, ⟨567, true, (143249/1000000)⟩, ⟨127, true, (184431/1000000)⟩, ⟨578, true, (253/2000)⟩, ⟨57, true, (67387/500000)⟩, ⟨269, true, (132647/1000000)⟩, ⟨78, true, (166927/1000000)⟩, ⟨128, true, (460923/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (3343957897/6875000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 21, 24, 25, 45, 46, 47, 52, 54, 55, 58, 59, 62, 63, 64, 65, 66, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 62, [1, 13, 30], ⟨25, true, (98099/250000)⟩⟩, ⟨.polynomial 91, [6, 38, 30], ⟨12, true, (287357/1000000)⟩⟩, ⟨.polynomial 92, [7, 35, 16], ⟨29, true, (81751/250000)⟩⟩, ⟨.polynomial 63, [3, 42, 12], ⟨34, true, (21699/50000)⟩⟩, ⟨.polynomial 66, [43, 19, 12], ⟨48, true, (10049/25000)⟩⟩, ⟨.polynomial 68, [43, 38, 8], ⟨59, true, (42989/100000)⟩⟩, ⟨.polynomial 69, [43, 40, 8], ⟨17, true, (320011/1000000)⟩⟩, ⟨.polynomial 71, [41, 40, 14], ⟨79, true, (44263/125000)⟩⟩]
def state87 : List Endpoint := [⟨79, true, (44263/125000)⟩, ⟨17, true, (320011/1000000)⟩, ⟨59, true, (42989/100000)⟩, ⟨48, true, (10049/25000)⟩, ⟨34, true, (21699/50000)⟩, ⟨29, true, (81751/250000)⟩, ⟨12, true, (287357/1000000)⟩, ⟨25, true, (98099/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 72, [38, 19, 14], ⟨125, true, (4989/10000)⟩⟩, ⟨.polynomial 94, [13, 17, 32], ⟨468, true, (216/625)⟩⟩, ⟨.polynomial 76, [20, 22, 33], ⟨568, true, (362749/1000000)⟩⟩, ⟨.polynomial 77, [13, 35, 34], ⟨168, true, (320011/1000000)⟩⟩, ⟨.polynomial 78, [11, 45, 9, 50, 31], ⟨26, true, (101371/1000000)⟩⟩, ⟨.polynomial 4, [53, 29, 11, 44, 34], ⟨123, true, (143073/1000000)⟩⟩, ⟨.polynomial 102, [5, 39, 43, 40, 31], ⟨129, true, (29859/250000)⟩⟩, ⟨.polynomial 103, [44, 9, 40, 14, 0, 53, 35], ⟨269, true, (132699/1000000)⟩⟩]
def state88 : List Endpoint := [⟨269, true, (132699/1000000)⟩, ⟨129, true, (29859/250000)⟩, ⟨123, true, (143073/1000000)⟩, ⟨26, true, (101371/1000000)⟩, ⟨168, true, (320011/1000000)⟩, ⟨568, true, (362749/1000000)⟩, ⟨468, true, (216/625)⟩, ⟨125, true, (4989/10000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 85, [4, 10, 5, 51, 43, 49, 34], ⟨156, true, (45139/200000)⟩⟩, ⟨.polynomial 107, [4, 54, 46], ⟨12, true, (287371/1000000)⟩⟩, ⟨.polynomial 107, [40, 5, 47], ⟨16, false, (59759/250000)⟩⟩, ⟨.polynomial 35, [6, 52, 3], ⟨29, true, (32707/100000)⟩⟩, ⟨.polynomial 41, [58, 57, 3], ⟨15, true, (82339/200000)⟩⟩, ⟨.polynomial 90, [0], ⟨13, true, (82339/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [44, 51, 59, 9, 0, 8], ⟨136, true, (119041/1000000)⟩⟩]
def state89 : List Endpoint := [⟨136, true, (119041/1000000)⟩, ⟨13, true, (82339/200000)⟩, ⟨15, true, (82339/200000)⟩, ⟨29, true, (32707/100000)⟩, ⟨16, false, (59759/250000)⟩, ⟨12, true, (287371/1000000)⟩, ⟨156, true, (45139/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-32707/100000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-287371/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-21699/50000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-82339/200000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-10049/25000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-42989/100000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-216/625),[])]
def factor12 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((59759/250000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-119041/1000000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-320011/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-166927/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-44263/125000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-320011/1000000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (32707/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((32707/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (287371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((287371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (21699/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((21699/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (82339/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((82339/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (10049/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((10049/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (42989/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((42989/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (216/625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((216/625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (59759/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((59759/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (119041/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((119041/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (320011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((320011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (166927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((166927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (44263/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((44263/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (320011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((320011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((81913/200000),(31657/55000)), ((158277/250000),(108117/125000)), ((630043/1000000),(220/251)), ((158277/250000),(108117/125000)), ((163501/200000),(220/251)), ((69229/500000),(237591/1000000)), ((88279/250000),(500829/1000000)), ((87313/200000),(81403/125000)), ((354611/1000000),(280217/500000)), ((921661/1000000),1), ((93967/500000),(94907/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]

def box0 : Box := [((31/251),(47153/125000)), ((9541/25000),(31657/55000)), ((136687/250000),(220/251)), ((105093/200000),(220/251)), ((529671/1000000),(220/251)), ((77847/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((702049/1000000),1), ((31/251),(94907/200000)), ((31/251),(494063/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(45431/250000)⟩, ⟨1,0,false,(47153/125000)⟩, ⟨1,1,true,(9541/25000)⟩, ⟨1,5,true,(77847/125000)⟩, ⟨2,3,true,(441977/1000000)⟩, ⟨3,2,true,(136687/250000)⟩, ⟨4,3,true,(105093/200000)⟩, ⟨4,11,false,(94907/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((9541/25000),(31657/55000)), ((577621/1000000),(220/251)), ((105093/200000),(220/251)), ((613971/1000000),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((921661/1000000),1), ((31/251),(94907/200000)), ((31/251),(386029/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(79179/100000)⟩, ⟨5,13,true,(163501/200000)⟩, ⟨6,0,false,(36499/200000)⟩, ⟨6,5,true,(163501/200000)⟩, ⟨6,10,true,(921661/1000000)⟩, ⟨7,4,true,(613971/1000000)⟩, ⟨7,12,false,(386029/1000000)⟩, ⟨8,2,true,(577621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((9541/25000),(31657/55000)), ((577621/1000000),(108117/125000)), ((287943/500000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(376429/1000000)), ((88279/250000),(153427/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((921661/1000000),1), ((93967/500000),(94907/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup2 : List Cut := [⟨8,11,true,(93967/500000)⟩, ⟨9,2,false,(108117/125000)⟩, ⟨10,4,true,(158277/250000)⟩, ⟨10,12,false,(91723/250000)⟩, ⟨10,13,true,(237331/250000)⟩, ⟨11,3,true,(287943/500000)⟩, ⟨12,6,false,(376429/1000000)⟩, ⟨13,7,false,(153427/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((81913/200000),(31657/55000)), ((577621/1000000),(108117/125000)), ((287943/500000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((69229/500000),(237591/1000000)), ((88279/250000),(153427/250000)), ((106247/250000),(81403/125000)), ((354611/1000000),(280217/500000)), ((921661/1000000),1), ((93967/500000),(94907/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup3 : List Cut := [⟨14,8,true,(106247/250000)⟩, ⟨15,9,true,(158907/500000)⟩, ⟨16,9,true,(354611/1000000)⟩, ⟨17,9,false,(280217/500000)⟩, ⟨18,6,true,(69229/500000)⟩, ⟨19,8,false,(81403/125000)⟩, ⟨20,1,true,(81913/200000)⟩, ⟨20,6,false,(237591/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨20,7,false,(126019/250000)⟩, ⟨21,8,true,(87313/200000)⟩, ⟨22,7,false,(500829/1000000)⟩, ⟨23,2,true,(158277/250000)⟩, ⟨23,4,false,(108117/125000)⟩, ⟨24,3,true,(630043/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor25.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor25 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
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
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  exact coordinate_false p hbox hs hstate89


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppppp
