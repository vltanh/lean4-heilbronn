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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRmppmp

/-! The scalar contradiction of the HA/CR route Rmppmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmpm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (7,0,4) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((25027101/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((852292258657/43140625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6179221/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((178264973089059/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-519/20000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((6061/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2667413985241/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-83618832089059/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (142902349/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((142902349/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52484861599/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52484861599/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6036568701599/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6036568701599/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (171572834129159/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171572834129159/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 8 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 5 false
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
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,4,1,6⟩
def clause : Clause := [[(-1,[248, 168]), (1,[128, 468]), (-1,[268, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 4 8 9
def clause : Clause := [[(-1,[248, 59]), (-1,[489, 25]), (-1,[289, 45]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (-1,[128, 46]), (1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(-1,[124, 678]), (-1,[148, 267]), (1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(1,[128, 679]), (-1,[189, 267]), (-1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,9)]), (-1,[(8,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(1,[28, 578]), (-1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (1,[58, 246]), (-1,[48, 256])]]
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
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 0 2 1 8
def clause : Clause := [[(-1,[12, 689]), (1,[128, 69]), (-1,[18, 269]), (-1,[28, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,3,8,9⟩
def clause : Clause := [[(1,[236, 689]), (-1,[268, 369]), (-1,[269, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [[(-1,[248, 569]), (-1,[489, 256]), (-1,[289, 456]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 5 4 3 2 0 false (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 8) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 56, 50], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [82, 75, 81, 76, 21], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 2, [86, 62, 84, 64, 8], ⟨24, true, (10349/50000)⟩⟩, ⟨.polynomial 3, [87, 52, 85, 57, 9], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 4, [59, 55, 58, 56, 8], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [85, 50, 82, 53, 29], ⟨358, true, (100491/1000000)⟩⟩, ⟨.polynomial 6, [50, 45, 0, 49, 7], ⟨356, true, (45543/200000)⟩⟩, ⟨.polynomial 7, [4, 43, 83, 67, 18], ⟨48, true, (146803/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (146803/1000000)⟩, ⟨356, true, (45543/200000)⟩, ⟨358, true, (100491/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨24, true, (10349/50000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨178, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 36, 78, 63, 23], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [88, 40, 79, 53, 26], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 10, [72, 53, 5, 57, 23], ⟨146, true, (15749/100000)⟩⟩, ⟨.polynomial 11, [70, 54, 6, 55, 24], ⟨156, true, (32643/250000)⟩⟩, ⟨.polynomial 12, [7, 53, 67, 55, 25], ⟨168, true, (28287/200000)⟩⟩, ⟨.polynomial 13, [68, 44, 4, 45, 21], ⟨189, true, (53527/500000)⟩⟩, ⟨.polynomial 14, [85, 64, 82, 70, 13], ⟨27, true, (111043/1000000)⟩⟩, ⟨.polynomial 15, [75, 47, 70, 51, 22], ⟨148, true, (40299/250000)⟩⟩]
def state1 : List Endpoint := [⟨148, true, (40299/250000)⟩, ⟨27, true, (111043/1000000)⟩, ⟨189, true, (53527/500000)⟩, ⟨168, true, (28287/200000)⟩, ⟨156, true, (32643/250000)⟩, ⟨146, true, (15749/100000)⟩, ⟨139, true, (2279/20000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 46, 65, 52, 23], ⟨489, true, (109507/1000000)⟩⟩, ⟨.polynomial 17, [77, 4, 69, 1, 23], ⟨468, true, (100597/1000000)⟩⟩, ⟨.polynomial 18, [75, 1, 67, 53, 27], ⟨589, true, (54247/500000)⟩⟩, ⟨.polynomial 19, [79, 92, 2, 104, 68, 95, 35], ⟨249, true, (28537/100000)⟩⟩, ⟨.polynomial 20, [4, 103, 75, 95, 80, 92, 30], ⟨68, true, (120343/1000000)⟩⟩, ⟨.polynomial 21, [83, 89, 5, 6, 81, 92, 27], ⟨47, true, (172757/1000000)⟩⟩, ⟨.polynomial 22, [88, 1, 65, 104, 17, 99, 37], ⟨236, true, (117301/1000000)⟩⟩, ⟨.polynomial 23, [71, 79, 60, 88, 67, 84, 26], ⟨257, true, (54309/500000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (54309/500000)⟩, ⟨236, true, (117301/1000000)⟩, ⟨47, true, (172757/1000000)⟩, ⟨68, true, (120343/1000000)⟩, ⟨249, true, (28537/100000)⟩, ⟨589, true, (54247/500000)⟩, ⟨468, true, (100597/1000000)⟩, ⟨489, true, (109507/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [67, 73, 63, 15, 65, 75, 36], ⟨168, true, (39047/250000)⟩⟩, ⟨.polynomial 25, [22, 68, 100, 91, 108, 72, 47], ⟨246, true, (35779/250000)⟩⟩, ⟨.polynomial 26, [76, 105, 94, 92, 108, 68, 27], ⟨27, true, (112813/1000000)⟩⟩, ⟨.polynomial 27, [103, 70, 101, 74, 102, 71, 49], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 28, [2, 18, 79, 75, 8, 71, 41], ⟨469, true, (69779/500000)⟩⟩, ⟨.polynomial 29, [87, 19, 80, 73, 86, 72, 42], ⟨569, true, (130007/1000000)⟩⟩, ⟨.polynomial 30, [82, 20, 79, 73, 81, 71, 43], ⟨689, true, (185277/1000000)⟩⟩, ⟨.polynomial 31, [115, 13, 86, 106, 113, 20, 46], ⟨246, true, (39123/250000)⟩⟩]
def state3 : List Endpoint := [⟨246, true, (39123/250000)⟩, ⟨689, true, (185277/1000000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨469, true, (69779/500000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨27, true, (112813/1000000)⟩, ⟨246, true, (35779/250000)⟩, ⟨168, true, (39047/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 90, 87, 4, 92, 20, 42], ⟨568, true, (207987/1000000)⟩⟩, ⟨.polynomial 33, [95, 60, 17, 86, 93, 62, 39], ⟨467, true, (107463/1000000)⟩⟩, ⟨.polynomial 34, [20, 87, 83, 63, 25, 61, 40], ⟨679, true, (12441/125000)⟩⟩, ⟨.polynomial 35, [83, 103, 111, 73, 115, 68, 59], ⟨578, true, (52031/500000)⟩⟩, ⟨.polynomial 36, [9, 104, 86], ⟨28, true, (298813/1000000)⟩⟩, ⟨.polynomial 37, [115, 15, 83], ⟨34, true, (358757/1000000)⟩⟩, ⟨.polynomial 38, [113, 112, 10], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 39, [114, 108, 10], ⟨49, true, (162779/500000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (162779/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (358757/1000000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨578, true, (52031/500000)⟩, ⟨679, true, (12441/125000)⟩, ⟨467, true, (107463/1000000)⟩, ⟨568, true, (207987/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨49, true, (162779/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (358757/1000000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨578, true, (52031/500000)⟩, ⟨679, true, (12441/125000)⟩, ⟨467, true, (107463/1000000)⟩, ⟨568, true, (207987/1000000)⟩, ⟨246, true, (39123/250000)⟩, ⟨689, true, (185277/1000000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨469, true, (69779/500000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨27, true, (112813/1000000)⟩, ⟨168, true, (39047/250000)⟩, ⟨257, true, (54309/500000)⟩, ⟨236, true, (117301/1000000)⟩, ⟨68, true, (120343/1000000)⟩, ⟨589, true, (54247/500000)⟩, ⟨489, true, (109507/1000000)⟩, ⟨148, true, (40299/250000)⟩, ⟨189, true, (53527/500000)⟩, ⟨146, true, (15749/100000)⟩, ⟨139, true, (2279/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨48, true, (146803/1000000)⟩, ⟨356, true, (45543/200000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24, 26, 29, 30, 31, 32, 33, 35, 36, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 69, 71, 72, 73, 74, 75, 76, 78, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 95, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 115, 118, 120, 123, 124, 125, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 17, 7], ⟨58, true, (42133/100000)⟩⟩, ⟨.polynomial 41, [87, 18, 15], ⟨18, true, (369531/1000000)⟩⟩, ⟨.polynomial 42, [19, 85, 11], ⟨89, true, (19931/50000)⟩⟩, ⟨.polynomial 43, [19, 30, 66], ⟨123, true, (15677/50000)⟩⟩, ⟨.polynomial 44, [12, 74, 15], ⟨249, true, (7781/20000)⟩⟩, ⟨.polynomial 45, [78, 75, 15], ⟨259, true, (316007/1000000)⟩⟩, ⟨.polynomial 46, [21, 75, 10], ⟨258, true, (3821/12500)⟩⟩, ⟨.polynomial 47, [34, 78, 60], ⟨127, true, (289239/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (289239/1000000)⟩, ⟨258, true, (3821/12500)⟩, ⟨259, true, (316007/1000000)⟩, ⟨249, true, (7781/20000)⟩, ⟨123, true, (15677/50000)⟩, ⟨89, true, (19931/50000)⟩, ⟨18, true, (369531/1000000)⟩, ⟨58, true, (42133/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [74, 69, 14], ⟨346, true, (293463/1000000)⟩⟩, ⟨.polynomial 49, [3, 61], ⟨59, true, (52427/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [62, 83, 97, 101, 35, 85, 69], ⟨468, true, (201/1600)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [62, 80, 93, 24, 103, 46], ⟨127, false, (134773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [63, 81, 94, 25, 40, 45], ⟨279, false, (11223/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [64, 82, 95, 26, 14, 91, 72], ⟨457, true, (15439/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [65, 83, 96, 27, 14, 9, 33], ⟨479, true, (193493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [66, 84, 97, 28, 14, 8], ⟨578, true, (30801/250000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (30801/250000)⟩, ⟨479, true, (193493/1000000)⟩, ⟨457, true, (15439/100000)⟩, ⟨279, false, (11223/20000)⟩, ⟨127, false, (134773/250000)⟩, ⟨468, true, (201/1600)⟩, ⟨59, true, (52427/500000)⟩, ⟨346, true, (293463/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,9, false⟩, [67, 85, 98, 29, 6, 10, 34], ⟨579, true, (28277/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [68, 86, 99, 30, 15, 89], ⟨178, true, (180233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [69, 87, 100, 31, 15, 86], ⟨789, true, (185163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [69, 45, 106, 48, 67, 50], ⟨368, false, (123783/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 46, 107, 49, 104, 43, 74], ⟨169, true, (47611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [69, 81, 103, 110, 109, 12, 10], ⟨467, true, (65537/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [69, 34, 109, 110, 24, 112], ⟨36, true, (12493/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [69, 45, 109, 111, 117, 104, 19], ⟨236, true, (14321/100000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (14321/100000)⟩, ⟨36, true, (12493/100000)⟩, ⟨467, true, (65537/500000)⟩, ⟨169, true, (47611/500000)⟩, ⟨368, false, (123783/250000)⟩, ⟨789, true, (185163/1000000)⟩, ⟨178, true, (180233/1000000)⟩, ⟨579, true, (28277/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [70, 46, 110, 112, 37, 100, 16], ⟨267, true, (121381/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [71, 47, 111, 113, 28, 100, 97], ⟨268, true, (334399/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [72, 48, 112, 114, 108, 82, 8], ⟨678, true, (103773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [69, 93, 103, 107, 118, 4, 115], ⟨67, true, (97499/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [16, 81, 3, 55, 103, 48, 84], ⟨468, true, (70221/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [17, 82, 4, 56, 24, 86, 14], ⟨469, true, (163317/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [18, 83, 5, 57, 24, 84, 13], ⟨569, true, (140737/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [19, 84, 6, 58, 99, 52, 12], ⟨689, true, (223267/1000000)⟩⟩]
def state8 : List Endpoint := [⟨689, true, (223267/1000000)⟩, ⟨569, true, (140737/1000000)⟩, ⟨469, true, (163317/1000000)⟩, ⟨468, true, (70221/500000)⟩, ⟨67, true, (97499/1000000)⟩, ⟨678, true, (103773/1000000)⟩, ⟨268, true, (334399/1000000)⟩, ⟨267, true, (121381/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨689, true, (223267/1000000)⟩, ⟨569, true, (140737/1000000)⟩, ⟨469, true, (163317/1000000)⟩, ⟨468, true, (70221/500000)⟩, ⟨67, true, (97499/1000000)⟩, ⟨678, true, (103773/1000000)⟩, ⟨268, true, (334399/1000000)⟩, ⟨267, true, (121381/1000000)⟩, ⟨236, true, (14321/100000)⟩, ⟨36, true, (12493/100000)⟩, ⟨467, true, (65537/500000)⟩, ⟨169, true, (47611/500000)⟩, ⟨368, false, (123783/250000)⟩, ⟨178, true, (180233/1000000)⟩, ⟨578, true, (30801/250000)⟩, ⟨457, true, (15439/100000)⟩, ⟨279, false, (11223/20000)⟩, ⟨127, false, (134773/250000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨58, true, (42133/100000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨679, true, (12441/125000)⟩, ⟨246, true, (39123/250000)⟩, ⟨168, true, (39047/250000)⟩, ⟨257, true, (54309/500000)⟩, ⟨68, true, (120343/1000000)⟩, ⟨589, true, (54247/500000)⟩, ⟨189, true, (53527/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 26, 31, 33, 35, 37, 40, 46, 47, 49, 50, 53, 56, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 119, 120, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [33, 5, 66, 7, 18, 1, 27], ⟨579, true, (75881/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [17, 23, 68, 8, 84, 80, 79], ⟨16, true, (4953/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [34, 2, 69, 8, 70, 31], ⟨126, true, (346/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [35, 3, 70, 9, 39, 33, 55], ⟨156, false, (475589/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [36, 4, 71, 10, 38, 32], ⟨168, false, (38921/100000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [17, 10, 63, 64, 90, 87, 26], ⟨27, true, (131657/1000000)⟩⟩, ⟨.polynomial 50, [26, 56], ⟨245, true, (95813/500000)⟩⟩, ⟨.polynomial 51, [78, 56], ⟨48, true, (9811/50000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (9811/50000)⟩, ⟨245, true, (95813/500000)⟩, ⟨27, true, (131657/1000000)⟩, ⟨168, false, (38921/100000)⟩, ⟨156, false, (475589/1000000)⟩, ⟨126, true, (346/3125)⟩, ⟨16, true, (4953/40000)⟩, ⟨579, true, (75881/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [59, 13], ⟨128, true, (703623/1000000)⟩⟩, ⟨.polynomial 53, [14, 31], ⟨289, true, (710151/1000000)⟩⟩, ⟨.polynomial 54, [4, 87, 76], ⟨28, true, (317657/1000000)⟩⟩, ⟨.polynomial 55, [20, 9, 72], ⟨13, true, (68351/200000)⟩⟩, ⟨.polynomial 56, [10, 16, 63], ⟨17, true, (78581/250000)⟩⟩, ⟨.polynomial 57, [11, 39, 37], ⟨18, true, (100089/250000)⟩⟩, ⟨.polynomial 58, [22, 11, 75], ⟨123, true, (34693/100000)⟩⟩, ⟨.polynomial 59, [38, 82, 17], ⟨249, true, (412809/1000000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (412809/1000000)⟩, ⟨123, true, (34693/100000)⟩, ⟨18, true, (100089/250000)⟩, ⟨17, true, (78581/250000)⟩, ⟨13, true, (68351/200000)⟩, ⟨28, true, (317657/1000000)⟩, ⟨289, true, (710151/1000000)⟩, ⟨128, true, (703623/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [41, 82, 30], ⟨258, true, (162411/500000)⟩⟩, ⟨.polynomial 61, [86, 84, 18], ⟨259, true, (326737/1000000)⟩⟩, ⟨.polynomial 62, [15, 25, 69], ⟨127, true, (325101/1000000)⟩⟩, ⟨.polynomial 0, [53, 0, 85], ⟨178, false, (421229/1000000)⟩⟩, ⟨.polynomial 63, [84, 79, 30], ⟨346, true, (158537/500000)⟩⟩, ⟨.polynomial 64, [81, 79, 34], ⟨138, true, (366233/1000000)⟩⟩, ⟨.polynomial 65, [81, 80, 27], ⟨368, true, (289773/1000000)⟩⟩, ⟨.polynomial 3, [106, 13, 12, 52, 57], ⟨29, true, (115473/1000000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (115473/1000000)⟩, ⟨368, true, (289773/1000000)⟩, ⟨138, true, (366233/1000000)⟩, ⟨346, true, (158537/500000)⟩, ⟨178, false, (421229/1000000)⟩, ⟨127, true, (325101/1000000)⟩, ⟨259, true, (326737/1000000)⟩, ⟨258, true, (162411/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [15, 91, 53, 30, 56], ⟨126, true, (111741/1000000)⟩⟩, ⟨.polynomial 8, [108, 53, 103, 16, 67], ⟨129, true, (801/8000)⟩⟩, ⟨.polynomial 10, [99, 87, 1, 91, 66], ⟨146, true, (164313/1000000)⟩⟩, ⟨.polynomial 11, [97, 88, 2, 89, 67], ⟨156, true, (27479/200000)⟩⟩, ⟨.polynomial 13, [19, 80, 2, 81, 64], ⟨189, true, (6813/62500)⟩⟩, ⟨.polynomial 66, [91, 40, 90, 81, 25], ⟨139, true, (31059/250000)⟩⟩, ⟨.polynomial 67, [5, 7, 36, 91, 25], ⟨236, true, (20387/125000)⟩⟩, ⟨.polynomial 14, [18, 97, 108, 12, 11], ⟨27, true, (141173/1000000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (141173/1000000)⟩, ⟨236, true, (20387/125000)⟩, ⟨139, true, (31059/250000)⟩, ⟨189, true, (6813/62500)⟩, ⟨156, true, (27479/200000)⟩, ⟨146, true, (164313/1000000)⟩, ⟨129, true, (801/8000)⟩, ⟨126, true, (111741/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [51, 98, 109, 15, 81], ⟨578, true, (7903/62500)⟩⟩, ⟨.polynomial 15, [104, 86, 24, 90, 68], ⟨148, true, (162279/1000000)⟩⟩, ⟨.polynomial 16, [105, 61, 24, 91, 69], ⟨489, true, (29139/250000)⟩⟩, ⟨.polynomial 18, [17, 0, 25, 91, 72], ⟨589, true, (118799/1000000)⟩⟩, ⟨.polynomial 69, [112, 34, 101, 118, 21, 117, 74], ⟨36, true, (66213/500000)⟩⟩, ⟨.polynomial 20, [3, 119, 28, 118, 108, 35, 75], ⟨68, true, (131291/1000000)⟩⟩, ⟨.polynomial 70, [58, 44, 95, 120, 30, 107, 81], ⟨246, true, (173599/1000000)⟩⟩, ⟨.polynomial 71, [27, 105, 99, 28, 26, 113, 73], ⟨37, true, (26973/250000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (26973/250000)⟩, ⟨246, true, (173599/1000000)⟩, ⟨68, true, (131291/1000000)⟩, ⟨36, true, (66213/500000)⟩, ⟨589, true, (118799/1000000)⟩, ⟨489, true, (29139/250000)⟩, ⟨148, true, (162279/1000000)⟩, ⟨578, true, (7903/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨37, true, (26973/250000)⟩, ⟨246, true, (173599/1000000)⟩, ⟨68, true, (131291/1000000)⟩, ⟨36, true, (66213/500000)⟩, ⟨589, true, (118799/1000000)⟩, ⟨489, true, (29139/250000)⟩, ⟨148, true, (162279/1000000)⟩, ⟨578, true, (7903/62500)⟩, ⟨27, true, (141173/1000000)⟩, ⟨236, true, (20387/125000)⟩, ⟨139, true, (31059/250000)⟩, ⟨189, true, (6813/62500)⟩, ⟨156, true, (27479/200000)⟩, ⟨146, true, (164313/1000000)⟩, ⟨129, true, (801/8000)⟩, ⟨126, true, (111741/1000000)⟩, ⟨29, true, (115473/1000000)⟩, ⟨368, true, (289773/1000000)⟩, ⟨138, true, (366233/1000000)⟩, ⟨346, true, (158537/500000)⟩, ⟨259, true, (326737/1000000)⟩, ⟨258, true, (162411/500000)⟩, ⟨249, true, (412809/1000000)⟩, ⟨123, true, (34693/100000)⟩, ⟨18, true, (100089/250000)⟩, ⟨17, true, (78581/250000)⟩, ⟨28, true, (317657/1000000)⟩, ⟨289, true, (710151/1000000)⟩, ⟨128, true, (703623/1000000)⟩, ⟨245, true, (95813/500000)⟩, ⟨16, true, (4953/40000)⟩, ⟨579, true, (75881/500000)⟩, ⟨689, true, (223267/1000000)⟩, ⟨468, true, (70221/500000)⟩, ⟨678, true, (103773/1000000)⟩, ⟨268, true, (334399/1000000)⟩, ⟨267, true, (121381/1000000)⟩, ⟨169, true, (47611/500000)⟩, ⟨457, true, (15439/100000)⟩, ⟨127, false, (134773/250000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 38, 39, 40, 43, 45, 46, 47, 51, 55, 57, 60, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [72, 35, 12, 82, 71, 21, 44], ⟨356, true, (131121/500000)⟩⟩, ⟨.polynomial 73, [72, 28, 38, 83, 11, 36, 45], ⟨369, true, (69367/500000)⟩⟩, ⟨.polynomial 74, [74, 79, 73, 22, 1, 16, 51], ⟨156, true, (140643/1000000)⟩⟩, ⟨.polynomial 24, [74, 30, 20, 17, 21, 80, 52], ⟨168, true, (171473/1000000)⟩⟩, ⟨.polynomial 27, [44, 75, 91, 79, 92, 76, 61], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 75, [34, 75, 43, 28, 85, 77, 47], ⟨257, true, (68821/500000)⟩⟩, ⟨.polynomial 28, [7, 16, 83, 81, 28, 77, 56], ⟨469, true, (41371/250000)⟩⟩, ⟨.polynomial 32, [13, 85, 35, 2, 86, 4, 55], ⟨568, true, (224191/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (224191/1000000)⟩, ⟨469, true, (41371/250000)⟩, ⟨257, true, (68821/500000)⟩, ⟨456, true, (25257/125000)⟩, ⟨168, true, (171473/1000000)⟩, ⟨156, true, (140643/1000000)⟩, ⟨369, true, (69367/500000)⟩, ⟨356, true, (131121/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [19, 44, 35, 69, 22, 42, 52], ⟨679, true, (10683/100000)⟩⟩, ⟨.polynomial 76, [99, 41, 33, 86, 35, 46, 53], ⟨69, true, (105137/1000000)⟩⟩, ⟨.polynomial 36, [18, 95, 86], ⟨28, true, (327173/1000000)⟩⟩, ⟨.polynomial 38, [99, 98, 6], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 39, [100, 2, 5], ⟨49, true, (363621/1000000)⟩⟩, ⟨.polynomial 40, [100, 15, 5], ⟨58, true, (224241/500000)⟩⟩, ⟨.polynomial 41, [44, 16, 10], ⟨18, true, (426589/1000000)⟩⟩, ⟨.polynomial 42, [17, 5, 47], ⟨89, true, (91939/200000)⟩⟩]
def state15 : List Endpoint := [⟨89, true, (91939/200000)⟩, ⟨18, true, (426589/1000000)⟩, ⟨58, true, (224241/500000)⟩, ⟨49, true, (363621/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨28, true, (327173/1000000)⟩, ⟨69, true, (105137/1000000)⟩, ⟨679, true, (10683/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 77, [25, 93, 14], ⟨239, true, (39483/100000)⟩⟩, ⟨.polynomial 44, [18, 94, 10], ⟨249, true, (432083/1000000)⟩⟩, ⟨.polynomial 46, [12, 94, 25], ⟨258, true, (35709/100000)⟩⟩, ⟨.polynomial 47, [34, 55, 80], ⟨127, true, (163061/500000)⟩⟩, ⟨.polynomial 78, [35, 64, 16], ⟨268, false, (139029/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [80, 97, 106, 29, 37, 64], ⟨279, false, (139963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [81, 98, 107, 30, 10, 51, 89], ⟨457, true, (39929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [82, 99, 108, 31, 10, 5, 28], ⟨479, true, (26487/125000)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (26487/125000)⟩, ⟨457, true, (39929/250000)⟩, ⟨279, false, (139963/250000)⟩, ⟨268, false, (139029/250000)⟩, ⟨127, true, (163061/500000)⟩, ⟨258, true, (35709/100000)⟩, ⟨249, true, (432083/1000000)⟩, ⟨239, true, (39483/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [83, 100, 109, 32, 10, 5], ⟨578, true, (136517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [84, 101, 110, 33, 10, 53], ⟨178, true, (191533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [85, 102, 111, 34, 10, 53], ⟨789, true, (793/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 26, 114, 30, 113, 37, 89], ⟨169, true, (48157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [84, 96, 113, 28, 116, 47, 61], ⟨467, true, (4331/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [84, 42, 59, 117, 37, 109, 9], ⟨267, true, (8269/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [85, 43, 60, 118, 19, 109, 58], ⟨268, true, (85489/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [86, 44, 61, 119, 116, 95, 5], ⟨678, true, (105169/1000000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (105169/1000000)⟩, ⟨268, true, (85489/250000)⟩, ⟨267, true, (8269/62500)⟩, ⟨467, true, (4331/31250)⟩, ⟨169, true, (48157/500000)⟩, ⟨789, true, (793/4000)⟩, ⟨178, true, (191533/1000000)⟩, ⟨578, true, (136517/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (105169/1000000)⟩, ⟨268, true, (85489/250000)⟩, ⟨267, true, (8269/62500)⟩, ⟨467, true, (4331/31250)⟩, ⟨169, true, (48157/500000)⟩, ⟨789, true, (793/4000)⟩, ⟨178, true, (191533/1000000)⟩, ⟨578, true, (136517/1000000)⟩, ⟨479, true, (26487/125000)⟩, ⟨457, true, (39929/250000)⟩, ⟨279, false, (139963/250000)⟩, ⟨268, false, (139029/250000)⟩, ⟨249, true, (432083/1000000)⟩, ⟨239, true, (39483/100000)⟩, ⟨58, true, (224241/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨28, true, (327173/1000000)⟩, ⟨679, true, (10683/100000)⟩, ⟨257, true, (68821/500000)⟩, ⟨168, true, (171473/1000000)⟩, ⟨156, true, (140643/1000000)⟩, ⟨68, true, (131291/1000000)⟩, ⟨36, true, (66213/500000)⟩, ⟨589, true, (118799/1000000)⟩, ⟨148, true, (162279/1000000)⟩, ⟨189, true, (6813/62500)⟩, ⟨129, true, (801/8000)⟩, ⟨126, true, (111741/1000000)⟩, ⟨259, true, (326737/1000000)⟩, ⟨17, true, (78581/250000)⟩, ⟨289, true, (710151/1000000)⟩, ⟨128, true, (703623/1000000)⟩, ⟨579, true, (75881/500000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 20, 21, 23, 26, 28, 29, 34, 35, 36, 38, 43, 46, 47, 52, 57, 59, 60, 63, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [44, 67, 73, 76, 82, 22, 81], ⟨67, true, (19711/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [34, 55, 3, 28, 73, 25, 58], ⟨468, true, (142089/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [35, 56, 4, 29, 14, 60, 10], ⟨469, true, (8807/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [36, 57, 5, 30, 31, 58, 35], ⟨569, true, (72751/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [37, 58, 6, 31, 34, 29, 9], ⟨689, true, (23121/100000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [16, 5, 74, 7, 33, 1, 28], ⟨579, true, (40647/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 23, 76, 8, 89, 35, 85], ⟨16, true, (25953/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,3, false⟩, [43, 2, 77, 8, 82, 20], ⟨236, true, (81953/500000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (81953/500000)⟩, ⟨16, true, (25953/200000)⟩, ⟨579, true, (40647/250000)⟩, ⟨689, true, (23121/100000)⟩, ⟨569, true, (72751/500000)⟩, ⟨469, true, (8807/50000)⟩, ⟨468, true, (142089/1000000)⟩, ⟨67, true, (19711/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [44, 3, 78, 9, 39, 34], ⟨126, true, (2843/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [45, 4, 79, 10, 48, 43, 64], ⟨156, false, (467663/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [46, 5, 80, 11, 47, 35], ⟨168, false, (5942/15625)⟩⟩, ⟨.polynomial 50, [26, 64], ⟨245, true, (49629/250000)⟩⟩, ⟨.polynomial 52, [66, 12], ⟨128, true, (705019/1000000)⟩⟩, ⟨.polynomial 53, [13, 30], ⟨289, true, (718849/1000000)⟩⟩, ⟨.polynomial 55, [36, 7, 78], ⟨13, true, (355191/1000000)⟩⟩, ⟨.polynomial 56, [8, 14, 69], ⟨17, true, (8033/25000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (8033/25000)⟩, ⟨13, true, (355191/1000000)⟩, ⟨289, true, (718849/1000000)⟩, ⟨128, true, (705019/1000000)⟩, ⟨245, true, (49629/250000)⟩, ⟨168, false, (5942/15625)⟩, ⟨156, false, (467663/1000000)⟩, ⟨126, true, (2843/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [9, 37, 35], ⟨18, true, (432529/1000000)⟩⟩, ⟨.polynomial 58, [9, 8, 81], ⟨123, true, (185313/500000)⟩⟩, ⟨.polynomial 60, [36, 87, 25], ⟨258, true, (367159/1000000)⟩⟩, ⟨.polynomial 61, [90, 89, 15], ⟨259, true, (165751/500000)⟩⟩, ⟨.polynomial 62, [11, 22, 74], ⟨127, true, (21189/62500)⟩⟩, ⟨.polynomial 0, [58, 0, 90], ⟨178, false, (203653/500000)⟩⟩, ⟨.polynomial 63, [89, 84, 25], ⟨346, true, (20287/62500)⟩⟩, ⟨.polynomial 64, [86, 84, 29], ⟨138, true, (377533/1000000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (377533/1000000)⟩, ⟨346, true, (20287/62500)⟩, ⟨178, false, (203653/500000)⟩, ⟨127, true, (21189/62500)⟩, ⟨259, true, (165751/500000)⟩, ⟨258, true, (367159/1000000)⟩, ⟨123, true, (185313/500000)⟩, ⟨18, true, (432529/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [86, 85, 24], ⟨368, true, (291169/1000000)⟩⟩, ⟨.polynomial 3, [108, 11, 41, 51, 62], ⟨29, true, (118679/1000000)⟩⟩, ⟨.polynomial 4, [13, 96, 52, 27, 62], ⟨126, true, (28467/250000)⟩⟩, ⟨.polynomial 8, [110, 52, 106, 14, 72], ⟨129, true, (50269/500000)⟩⟩, ⟨.polynomial 10, [102, 92, 1, 96, 71], ⟨146, true, (8301/50000)⟩⟩, ⟨.polynomial 13, [16, 84, 1, 85, 68], ⟨189, true, (13661/125000)⟩⟩, ⟨.polynomial 66, [95, 34, 94, 85, 20], ⟨139, true, (63789/500000)⟩⟩, ⟨.polynomial 67, [4, 6, 32, 95, 20], ⟨236, true, (170809/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (170809/1000000)⟩, ⟨139, true, (63789/500000)⟩, ⟨189, true, (13661/125000)⟩, ⟨146, true, (8301/50000)⟩, ⟨129, true, (50269/500000)⟩, ⟨126, true, (28467/250000)⟩, ⟨29, true, (118679/1000000)⟩, ⟨368, true, (291169/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 14, [16, 101, 110, 11, 10], ⟨27, true, (18847/125000)⟩⟩, ⟨.polynomial 79, [49, 57, 16, 105, 70], ⟨48, true, (25879/125000)⟩⟩, ⟨.polynomial 68, [48, 103, 112, 15, 86], ⟨578, true, (8639/62500)⟩⟩, ⟨.polynomial 15, [107, 91, 22, 95, 73], ⟨148, true, (40609/250000)⟩⟩, ⟨.polynomial 16, [108, 59, 22, 96, 74], ⟨489, true, (60507/500000)⟩⟩, ⟨.polynomial 18, [17, 0, 23, 96, 77], ⟨589, true, (61021/500000)⟩⟩, ⟨.polynomial 69, [115, 31, 106, 120, 20, 119, 79], ⟨36, true, (136831/1000000)⟩⟩, ⟨.polynomial 20, [3, 121, 26, 120, 111, 32, 80], ⟨68, true, (66673/500000)⟩⟩]
def state22 : List Endpoint := [⟨68, true, (66673/500000)⟩, ⟨36, true, (136831/1000000)⟩, ⟨589, true, (61021/500000)⟩, ⟨489, true, (60507/500000)⟩, ⟨148, true, (40609/250000)⟩, ⟨578, true, (8639/62500)⟩, ⟨48, true, (25879/125000)⟩, ⟨27, true, (18847/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨68, true, (66673/500000)⟩, ⟨36, true, (136831/1000000)⟩, ⟨589, true, (61021/500000)⟩, ⟨489, true, (60507/500000)⟩, ⟨148, true, (40609/250000)⟩, ⟨578, true, (8639/62500)⟩, ⟨48, true, (25879/125000)⟩, ⟨27, true, (18847/125000)⟩, ⟨236, true, (170809/1000000)⟩, ⟨139, true, (63789/500000)⟩, ⟨189, true, (13661/125000)⟩, ⟨146, true, (8301/50000)⟩, ⟨129, true, (50269/500000)⟩, ⟨126, true, (28467/250000)⟩, ⟨29, true, (118679/1000000)⟩, ⟨368, true, (291169/1000000)⟩, ⟨138, true, (377533/1000000)⟩, ⟨346, true, (20287/62500)⟩, ⟨259, true, (165751/500000)⟩, ⟨258, true, (367159/1000000)⟩, ⟨123, true, (185313/500000)⟩, ⟨18, true, (432529/1000000)⟩, ⟨17, true, (8033/25000)⟩, ⟨13, true, (355191/1000000)⟩, ⟨289, true, (718849/1000000)⟩, ⟨128, true, (705019/1000000)⟩, ⟨245, true, (49629/250000)⟩, ⟨16, true, (25953/200000)⟩, ⟨579, true, (40647/250000)⟩, ⟨689, true, (23121/100000)⟩, ⟨469, true, (8807/50000)⟩, ⟨468, true, (142089/1000000)⟩, ⟨678, true, (105169/1000000)⟩, ⟨268, true, (85489/250000)⟩, ⟨267, true, (8269/62500)⟩, ⟨169, true, (48157/500000)⟩, ⟨457, true, (39929/250000)⟩, ⟨45, true, (48507/125000)⟩, ⟨28, true, (327173/1000000)⟩, ⟨156, true, (140643/1000000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 37, 38, 40, 41, 42, 44, 49, 55, 56, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [37, 33, 67, 89, 6, 78, 53], ⟨246, true, (183231/1000000)⟩⟩, ⟨.polynomial 71, [24, 77, 71, 39, 23, 83, 45], ⟨37, true, (11121/100000)⟩⟩, ⟨.polynomial 72, [74, 35, 41, 84, 73, 21, 46], ⟨356, true, (136031/500000)⟩⟩, ⟨.polynomial 73, [74, 27, 38, 85, 12, 36, 47], ⟨369, true, (142299/1000000)⟩⟩, ⟨.polynomial 74, [76, 81, 75, 22, 1, 16, 53], ⟨156, true, (142687/1000000)⟩⟩, ⟨.polynomial 24, [76, 29, 20, 17, 21, 82, 54], ⟨168, true, (10893/62500)⟩⟩, ⟨.polynomial 27, [43, 77, 93, 81, 94, 78, 63], ⟨456, true, (101977/500000)⟩⟩, ⟨.polynomial 75, [33, 77, 43, 27, 87, 79, 49], ⟨257, true, (144799/1000000)⟩⟩]
def state23 : List Endpoint := [⟨257, true, (144799/1000000)⟩, ⟨456, true, (101977/500000)⟩, ⟨168, true, (10893/62500)⟩, ⟨156, true, (142687/1000000)⟩, ⟨369, true, (142299/1000000)⟩, ⟨356, true, (136031/500000)⟩, ⟨37, true, (11121/100000)⟩, ⟨246, true, (183231/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [12, 86, 33, 1, 87, 3, 56], ⟨568, true, (226707/1000000)⟩⟩, ⟨.polynomial 34, [19, 43, 33, 70, 21, 41, 53], ⟨679, true, (4379/40000)⟩⟩, ⟨.polynomial 76, [100, 39, 31, 87, 48, 45, 54], ⟨69, true, (111087/1000000)⟩⟩, ⟨.polynomial 36, [18, 96, 87], ⟨28, true, (42097/125000)⟩⟩, ⟨.polynomial 38, [100, 99, 5], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 39, [101, 2, 43], ⟨49, true, (380227/1000000)⟩⟩, ⟨.polynomial 40, [101, 14, 5], ⟨58, true, (453053/1000000)⟩⟩, ⟨.polynomial 41, [42, 15, 9], ⟨18, true, (437399/1000000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (437399/1000000)⟩, ⟨58, true, (453053/1000000)⟩, ⟨49, true, (380227/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨28, true, (42097/125000)⟩, ⟨69, true, (111087/1000000)⟩, ⟨679, true, (4379/40000)⟩, ⟨568, true, (226707/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [16, 5, 45], ⟨89, true, (475643/1000000)⟩⟩, ⟨.polynomial 44, [16, 94, 47], ⟨249, true, (452371/1000000)⟩⟩, ⟨.polynomial 46, [10, 94, 23], ⟨258, true, (376023/1000000)⟩⟩, ⟨.polynomial 47, [32, 53, 80], ⟨127, true, (84793/250000)⟩⟩, ⟨.polynomial 78, [33, 64, 14], ⟨268, false, (275587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [80, 97, 106, 28, 35, 64], ⟨279, false, (139827/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [81, 98, 107, 29, 9, 48, 89], ⟨457, true, (32241/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [82, 99, 108, 30, 9, 5, 26], ⟨479, true, (27637/125000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (27637/125000)⟩, ⟨457, true, (32241/200000)⟩, ⟨279, false, (139827/250000)⟩, ⟨268, false, (275587/500000)⟩, ⟨127, true, (84793/250000)⟩, ⟨258, true, (376023/1000000)⟩, ⟨249, true, (452371/1000000)⟩, ⟨89, true, (475643/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [83, 100, 109, 31, 9, 5], ⟨578, true, (140501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [84, 101, 110, 32, 9, 50], ⟨178, true, (96801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [85, 102, 111, 33, 9, 50], ⟨789, true, (202427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 24, 114, 28, 113, 36, 89], ⟨169, true, (24167/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [84, 96, 113, 26, 116, 45, 59], ⟨467, true, (140419/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [84, 40, 56, 117, 36, 109, 9], ⟨267, true, (68071/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [85, 41, 57, 118, 18, 109, 55], ⟨268, true, (68871/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [86, 42, 58, 119, 116, 95, 5], ⟨678, true, (4217/40000)⟩⟩]
def state26 : List Endpoint := [⟨678, true, (4217/40000)⟩, ⟨268, true, (68871/200000)⟩, ⟨267, true, (68071/500000)⟩, ⟨467, true, (140419/1000000)⟩, ⟨169, true, (24167/250000)⟩, ⟨789, true, (202427/1000000)⟩, ⟨178, true, (96801/500000)⟩, ⟨578, true, (140501/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨678, true, (4217/40000)⟩, ⟨268, true, (68871/200000)⟩, ⟨267, true, (68071/500000)⟩, ⟨467, true, (140419/1000000)⟩, ⟨169, true, (24167/250000)⟩, ⟨789, true, (202427/1000000)⟩, ⟨178, true, (96801/500000)⟩, ⟨578, true, (140501/1000000)⟩, ⟨479, true, (27637/125000)⟩, ⟨457, true, (32241/200000)⟩, ⟨279, false, (139827/250000)⟩, ⟨268, false, (275587/500000)⟩, ⟨249, true, (452371/1000000)⟩, ⟨58, true, (453053/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨28, true, (42097/125000)⟩, ⟨679, true, (4379/40000)⟩, ⟨257, true, (144799/1000000)⟩, ⟨168, true, (10893/62500)⟩, ⟨156, true, (142687/1000000)⟩, ⟨369, true, (142299/1000000)⟩, ⟨68, true, (66673/500000)⟩, ⟨36, true, (136831/1000000)⟩, ⟨589, true, (61021/500000)⟩, ⟨148, true, (40609/250000)⟩, ⟨236, true, (170809/1000000)⟩, ⟨189, true, (13661/125000)⟩, ⟨129, true, (50269/500000)⟩, ⟨126, true, (28467/250000)⟩, ⟨259, true, (165751/500000)⟩, ⟨17, true, (8033/25000)⟩, ⟨289, true, (718849/1000000)⟩, ⟨128, true, (705019/1000000)⟩, ⟨579, true, (40647/250000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 19, 20, 22, 24, 26, 27, 28, 32, 33, 34, 36, 40, 42, 44, 45, 50, 54, 56, 57, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [45, 68, 74, 77, 83, 22, 82], ⟨67, true, (12397/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [35, 56, 3, 29, 74, 25, 59], ⟨468, true, (71311/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [36, 57, 4, 30, 14, 61, 10], ⟨469, true, (45513/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [37, 58, 5, 31, 32, 59, 36], ⟨569, true, (148843/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [38, 59, 6, 32, 35, 30, 9], ⟨689, true, (234117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [16, 5, 75, 7, 34, 1, 28], ⟨579, true, (41657/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 22, 77, 8, 90, 36, 86], ⟨16, true, (32741/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [44, 2, 78, 8, 39, 34], ⟨126, true, (1786/15625)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (1786/15625)⟩, ⟨16, true, (32741/250000)⟩, ⟨579, true, (41657/250000)⟩, ⟨689, true, (234117/1000000)⟩, ⟨569, true, (148843/1000000)⟩, ⟨469, true, (45513/250000)⟩, ⟨468, true, (71311/500000)⟩, ⟨67, true, (12397/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [45, 3, 79, 9, 45], ⟨268, false, (274689/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [46, 4, 80, 10, 49, 44, 65], ⟨156, false, (232573/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [47, 5, 81, 11, 47], ⟨689, false, (21957/50000)⟩⟩, ⟨.polynomial 50, [25, 65], ⟨245, true, (199487/1000000)⟩⟩, ⟨.polynomial 52, [67, 12], ⟨128, true, (28211/40000)⟩⟩, ⟨.polynomial 53, [13, 29], ⟨289, true, (2887/4000)⟩⟩, ⟨.polynomial 55, [36, 7, 79], ⟨13, true, (72159/200000)⟩⟩, ⟨.polynomial 56, [8, 14, 70], ⟨17, true, (16157/50000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (16157/50000)⟩, ⟨13, true, (72159/200000)⟩, ⟨289, true, (2887/4000)⟩, ⟨128, true, (28211/40000)⟩, ⟨245, true, (199487/1000000)⟩, ⟨689, false, (21957/50000)⟩, ⟨156, false, (232573/500000)⟩, ⟨268, false, (274689/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [9, 37, 34], ⟨18, true, (219299/500000)⟩⟩, ⟨.polynomial 58, [42, 9, 82], ⟨123, true, (378113/1000000)⟩⟩, ⟨.polynomial 60, [35, 88, 25], ⟨258, true, (3783/10000)⟩⟩, ⟨.polynomial 61, [91, 90, 15], ⟨259, true, (334843/1000000)⟩⟩, ⟨.polynomial 62, [12, 22, 75], ⟨127, true, (171723/500000)⟩⟩, ⟨.polynomial 0, [59, 0, 91], ⟨178, false, (100721/250000)⟩⟩, ⟨.polynomial 63, [90, 85, 25], ⟨346, true, (326419/1000000)⟩⟩, ⟨.polynomial 64, [87, 85, 29], ⟨138, true, (189801/500000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (189801/500000)⟩, ⟨346, true, (326419/1000000)⟩, ⟨178, false, (100721/250000)⟩, ⟨127, true, (171723/500000)⟩, ⟨259, true, (334843/1000000)⟩, ⟨258, true, (3783/10000)⟩, ⟨123, true, (378113/1000000)⟩, ⟨18, true, (219299/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [87, 86, 24], ⟨368, true, (11657/40000)⟩⟩, ⟨.polynomial 3, [109, 11, 40, 52, 63], ⟨29, true, (15039/125000)⟩⟩, ⟨.polynomial 4, [13, 97, 53, 27, 63], ⟨126, true, (28583/250000)⟩⟩, ⟨.polynomial 8, [111, 53, 107, 14, 73], ⟨129, true, (25151/250000)⟩⟩, ⟨.polynomial 10, [103, 93, 1, 97, 72], ⟨146, true, (166393/1000000)⟩⟩, ⟨.polynomial 13, [16, 85, 1, 86, 69], ⟨189, true, (13667/125000)⟩⟩, ⟨.polynomial 66, [96, 34, 95, 86, 20], ⟨139, true, (128671/1000000)⟩⟩, ⟨.polynomial 80, [32, 51, 102, 6, 20], ⟨236, true, (86651/500000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (86651/500000)⟩, ⟨139, true, (128671/1000000)⟩, ⟨189, true, (13667/125000)⟩, ⟨146, true, (166393/1000000)⟩, ⟨129, true, (25151/250000)⟩, ⟨126, true, (28583/250000)⟩, ⟨29, true, (15039/125000)⟩, ⟨368, true, (11657/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [16, 102, 111, 11, 10], ⟨27, true, (153871/1000000)⟩⟩, ⟨.polynomial 79, [48, 57, 16, 106, 71], ⟨48, true, (21097/100000)⟩⟩, ⟨.polynomial 68, [47, 104, 113, 15, 87], ⟨578, true, (140887/1000000)⟩⟩, ⟨.polynomial 15, [108, 92, 22, 96, 74], ⟨148, true, (32493/200000)⟩⟩, ⟨.polynomial 16, [109, 59, 22, 97, 75], ⟨489, true, (24487/200000)⟩⟩, ⟨.polynomial 18, [17, 0, 23, 97, 78], ⟨589, true, (61677/500000)⟩⟩, ⟨.polynomial 69, [116, 31, 107, 121, 20, 120, 80], ⟨36, true, (138007/1000000)⟩⟩, ⟨.polynomial 20, [3, 122, 26, 121, 112, 32, 81], ⟨68, true, (66879/500000)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (66879/500000)⟩, ⟨36, true, (138007/1000000)⟩, ⟨589, true, (61677/500000)⟩, ⟨489, true, (24487/200000)⟩, ⟨148, true, (32493/200000)⟩, ⟨578, true, (140887/1000000)⟩, ⟨48, true, (21097/100000)⟩, ⟨27, true, (153871/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨68, true, (66879/500000)⟩, ⟨36, true, (138007/1000000)⟩, ⟨589, true, (61677/500000)⟩, ⟨489, true, (24487/200000)⟩, ⟨148, true, (32493/200000)⟩, ⟨578, true, (140887/1000000)⟩, ⟨48, true, (21097/100000)⟩, ⟨27, true, (153871/1000000)⟩, ⟨236, true, (86651/500000)⟩, ⟨139, true, (128671/1000000)⟩, ⟨189, true, (13667/125000)⟩, ⟨146, true, (166393/1000000)⟩, ⟨129, true, (25151/250000)⟩, ⟨126, true, (28583/250000)⟩, ⟨29, true, (15039/125000)⟩, ⟨368, true, (11657/40000)⟩, ⟨138, true, (189801/500000)⟩, ⟨346, true, (326419/1000000)⟩, ⟨259, true, (334843/1000000)⟩, ⟨258, true, (3783/10000)⟩, ⟨123, true, (378113/1000000)⟩, ⟨18, true, (219299/500000)⟩, ⟨17, true, (16157/50000)⟩, ⟨13, true, (72159/200000)⟩, ⟨289, true, (2887/4000)⟩, ⟨128, true, (28211/40000)⟩, ⟨245, true, (199487/1000000)⟩, ⟨268, false, (274689/500000)⟩, ⟨16, true, (32741/250000)⟩, ⟨579, true, (41657/250000)⟩, ⟨689, true, (234117/1000000)⟩, ⟨569, true, (148843/1000000)⟩, ⟨469, true, (45513/250000)⟩, ⟨468, true, (71311/500000)⟩, ⟨678, true, (4217/40000)⟩, ⟨268, true, (68871/200000)⟩, ⟨267, true, (68071/500000)⟩, ⟨169, true, (24167/250000)⟩, ⟨457, true, (32241/200000)⟩, ⟨45, true, (194977/500000)⟩, ⟨28, true, (42097/125000)⟩, ⟨156, true, (142687/1000000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 49, 54, 55, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [39, 35, 69, 91, 6, 80, 55], ⟨246, true, (11591/62500)⟩⟩, ⟨.polynomial 71, [24, 79, 73, 41, 23, 85, 47], ⟨37, true, (113097/1000000)⟩⟩, ⟨.polynomial 72, [76, 37, 43, 86, 75, 21, 48], ⟨356, true, (68759/250000)⟩⟩, ⟨.polynomial 73, [76, 27, 40, 87, 12, 38, 49], ⟨369, true, (143473/1000000)⟩⟩, ⟨.polynomial 74, [78, 83, 77, 22, 1, 16, 55], ⟨156, true, (897/6250)⟩⟩, ⟨.polynomial 24, [78, 29, 20, 17, 21, 84, 56], ⟨168, true, (174961/1000000)⟩⟩, ⟨.polynomial 27, [45, 79, 95, 83, 96, 80, 65], ⟨456, true, (102111/500000)⟩⟩, ⟨.polynomial 75, [33, 79, 45, 27, 89, 81, 51], ⟨257, true, (146909/1000000)⟩⟩]
def state32 : List Endpoint := [⟨257, true, (146909/1000000)⟩, ⟨456, true, (102111/500000)⟩, ⟨168, true, (174961/1000000)⟩, ⟨156, true, (897/6250)⟩, ⟨369, true, (143473/1000000)⟩, ⟨356, true, (68759/250000)⟩, ⟨37, true, (113097/1000000)⟩, ⟨246, true, (11591/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 81, [89, 39, 11, 88, 32, 1, 57], ⟨568, true, (28567/125000)⟩⟩, ⟨.polynomial 34, [19, 45, 33, 72, 21, 43, 55], ⟨679, true, (110343/1000000)⟩⟩, ⟨.polynomial 76, [102, 40, 31, 89, 50, 47, 56], ⟨69, true, (56663/500000)⟩⟩, ⟨.polynomial 36, [18, 98, 89], ⟨28, true, (339871/1000000)⟩⟩, ⟨.polynomial 38, [102, 101, 5], ⟨45, true, (195111/500000)⟩⟩, ⟨.polynomial 39, [103, 2, 45], ⟨49, true, (194189/500000)⟩⟩, ⟨.polynomial 40, [103, 14, 5], ⟨58, true, (227647/500000)⟩⟩, ⟨.polynomial 41, [43, 15, 9], ⟨18, true, (439683/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (439683/1000000)⟩, ⟨58, true, (227647/500000)⟩, ⟨49, true, (194189/500000)⟩, ⟨45, true, (195111/500000)⟩, ⟨28, true, (339871/1000000)⟩, ⟨69, true, (56663/500000)⟩, ⟨679, true, (110343/1000000)⟩, ⟨568, true, (28567/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [16, 5, 46], ⟨89, true, (481201/1000000)⟩⟩, ⟨.polynomial 44, [16, 96, 49], ⟨249, true, (115127/250000)⟩⟩, ⟨.polynomial 46, [10, 96, 23], ⟨258, true, (95199/250000)⟩⟩, ⟨.polynomial 47, [32, 55, 82], ⟨127, true, (171737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [81, 98, 107, 27, 34, 65], ⟨279, false, (69879/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [82, 99, 108, 28, 8, 47, 90], ⟨457, true, (32283/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [83, 100, 109, 29, 8, 4, 25], ⟨479, true, (44959/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [84, 101, 110, 30, 8, 4], ⟨578, true, (141689/1000000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (141689/1000000)⟩, ⟨479, true, (44959/200000)⟩, ⟨457, true, (32283/200000)⟩, ⟨279, false, (69879/125000)⟩, ⟨127, true, (171737/500000)⟩, ⟨258, true, (95199/250000)⟩, ⟨249, true, (115127/250000)⟩, ⟨89, true, (481201/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [85, 102, 111, 31, 8, 49], ⟨178, true, (12127/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [86, 103, 112, 32, 8, 49], ⟨789, true, (10193/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 23, 115, 27, 114, 35, 90], ⟨169, true, (6049/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [85, 97, 114, 25, 117, 44, 60], ⟨467, true, (70493/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [85, 39, 56, 118, 35, 110, 8], ⟨267, true, (68693/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [86, 40, 57, 119, 17, 110, 54], ⟨268, true, (345099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [87, 41, 58, 120, 117, 96, 5], ⟨678, true, (52739/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [84, 107, 113, 116, 122, 32, 121], ⟨67, true, (99341/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (99341/1000000)⟩, ⟨678, true, (52739/500000)⟩, ⟨268, true, (345099/1000000)⟩, ⟨267, true, (68693/500000)⟩, ⟨467, true, (70493/500000)⟩, ⟨169, true, (6049/62500)⟩, ⟨789, true, (10193/50000)⟩, ⟨178, true, (12127/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨67, true, (99341/1000000)⟩, ⟨678, true, (52739/500000)⟩, ⟨268, true, (345099/1000000)⟩, ⟨267, true, (68693/500000)⟩, ⟨467, true, (70493/500000)⟩, ⟨169, true, (6049/62500)⟩, ⟨789, true, (10193/50000)⟩, ⟨178, true, (12127/62500)⟩, ⟨578, true, (141689/1000000)⟩, ⟨479, true, (44959/200000)⟩, ⟨457, true, (32283/200000)⟩, ⟨279, false, (69879/125000)⟩, ⟨249, true, (115127/250000)⟩, ⟨58, true, (227647/500000)⟩, ⟨45, true, (195111/500000)⟩, ⟨28, true, (339871/1000000)⟩, ⟨679, true, (110343/1000000)⟩, ⟨257, true, (146909/1000000)⟩, ⟨168, true, (174961/1000000)⟩, ⟨156, true, (897/6250)⟩, ⟨369, true, (143473/1000000)⟩, ⟨68, true, (66879/500000)⟩, ⟨36, true, (138007/1000000)⟩, ⟨589, true, (61677/500000)⟩, ⟨148, true, (32493/200000)⟩, ⟨236, true, (86651/500000)⟩, ⟨189, true, (13667/125000)⟩, ⟨129, true, (25151/250000)⟩, ⟨126, true, (28583/250000)⟩, ⟨259, true, (334843/1000000)⟩, ⟨17, true, (16157/50000)⟩, ⟨289, true, (2887/4000)⟩, ⟨128, true, (28211/40000)⟩, ⟨268, false, (274689/500000)⟩, ⟨579, true, (41657/250000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 19, 20, 22, 24, 26, 27, 28, 32, 33, 34, 36, 40, 42, 44, 45, 50, 54, 56, 57, 59, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [35, 56, 3, 28, 74, 24, 59], ⟨468, true, (14279/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [36, 57, 4, 29, 13, 61, 10], ⟨469, true, (184351/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [37, 58, 5, 30, 31, 59, 36], ⟨569, true, (2349/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [38, 59, 6, 31, 34, 29, 9], ⟨689, true, (235031/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [37, 5, 75, 7, 33, 1, 27], ⟨579, true, (84263/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 21, 77, 8, 90, 35, 86], ⟨16, true, (26257/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [44, 2, 78, 8, 38, 33], ⟨126, true, (114443/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [45, 3, 79, 9, 45], ⟨268, false, (34279/62500)⟩⟩]
def state36 : List Endpoint := [⟨268, false, (34279/62500)⟩, ⟨126, true, (114443/1000000)⟩, ⟨16, true, (26257/200000)⟩, ⟨579, true, (84263/500000)⟩, ⟨689, true, (235031/1000000)⟩, ⟨569, true, (2349/15625)⟩, ⟨469, true, (184351/1000000)⟩, ⟨468, true, (14279/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [46, 4, 80, 10, 49, 44, 65], ⟨156, false, (232183/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [47, 5, 81, 11, 47], ⟨689, false, (109599/250000)⟩⟩, ⟨.polynomial 50, [24, 65], ⟨245, true, (24953/125000)⟩⟩, ⟨.polynomial 52, [67, 12], ⟨128, true, (44083/62500)⟩⟩, ⟨.polynomial 53, [13, 28], ⟨289, true, (722671/1000000)⟩⟩, ⟨.polynomial 55, [35, 7, 79], ⟨13, true, (90573/250000)⟩⟩, ⟨.polynomial 56, [8, 14, 70], ⟨17, true, (161813/500000)⟩⟩, ⟨.polynomial 57, [9, 36, 33], ⟨18, true, (110001/250000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (110001/250000)⟩, ⟨17, true, (161813/500000)⟩, ⟨13, true, (90573/250000)⟩, ⟨289, true, (722671/1000000)⟩, ⟨128, true, (44083/62500)⟩, ⟨245, true, (24953/125000)⟩, ⟨689, false, (109599/250000)⟩, ⟨156, false, (232183/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 58, [41, 9, 82], ⟨123, true, (76149/200000)⟩⟩, ⟨.polynomial 60, [34, 88, 25], ⟨258, true, (190799/500000)⟩⟩, ⟨.polynomial 61, [91, 90, 15], ⟨259, true, (21021/62500)⟩⟩, ⟨.polynomial 62, [12, 22, 75], ⟨127, true, (344829/1000000)⟩⟩, ⟨.polynomial 0, [59, 0, 91], ⟨178, false, (401501/1000000)⟩⟩, ⟨.polynomial 63, [90, 85, 25], ⟨346, true, (163493/500000)⟩⟩, ⟨.polynomial 64, [87, 85, 29], ⟨138, true, (5938/15625)⟩⟩, ⟨.polynomial 65, [87, 86, 24], ⟨368, true, (145739/500000)⟩⟩]
def state38 : List Endpoint := [⟨368, true, (145739/500000)⟩, ⟨138, true, (5938/15625)⟩, ⟨346, true, (163493/500000)⟩, ⟨178, false, (401501/1000000)⟩, ⟨127, true, (344829/1000000)⟩, ⟨259, true, (21021/62500)⟩, ⟨258, true, (190799/500000)⟩, ⟨123, true, (76149/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 3, [109, 11, 39, 51, 63], ⟨29, true, (120811/1000000)⟩⟩, ⟨.polynomial 4, [13, 97, 52, 27, 63], ⟨126, true, (7153/62500)⟩⟩, ⟨.polynomial 8, [111, 52, 107, 14, 73], ⟨129, true, (100617/1000000)⟩⟩, ⟨.polynomial 10, [103, 93, 1, 97, 72], ⟨146, true, (83243/500000)⟩⟩, ⟨.polynomial 13, [16, 85, 1, 86, 69], ⟨189, true, (54673/500000)⟩⟩, ⟨.polynomial 66, [96, 34, 95, 86, 20], ⟨139, true, (6451/50000)⟩⟩, ⟨.polynomial 80, [32, 50, 102, 6, 20], ⟨236, true, (174773/1000000)⟩⟩, ⟨.polynomial 14, [16, 102, 111, 11, 10], ⟨27, true, (77417/500000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (77417/500000)⟩, ⟨236, true, (174773/1000000)⟩, ⟨139, true, (6451/50000)⟩, ⟨189, true, (54673/500000)⟩, ⟨146, true, (83243/500000)⟩, ⟨129, true, (100617/1000000)⟩, ⟨126, true, (7153/62500)⟩, ⟨29, true, (120811/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 79, [47, 56, 16, 106, 71], ⟨48, true, (13253/62500)⟩⟩, ⟨.polynomial 68, [46, 104, 113, 15, 87], ⟨578, true, (5673/40000)⟩⟩, ⟨.polynomial 15, [108, 92, 22, 96, 74], ⟨148, true, (162471/1000000)⟩⟩, ⟨.polynomial 16, [109, 58, 22, 97, 75], ⟨489, true, (61491/500000)⟩⟩, ⟨.polynomial 18, [17, 0, 23, 97, 78], ⟨589, true, (12387/100000)⟩⟩, ⟨.polynomial 69, [116, 31, 107, 121, 20, 120, 80], ⟨36, true, (138389/1000000)⟩⟩, ⟨.polynomial 20, [3, 122, 26, 121, 112, 32, 81], ⟨68, true, (133867/1000000)⟩⟩, ⟨.polynomial 70, [53, 41, 101, 123, 6, 112, 87], ⟨246, true, (186007/1000000)⟩⟩]
def state40 : List Endpoint := [⟨246, true, (186007/1000000)⟩, ⟨68, true, (133867/1000000)⟩, ⟨36, true, (138389/1000000)⟩, ⟨589, true, (12387/100000)⟩, ⟨489, true, (61491/500000)⟩, ⟨148, true, (162471/1000000)⟩, ⟨578, true, (5673/40000)⟩, ⟨48, true, (13253/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨246, true, (186007/1000000)⟩, ⟨68, true, (133867/1000000)⟩, ⟨36, true, (138389/1000000)⟩, ⟨589, true, (12387/100000)⟩, ⟨489, true, (61491/500000)⟩, ⟨148, true, (162471/1000000)⟩, ⟨578, true, (5673/40000)⟩, ⟨27, true, (77417/500000)⟩, ⟨236, true, (174773/1000000)⟩, ⟨139, true, (6451/50000)⟩, ⟨189, true, (54673/500000)⟩, ⟨146, true, (83243/500000)⟩, ⟨129, true, (100617/1000000)⟩, ⟨126, true, (7153/62500)⟩, ⟨29, true, (120811/1000000)⟩, ⟨368, true, (145739/500000)⟩, ⟨138, true, (5938/15625)⟩, ⟨346, true, (163493/500000)⟩, ⟨259, true, (21021/62500)⟩, ⟨258, true, (190799/500000)⟩, ⟨123, true, (76149/200000)⟩, ⟨18, true, (110001/250000)⟩, ⟨17, true, (161813/500000)⟩, ⟨13, true, (90573/250000)⟩, ⟨289, true, (722671/1000000)⟩, ⟨128, true, (44083/62500)⟩, ⟨245, true, (24953/125000)⟩, ⟨268, false, (34279/62500)⟩, ⟨16, true, (26257/200000)⟩, ⟨579, true, (84263/500000)⟩, ⟨689, true, (235031/1000000)⟩, ⟨569, true, (2349/15625)⟩, ⟨469, true, (184351/1000000)⟩, ⟨468, true, (14279/100000)⟩, ⟨678, true, (52739/500000)⟩, ⟨268, true, (345099/1000000)⟩, ⟨267, true, (68693/500000)⟩, ⟨169, true, (6049/62500)⟩, ⟨457, true, (32283/200000)⟩, ⟨45, true, (195111/500000)⟩, ⟨28, true, (339871/1000000)⟩, ⟨156, true, (897/6250)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 50, 54, 55, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 71, [23, 77, 71, 40, 22, 83, 46], ⟨37, true, (5683/50000)⟩⟩, ⟨.polynomial 72, [74, 36, 42, 84, 73, 20, 47], ⟨356, true, (68991/250000)⟩⟩, ⟨.polynomial 73, [74, 26, 39, 85, 11, 37, 48], ⟨369, true, (28769/200000)⟩⟩, ⟨.polynomial 74, [76, 81, 75, 21, 1, 15, 54], ⟨156, true, (71917/500000)⟩⟩, ⟨.polynomial 24, [76, 28, 19, 16, 20, 82, 55], ⟨168, true, (8757/50000)⟩⟩, ⟨.polynomial 27, [44, 77, 93, 81, 94, 78, 64], ⟨456, true, (204259/1000000)⟩⟩, ⟨.polynomial 75, [32, 77, 44, 26, 87, 79, 50], ⟨257, true, (147499/1000000)⟩⟩, ⟨.polynomial 81, [87, 38, 11, 86, 31, 1, 56], ⟨568, true, (114657/500000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (114657/500000)⟩, ⟨257, true, (147499/1000000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨168, true, (8757/50000)⟩, ⟨156, true, (71917/500000)⟩, ⟨369, true, (28769/200000)⟩, ⟨356, true, (68991/250000)⟩, ⟨37, true, (5683/50000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [18, 44, 32, 70, 20, 42, 54], ⟨679, true, (13827/125000)⟩⟩, ⟨.polynomial 76, [100, 39, 30, 87, 49, 46, 55], ⟨69, true, (56993/500000)⟩⟩, ⟨.polynomial 36, [17, 96, 87], ⟨28, true, (170417/500000)⟩⟩, ⟨.polynomial 38, [100, 99, 5], ⟨45, true, (390259/1000000)⟩⟩, ⟨.polynomial 39, [101, 2, 44], ⟨49, true, (391337/1000000)⟩⟩, ⟨.polynomial 40, [101, 14, 5], ⟨58, true, (456181/1000000)⟩⟩, ⟨.polynomial 41, [42, 15, 9], ⟨18, true, (110073/250000)⟩⟩, ⟨.polynomial 42, [16, 5, 45], ⟨89, true, (120721/250000)⟩⟩]
def state42 : List Endpoint := [⟨89, true, (120721/250000)⟩, ⟨18, true, (110073/250000)⟩, ⟨58, true, (456181/1000000)⟩, ⟨49, true, (391337/1000000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨28, true, (170417/500000)⟩, ⟨69, true, (56993/500000)⟩, ⟨679, true, (13827/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [16, 94, 48], ⟨249, true, (231679/500000)⟩⟩, ⟨.polynomial 46, [10, 94, 23], ⟨258, true, (95581/250000)⟩⟩, ⟨.polynomial 47, [31, 54, 80], ⟨127, true, (172417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [80, 96, 105, 26, 33, 64], ⟨279, false, (558947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [81, 97, 106, 27, 8, 46, 88], ⟨457, true, (40361/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [82, 98, 107, 28, 8, 4, 25], ⟨479, true, (226141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [83, 99, 108, 29, 8, 4], ⟨578, true, (142099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [84, 100, 109, 30, 8, 48], ⟨178, true, (6067/31250)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (6067/31250)⟩, ⟨578, true, (142099/1000000)⟩, ⟨479, true, (226141/1000000)⟩, ⟨457, true, (40361/250000)⟩, ⟨279, false, (558947/1000000)⟩, ⟨127, true, (172417/500000)⟩, ⟨258, true, (95581/250000)⟩, ⟨249, true, (231679/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [85, 101, 110, 31, 8, 48], ⟨789, true, (204301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 23, 113, 27, 112, 34, 88], ⟨169, true, (96821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [84, 95, 112, 25, 115, 43, 59], ⟨467, true, (141161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [84, 38, 55, 116, 34, 108, 8], ⟨267, true, (5511/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [85, 39, 56, 117, 17, 108, 53], ⟨268, true, (172663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [85, 61, 19, 118, 115, 94, 4], ⟨678, true, (52763/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [83, 105, 111, 114, 120, 32, 119], ⟨67, true, (19879/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [73, 93, 3, 44, 111, 36, 96], ⟨468, true, (142841/1000000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (142841/1000000)⟩, ⟨67, true, (19879/200000)⟩, ⟨678, true, (52763/500000)⟩, ⟨268, true, (172663/500000)⟩, ⟨267, true, (5511/40000)⟩, ⟨467, true, (141161/1000000)⟩, ⟨169, true, (96821/1000000)⟩, ⟨789, true, (204301/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨468, true, (142841/1000000)⟩, ⟨67, true, (19879/200000)⟩, ⟨678, true, (52763/500000)⟩, ⟨268, true, (172663/500000)⟩, ⟨267, true, (5511/40000)⟩, ⟨467, true, (141161/1000000)⟩, ⟨169, true, (96821/1000000)⟩, ⟨789, true, (204301/1000000)⟩, ⟨178, true, (6067/31250)⟩, ⟨578, true, (142099/1000000)⟩, ⟨479, true, (226141/1000000)⟩, ⟨457, true, (40361/250000)⟩, ⟨279, false, (558947/1000000)⟩, ⟨249, true, (231679/500000)⟩, ⟨58, true, (456181/1000000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨28, true, (170417/500000)⟩, ⟨679, true, (13827/125000)⟩, ⟨257, true, (147499/1000000)⟩, ⟨168, true, (8757/50000)⟩, ⟨156, true, (71917/500000)⟩, ⟨369, true, (28769/200000)⟩, ⟨68, true, (133867/1000000)⟩, ⟨36, true, (138389/1000000)⟩, ⟨589, true, (12387/100000)⟩, ⟨148, true, (162471/1000000)⟩, ⟨236, true, (174773/1000000)⟩, ⟨189, true, (54673/500000)⟩, ⟨129, true, (100617/1000000)⟩, ⟨126, true, (7153/62500)⟩, ⟨259, true, (21021/62500)⟩, ⟨17, true, (161813/500000)⟩, ⟨289, true, (722671/1000000)⟩, ⟨128, true, (44083/62500)⟩, ⟨268, false, (34279/62500)⟩, ⟨579, true, (84263/500000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 20, 21, 23, 25, 27, 28, 29, 33, 34, 35, 37, 40, 42, 44, 45, 50, 54, 56, 57, 59, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [36, 56, 4, 29, 13, 60, 10], ⟨469, true, (46289/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [37, 57, 5, 30, 31, 58, 36], ⟨569, true, (37753/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [38, 58, 6, 31, 34, 29, 9], ⟨689, true, (23531/100000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [37, 5, 74, 7, 33, 1, 27], ⟨579, true, (169351/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 21, 76, 8, 89, 35, 85], ⟨16, true, (32843/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [44, 2, 77, 8, 38, 33], ⟨126, true, (1431/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [45, 3, 78, 9, 45], ⟨268, false, (109637/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [46, 4, 79, 10, 49, 44, 64], ⟨156, false, (7252/15625)⟩⟩]
def state45 : List Endpoint := [⟨156, false, (7252/15625)⟩, ⟨268, false, (109637/200000)⟩, ⟨126, true, (1431/12500)⟩, ⟨16, true, (32843/250000)⟩, ⟨579, true, (169351/1000000)⟩, ⟨689, true, (23531/100000)⟩, ⟨569, true, (37753/250000)⟩, ⟨469, true, (46289/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [47, 5, 80, 11, 47], ⟨689, false, (438169/1000000)⟩⟩, ⟨.polynomial 52, [65, 11], ⟨128, true, (22043/31250)⟩⟩, ⟨.polynomial 53, [12, 27], ⟨289, true, (45187/62500)⟩⟩, ⟨.polynomial 55, [34, 6, 77], ⟨13, true, (362761/1000000)⟩⟩, ⟨.polynomial 56, [7, 13, 68], ⟨17, true, (323767/1000000)⟩⟩, ⟨.polynomial 57, [8, 35, 32], ⟨18, true, (440379/1000000)⟩⟩, ⟨.polynomial 58, [40, 8, 80], ⟨123, true, (382253/1000000)⟩⟩, ⟨.polynomial 60, [33, 86, 24], ⟨258, true, (191299/500000)⟩⟩]
def state46 : List Endpoint := [⟨258, true, (191299/500000)⟩, ⟨123, true, (382253/1000000)⟩, ⟨18, true, (440379/1000000)⟩, ⟨17, true, (323767/1000000)⟩, ⟨13, true, (362761/1000000)⟩, ⟨289, true, (45187/62500)⟩, ⟨128, true, (22043/31250)⟩, ⟨689, false, (438169/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 61, [89, 88, 14], ⟨259, true, (84253/250000)⟩⟩, ⟨.polynomial 62, [11, 21, 73], ⟨127, true, (69051/200000)⟩⟩, ⟨.polynomial 0, [58, 0, 89], ⟨178, false, (16043/40000)⟩⟩, ⟨.polynomial 63, [88, 83, 24], ⟨346, true, (327161/1000000)⟩⟩, ⟨.polynomial 64, [85, 83, 28], ⟨138, true, (23759/62500)⟩⟩, ⟨.polynomial 65, [85, 84, 23], ⟨368, true, (145763/500000)⟩⟩, ⟨.polynomial 3, [107, 11, 38, 50, 62], ⟨29, true, (120967/1000000)⟩⟩, ⟨.polynomial 4, [13, 95, 51, 26, 62], ⟨126, true, (22897/200000)⟩⟩]
def state47 : List Endpoint := [⟨126, true, (22897/200000)⟩, ⟨29, true, (120967/1000000)⟩, ⟨368, true, (145763/500000)⟩, ⟨138, true, (23759/62500)⟩, ⟨346, true, (327161/1000000)⟩, ⟨178, false, (16043/40000)⟩, ⟨127, true, (69051/200000)⟩, ⟨259, true, (84253/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 82, [110, 86, 39, 8, 73], ⟨245, true, (99977/500000)⟩⟩, ⟨.polynomial 8, [110, 52, 106, 15, 73], ⟨129, true, (6289/62500)⟩⟩, ⟨.polynomial 10, [102, 92, 2, 96, 72], ⟨146, true, (33303/200000)⟩⟩, ⟨.polynomial 13, [17, 84, 1, 85, 69], ⟨189, true, (54677/500000)⟩⟩, ⟨.polynomial 66, [95, 34, 94, 85, 20], ⟨139, true, (16141/125000)⟩⟩, ⟨.polynomial 80, [32, 50, 101, 7, 20], ⟨236, true, (175241/1000000)⟩⟩, ⟨.polynomial 14, [17, 101, 110, 12, 11], ⟨27, true, (15513/100000)⟩⟩, ⟨.polynomial 79, [47, 56, 17, 105, 71], ⟨48, true, (212361/1000000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (212361/1000000)⟩, ⟨27, true, (15513/100000)⟩, ⟨236, true, (175241/1000000)⟩, ⟨139, true, (16141/125000)⟩, ⟨189, true, (54677/500000)⟩, ⟨146, true, (33303/200000)⟩, ⟨129, true, (6289/62500)⟩, ⟨245, true, (99977/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [46, 103, 112, 16, 87], ⟨578, true, (28429/200000)⟩⟩, ⟨.polynomial 15, [107, 91, 23, 95, 74], ⟨148, true, (40619/250000)⟩⟩, ⟨.polynomial 16, [108, 58, 23, 96, 75], ⟨489, true, (15399/125000)⟩⟩, ⟨.polynomial 18, [18, 0, 24, 96, 78], ⟨589, true, (1551/12500)⟩⟩, ⟨.polynomial 69, [115, 31, 106, 120, 21, 119, 80], ⟨36, true, (8661/62500)⟩⟩, ⟨.polynomial 20, [3, 121, 27, 120, 111, 32, 81], ⟨68, true, (1339/10000)⟩⟩, ⟨.polynomial 70, [53, 41, 100, 122, 6, 111, 87], ⟨246, true, (46539/250000)⟩⟩, ⟨.polynomial 71, [27, 110, 104, 55, 26, 116, 79], ⟨37, true, (56917/500000)⟩⟩]
def state49 : List Endpoint := [⟨37, true, (56917/500000)⟩, ⟨246, true, (46539/250000)⟩, ⟨68, true, (1339/10000)⟩, ⟨36, true, (8661/62500)⟩, ⟨589, true, (1551/12500)⟩, ⟨489, true, (15399/125000)⟩, ⟨148, true, (40619/250000)⟩, ⟨578, true, (28429/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨37, true, (56917/500000)⟩, ⟨246, true, (46539/250000)⟩, ⟨68, true, (1339/10000)⟩, ⟨36, true, (8661/62500)⟩, ⟨589, true, (1551/12500)⟩, ⟨489, true, (15399/125000)⟩, ⟨148, true, (40619/250000)⟩, ⟨578, true, (28429/200000)⟩, ⟨27, true, (15513/100000)⟩, ⟨236, true, (175241/1000000)⟩, ⟨139, true, (16141/125000)⟩, ⟨189, true, (54677/500000)⟩, ⟨146, true, (33303/200000)⟩, ⟨129, true, (6289/62500)⟩, ⟨245, true, (99977/500000)⟩, ⟨126, true, (22897/200000)⟩, ⟨29, true, (120967/1000000)⟩, ⟨368, true, (145763/500000)⟩, ⟨138, true, (23759/62500)⟩, ⟨346, true, (327161/1000000)⟩, ⟨259, true, (84253/250000)⟩, ⟨258, true, (191299/500000)⟩, ⟨123, true, (382253/1000000)⟩, ⟨18, true, (440379/1000000)⟩, ⟨17, true, (323767/1000000)⟩, ⟨289, true, (45187/62500)⟩, ⟨128, true, (22043/31250)⟩, ⟨268, false, (109637/200000)⟩, ⟨16, true, (32843/250000)⟩, ⟨579, true, (169351/1000000)⟩, ⟨689, true, (23531/100000)⟩, ⟨569, true, (37753/250000)⟩, ⟨469, true, (46289/250000)⟩, ⟨468, true, (142841/1000000)⟩, ⟨678, true, (52763/500000)⟩, ⟨268, true, (172663/500000)⟩, ⟨267, true, (5511/40000)⟩, ⟨169, true, (96821/1000000)⟩, ⟨457, true, (40361/250000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨28, true, (170417/500000)⟩, ⟨156, true, (71917/500000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 29, 30, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 51, 55, 56, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 72, [73, 35, 41, 83, 72, 21, 46], ⟨356, true, (276253/1000000)⟩⟩, ⟨.polynomial 73, [73, 26, 38, 84, 11, 36, 47], ⟨369, true, (35991/250000)⟩⟩, ⟨.polynomial 74, [75, 80, 74, 22, 1, 15, 53], ⟨156, true, (71979/500000)⟩⟩, ⟨.polynomial 24, [75, 28, 20, 16, 21, 81, 54], ⟨168, true, (175203/1000000)⟩⟩, ⟨.polynomial 27, [43, 76, 92, 80, 93, 77, 63], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 75, [19, 76, 43, 27, 86, 78, 49], ⟨257, true, (9239/62500)⟩⟩, ⟨.polynomial 81, [86, 37, 11, 85, 31, 1, 55], ⟨568, true, (3588/15625)⟩⟩, ⟨.polynomial 34, [18, 43, 32, 69, 20, 41, 53], ⟨679, true, (11071/100000)⟩⟩]
def state50 : List Endpoint := [⟨679, true, (11071/100000)⟩, ⟨568, true, (3588/15625)⟩, ⟨257, true, (9239/62500)⟩, ⟨456, true, (40853/200000)⟩, ⟨168, true, (175203/1000000)⟩, ⟨156, true, (71979/500000)⟩, ⟨369, true, (35991/250000)⟩, ⟨356, true, (276253/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 76, [99, 38, 31, 86, 48, 45, 54], ⟨69, true, (22837/200000)⟩⟩, ⟨.polynomial 36, [17, 95, 86], ⟨28, true, (34113/100000)⟩⟩, ⟨.polynomial 38, [99, 98, 5], ⟨45, true, (78053/200000)⟩⟩, ⟨.polynomial 39, [100, 2, 43], ⟨49, true, (392341/1000000)⟩⟩, ⟨.polynomial 40, [100, 14, 5], ⟨58, true, (114133/250000)⟩⟩, ⟨.polynomial 41, [41, 15, 9], ⟨18, true, (17619/40000)⟩⟩, ⟨.polynomial 42, [16, 5, 44], ⟨89, true, (96679/200000)⟩⟩, ⟨.polynomial 44, [16, 93, 47], ⟨249, true, (58039/125000)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (58039/125000)⟩, ⟨89, true, (96679/200000)⟩, ⟨18, true, (17619/40000)⟩, ⟨58, true, (114133/250000)⟩, ⟨49, true, (392341/1000000)⟩, ⟨45, true, (78053/200000)⟩, ⟨28, true, (34113/100000)⟩, ⟨69, true, (22837/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 46, [10, 93, 23], ⟨258, true, (382969/1000000)⟩⟩, ⟨.polynomial 47, [32, 53, 79], ⟨127, true, (17263/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [79, 95, 104, 26, 34, 63], ⟨279, false, (558921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [80, 96, 105, 27, 8, 33, 87], ⟨457, true, (161501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [81, 97, 106, 28, 8, 4, 25], ⟨479, true, (56653/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [82, 98, 107, 29, 8, 4], ⟨578, true, (142267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [83, 99, 108, 30, 8, 48], ⟨178, true, (24273/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [84, 100, 109, 31, 8, 48], ⟨789, true, (102221/500000)⟩⟩]
def state52 : List Endpoint := [⟨789, true, (102221/500000)⟩, ⟨178, true, (24273/125000)⟩, ⟨578, true, (142267/1000000)⟩, ⟨479, true, (56653/250000)⟩, ⟨457, true, (161501/1000000)⟩, ⟨279, false, (558921/1000000)⟩, ⟨127, true, (17263/50000)⟩, ⟨258, true, (382969/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 23, 112, 27, 111, 34, 87], ⟨169, true, (96833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [83, 94, 111, 25, 114, 44, 58], ⟨467, true, (28243/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [83, 38, 54, 115, 34, 107, 8], ⟨267, true, (27579/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [84, 39, 55, 116, 17, 107, 53], ⟨268, true, (1727/5000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [84, 60, 19, 117, 114, 93, 4], ⟨678, true, (52771/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [82, 104, 110, 113, 119, 32, 118], ⟨67, true, (49711/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [72, 92, 3, 45, 110, 36, 95], ⟨468, true, (71429/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [73, 93, 4, 46, 15, 97, 10], ⟨469, true, (18543/100000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (18543/100000)⟩, ⟨468, true, (71429/500000)⟩, ⟨67, true, (49711/500000)⟩, ⟨678, true, (52771/500000)⟩, ⟨268, true, (1727/5000)⟩, ⟨267, true, (27579/200000)⟩, ⟨467, true, (28243/200000)⟩, ⟨169, true, (96833/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨469, true, (18543/100000)⟩, ⟨468, true, (71429/500000)⟩, ⟨67, true, (49711/500000)⟩, ⟨678, true, (52771/500000)⟩, ⟨268, true, (1727/5000)⟩, ⟨267, true, (27579/200000)⟩, ⟨467, true, (28243/200000)⟩, ⟨169, true, (96833/1000000)⟩, ⟨789, true, (102221/500000)⟩, ⟨178, true, (24273/125000)⟩, ⟨578, true, (142267/1000000)⟩, ⟨457, true, (161501/1000000)⟩, ⟨279, false, (558921/1000000)⟩, ⟨58, true, (114133/250000)⟩, ⟨45, true, (78053/200000)⟩, ⟨28, true, (34113/100000)⟩, ⟨679, true, (11071/100000)⟩, ⟨257, true, (9239/62500)⟩, ⟨168, true, (175203/1000000)⟩, ⟨156, true, (71979/500000)⟩, ⟨369, true, (35991/250000)⟩, ⟨68, true, (1339/10000)⟩, ⟨36, true, (8661/62500)⟩, ⟨589, true, (1551/12500)⟩, ⟨148, true, (40619/250000)⟩, ⟨236, true, (175241/1000000)⟩, ⟨189, true, (54677/500000)⟩, ⟨129, true, (6289/62500)⟩, ⟨126, true, (22897/200000)⟩, ⟨259, true, (84253/250000)⟩, ⟨17, true, (323767/1000000)⟩, ⟨289, true, (45187/62500)⟩, ⟨128, true, (22043/31250)⟩, ⟨268, false, (109637/200000)⟩, ⟨579, true, (169351/1000000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 19, 21, 22, 24, 26, 28, 29, 30, 34, 35, 36, 38, 41, 43, 45, 47, 52, 56, 57, 58, 59, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [35, 55, 5, 28, 29, 56, 34], ⟨569, true, (151309/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [36, 56, 6, 29, 32, 27, 9], ⟨689, true, (235407/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [35, 5, 72, 7, 31, 1, 25], ⟨579, true, (33939/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 19, 74, 8, 87, 33, 83], ⟨16, true, (131397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [42, 2, 75, 8, 36, 31], ⟨126, true, (1789/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [43, 3, 76, 9, 43], ⟨268, false, (68511/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [44, 4, 77, 10, 47, 42, 62], ⟨156, false, (9281/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [45, 5, 78, 11, 45], ⟨689, false, (87619/200000)⟩⟩]
def state54 : List Endpoint := [⟨689, false, (87619/200000)⟩, ⟨156, false, (9281/20000)⟩, ⟨268, false, (68511/125000)⟩, ⟨126, true, (1789/15625)⟩, ⟨16, true, (131397/1000000)⟩, ⟨579, true, (33939/200000)⟩, ⟨689, true, (235407/1000000)⟩, ⟨569, true, (151309/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [63, 11], ⟨128, true, (44087/62500)⟩⟩, ⟨.polynomial 53, [12, 25], ⟨289, true, (361551/500000)⟩⟩, ⟨.polynomial 55, [32, 6, 75], ⟨13, true, (362973/1000000)⟩⟩, ⟨.polynomial 56, [7, 13, 66], ⟨17, true, (323819/1000000)⟩⟩, ⟨.polynomial 57, [8, 33, 30], ⟨18, true, (881/2000)⟩⟩, ⟨.polynomial 58, [38, 8, 78], ⟨123, true, (382737/1000000)⟩⟩, ⟨.polynomial 60, [31, 84, 24], ⟨258, true, (383091/1000000)⟩⟩, ⟨.polynomial 61, [87, 86, 14], ⟨259, true, (337309/1000000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (337309/1000000)⟩, ⟨258, true, (383091/1000000)⟩, ⟨123, true, (382737/1000000)⟩, ⟨18, true, (881/2000)⟩, ⟨17, true, (323819/1000000)⟩, ⟨13, true, (362973/1000000)⟩, ⟨289, true, (361551/500000)⟩, ⟨128, true, (44087/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [11, 21, 71], ⟨127, true, (345391/1000000)⟩⟩, ⟨.polynomial 0, [56, 0, 87], ⟨178, false, (400939/1000000)⟩⟩, ⟨.polynomial 63, [86, 81, 24], ⟨346, true, (65443/200000)⟩⟩, ⟨.polynomial 64, [83, 81, 28], ⟨138, true, (47523/125000)⟩⟩, ⟨.polynomial 65, [83, 82, 23], ⟨368, true, (145771/500000)⟩⟩, ⟨.polynomial 3, [105, 11, 36, 48, 60], ⟨29, true, (60509/500000)⟩⟩, ⟨.polynomial 4, [13, 93, 49, 26, 60], ⟨126, true, (57249/500000)⟩⟩, ⟨.polynomial 82, [108, 84, 37, 8, 71], ⟨245, true, (200177/1000000)⟩⟩]
def state56 : List Endpoint := [⟨245, true, (200177/1000000)⟩, ⟨126, true, (57249/500000)⟩, ⟨29, true, (60509/500000)⟩, ⟨368, true, (145771/500000)⟩, ⟨138, true, (47523/125000)⟩, ⟨346, true, (65443/200000)⟩, ⟨178, false, (400939/1000000)⟩, ⟨127, true, (345391/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 8, [108, 50, 104, 15, 71], ⟨129, true, (100627/1000000)⟩⟩, ⟨.polynomial 10, [100, 90, 2, 94, 70], ⟨146, true, (83263/500000)⟩⟩, ⟨.polynomial 13, [17, 82, 1, 83, 67], ⟨189, true, (27339/250000)⟩⟩, ⟨.polynomial 66, [93, 34, 92, 83, 20], ⟨139, true, (32291/250000)⟩⟩, ⟨.polynomial 80, [32, 48, 99, 7, 20], ⟨236, true, (5481/31250)⟩⟩, ⟨.polynomial 14, [17, 99, 108, 12, 11], ⟨27, true, (77613/500000)⟩⟩, ⟨.polynomial 79, [45, 54, 17, 103, 69], ⟨48, true, (212461/1000000)⟩⟩, ⟨.polynomial 68, [44, 101, 110, 16, 85], ⟨578, true, (8893/62500)⟩⟩]
def state57 : List Endpoint := [⟨578, true, (8893/62500)⟩, ⟨48, true, (212461/1000000)⟩, ⟨27, true, (77613/500000)⟩, ⟨236, true, (5481/31250)⟩, ⟨139, true, (32291/250000)⟩, ⟨189, true, (27339/250000)⟩, ⟨146, true, (83263/500000)⟩, ⟨129, true, (100627/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨578, true, (8893/62500)⟩, ⟨48, true, (212461/1000000)⟩, ⟨27, true, (77613/500000)⟩, ⟨236, true, (5481/31250)⟩, ⟨139, true, (32291/250000)⟩, ⟨189, true, (27339/250000)⟩, ⟨146, true, (83263/500000)⟩, ⟨129, true, (100627/1000000)⟩, ⟨245, true, (200177/1000000)⟩, ⟨126, true, (57249/500000)⟩, ⟨29, true, (60509/500000)⟩, ⟨368, true, (145771/500000)⟩, ⟨138, true, (47523/125000)⟩, ⟨346, true, (65443/200000)⟩, ⟨259, true, (337309/1000000)⟩, ⟨258, true, (383091/1000000)⟩, ⟨123, true, (382737/1000000)⟩, ⟨18, true, (881/2000)⟩, ⟨17, true, (323819/1000000)⟩, ⟨13, true, (362973/1000000)⟩, ⟨289, true, (361551/500000)⟩, ⟨128, true, (44087/62500)⟩, ⟨268, false, (68511/125000)⟩, ⟨16, true, (131397/1000000)⟩, ⟨579, true, (33939/200000)⟩, ⟨689, true, (235407/1000000)⟩, ⟨569, true, (151309/1000000)⟩, ⟨469, true, (18543/100000)⟩, ⟨468, true, (71429/500000)⟩, ⟨678, true, (52771/500000)⟩, ⟨268, true, (1727/5000)⟩, ⟨267, true, (27579/200000)⟩, ⟨169, true, (96833/1000000)⟩, ⟨457, true, (161501/1000000)⟩, ⟨45, true, (78053/200000)⟩, ⟨28, true, (34113/100000)⟩, ⟨156, true, (71979/500000)⟩, ⟨589, true, (1551/12500)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 43, 46, 47, 51, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 15, [75, 59, 21, 63, 43], ⟨148, true, (81239/500000)⟩⟩, ⟨.polynomial 16, [76, 38, 21, 64, 44], ⟨489, true, (30819/250000)⟩⟩, ⟨.polynomial 18, [16, 0, 22, 64, 47], ⟨589, true, (24833/200000)⟩⟩, ⟨.polynomial 69, [82, 26, 74, 87, 19, 86, 49], ⟨36, true, (34659/250000)⟩⟩, ⟨.polynomial 20, [3, 88, 25, 87, 79, 27, 50], ⟨68, true, (13391/100000)⟩⟩, ⟨.polynomial 70, [39, 35, 68, 89, 6, 79, 55], ⟨246, true, (93101/500000)⟩⟩, ⟨.polynomial 71, [25, 78, 72, 41, 24, 83, 48], ⟨37, true, (14237/125000)⟩⟩, ⟨.polynomial 72, [75, 37, 43, 84, 74, 22, 49], ⟨356, true, (17273/62500)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (17273/62500)⟩, ⟨37, true, (14237/125000)⟩, ⟨246, true, (93101/500000)⟩, ⟨68, true, (13391/100000)⟩, ⟨36, true, (34659/250000)⟩, ⟨589, true, (24833/200000)⟩, ⟨489, true, (30819/250000)⟩, ⟨148, true, (81239/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 73, [75, 28, 40, 85, 12, 38, 50], ⟨369, true, (36001/250000)⟩⟩, ⟨.polynomial 74, [77, 82, 76, 23, 1, 16, 56], ⟨156, true, (144011/1000000)⟩⟩, ⟨.polynomial 24, [77, 30, 21, 17, 22, 83, 57], ⟨168, true, (7009/40000)⟩⟩, ⟨.polynomial 27, [45, 78, 93, 82, 94, 79, 65], ⟨456, true, (102133/500000)⟩⟩, ⟨.polynomial 75, [20, 78, 45, 28, 88, 80, 52], ⟨257, true, (73981/500000)⟩⟩, ⟨.polynomial 81, [88, 39, 11, 87, 33, 1, 58], ⟨568, true, (114881/500000)⟩⟩, ⟨.polynomial 34, [19, 45, 34, 71, 21, 43, 56], ⟨679, true, (110741/1000000)⟩⟩, ⟨.polynomial 76, [100, 40, 32, 88, 50, 47, 57], ⟨69, true, (14281/125000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (14281/125000)⟩, ⟨679, true, (110741/1000000)⟩, ⟨568, true, (114881/500000)⟩, ⟨257, true, (73981/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨168, true, (7009/40000)⟩, ⟨156, true, (144011/1000000)⟩, ⟨369, true, (36001/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 36, [18, 96, 88], ⟨28, true, (170613/500000)⟩⟩, ⟨.polynomial 38, [100, 99, 5], ⟨45, true, (195133/500000)⟩⟩, ⟨.polynomial 39, [101, 2, 45], ⟨49, true, (196339/500000)⟩⟩, ⟨.polynomial 40, [101, 14, 5], ⟨58, true, (14271/31250)⟩⟩, ⟨.polynomial 41, [43, 15, 9], ⟨18, true, (110133/250000)⟩⟩, ⟨.polynomial 42, [16, 5, 46], ⟨89, true, (96713/200000)⟩⟩, ⟨.polynomial 44, [16, 95, 49], ⟨249, true, (58079/125000)⟩⟩, ⟨.polynomial 46, [10, 95, 23], ⟨258, true, (1533/4000)⟩⟩]
def state60 : List Endpoint := [⟨258, true, (1533/4000)⟩, ⟨249, true, (58079/125000)⟩, ⟨89, true, (96713/200000)⟩, ⟨18, true, (110133/250000)⟩, ⟨58, true, (14271/31250)⟩, ⟨49, true, (196339/500000)⟩, ⟨45, true, (195133/500000)⟩, ⟨28, true, (170613/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [33, 55, 81], ⟨127, true, (345393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [81, 97, 105, 27, 35, 66], ⟨279, false, (8733/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [82, 98, 106, 28, 7, 3, 24], ⟨479, true, (226779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [83, 99, 107, 29, 7, 3], ⟨578, true, (142339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [84, 100, 108, 30, 7, 49], ⟨178, true, (48549/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [85, 101, 109, 31, 7, 49], ⟨789, true, (20449/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 22, 112, 26, 111, 34, 88], ⟨169, true, (96837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [84, 95, 111, 24, 114, 44, 59], ⟨467, true, (141233/1000000)⟩⟩]
def state61 : List Endpoint := [⟨467, true, (141233/1000000)⟩, ⟨169, true, (96837/1000000)⟩, ⟨789, true, (20449/100000)⟩, ⟨178, true, (48549/250000)⟩, ⟨578, true, (142339/1000000)⟩, ⟨479, true, (226779/1000000)⟩, ⟨279, false, (8733/15625)⟩, ⟨127, true, (345393/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨467, true, (141233/1000000)⟩, ⟨169, true, (96837/1000000)⟩, ⟨789, true, (20449/100000)⟩, ⟨178, true, (48549/250000)⟩, ⟨578, true, (142339/1000000)⟩, ⟨479, true, (226779/1000000)⟩, ⟨279, false, (8733/15625)⟩, ⟨127, true, (345393/1000000)⟩, ⟨249, true, (58079/125000)⟩, ⟨45, true, (195133/500000)⟩, ⟨28, true, (170613/500000)⟩, ⟨69, true, (14281/125000)⟩, ⟨679, true, (110741/1000000)⟩, ⟨257, true, (73981/500000)⟩, ⟨168, true, (7009/40000)⟩, ⟨156, true, (144011/1000000)⟩, ⟨369, true, (36001/250000)⟩, ⟨246, true, (93101/500000)⟩, ⟨68, true, (13391/100000)⟩, ⟨36, true, (34659/250000)⟩, ⟨589, true, (24833/200000)⟩, ⟨148, true, (81239/500000)⟩, ⟨27, true, (77613/500000)⟩, ⟨236, true, (5481/31250)⟩, ⟨189, true, (27339/250000)⟩, ⟨146, true, (83263/500000)⟩, ⟨129, true, (100627/1000000)⟩, ⟨126, true, (57249/500000)⟩, ⟨259, true, (337309/1000000)⟩, ⟨17, true, (323819/1000000)⟩, ⟨289, true, (361551/500000)⟩, ⟨128, true, (44087/62500)⟩, ⟨268, false, (68511/125000)⟩, ⟨16, true, (131397/1000000)⟩, ⟨579, true, (33939/200000)⟩, ⟨469, true, (18543/100000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 16, 17, 19, 21, 22, 23, 26, 27, 28, 29, 31, 34, 35, 37, 38, 39, 41, 46, 50, 52, 53, 54, 55, 56, 59, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [49, 25, 33, 79, 22, 72, 7], ⟨267, true, (68967/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [50, 26, 34, 80, 11, 72, 32], ⟨268, true, (21589/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [50, 37, 13, 81, 78, 58, 4], ⟨678, true, (105547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [48, 69, 75, 77, 83, 22, 82], ⟨67, true, (9943/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [40, 57, 3, 31, 75, 25, 60], ⟨468, true, (8929/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [41, 58, 4, 32, 13, 62, 10], ⟨469, true, (46381/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [42, 59, 5, 33, 34, 60, 40], ⟨569, true, (30287/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [43, 60, 6, 34, 37, 31, 9], ⟨689, true, (2943/12500)⟩⟩]
def state62 : List Endpoint := [⟨689, true, (2943/12500)⟩, ⟨569, true, (30287/200000)⟩, ⟨469, true, (46381/250000)⟩, ⟨468, true, (8929/62500)⟩, ⟨67, true, (9943/100000)⟩, ⟨678, true, (105547/1000000)⟩, ⟨268, true, (21589/62500)⟩, ⟨267, true, (68967/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [40, 5, 76, 7, 36, 1, 28], ⟨579, true, (169837/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 21, 78, 8, 90, 38, 86], ⟨16, true, (131407/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [48, 2, 79, 8, 41, 36], ⟨126, true, (57251/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [49, 3, 80, 9, 49], ⟨268, false, (109611/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [50, 4, 81, 10, 53, 49, 66], ⟨156, false, (18561/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [51, 5, 82, 11, 51], ⟨689, false, (438071/1000000)⟩⟩, ⟨.polynomial 52, [67, 11], ⟨128, true, (705397/1000000)⟩⟩, ⟨.polynomial 53, [12, 27], ⟨289, true, (361569/500000)⟩⟩]
def state63 : List Endpoint := [⟨289, true, (361569/500000)⟩, ⟨128, true, (705397/1000000)⟩, ⟨689, false, (438071/1000000)⟩, ⟨156, false, (18561/40000)⟩, ⟨268, false, (109611/200000)⟩, ⟨126, true, (57251/500000)⟩, ⟨16, true, (131407/1000000)⟩, ⟨579, true, (169837/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [35, 6, 79], ⟨13, true, (363043/1000000)⟩⟩, ⟨.polynomial 56, [7, 13, 70], ⟨17, true, (323837/1000000)⟩⟩, ⟨.polynomial 57, [8, 36, 32], ⟨18, true, (220271/500000)⟩⟩, ⟨.polynomial 58, [42, 8, 82], ⟨123, true, (191447/500000)⟩⟩, ⟨.polynomial 59, [37, 89, 14], ⟨249, true, (232363/500000)⟩⟩, ⟨.polynomial 60, [34, 89, 25], ⟨258, true, (383301/1000000)⟩⟩, ⟨.polynomial 61, [92, 91, 15], ⟨259, true, (67487/200000)⟩⟩, ⟨.polynomial 62, [12, 22, 76], ⟨127, true, (86359/250000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (86359/250000)⟩, ⟨259, true, (67487/200000)⟩, ⟨258, true, (383301/1000000)⟩, ⟨249, true, (232363/500000)⟩, ⟨123, true, (191447/500000)⟩, ⟨18, true, (220271/500000)⟩, ⟨17, true, (323837/1000000)⟩, ⟨13, true, (363043/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 0, [63, 0, 92], ⟨178, false, (200447/500000)⟩⟩, ⟨.polynomial 63, [91, 86, 25], ⟨346, true, (327233/1000000)⟩⟩, ⟨.polynomial 64, [88, 86, 29], ⟨138, true, (95049/250000)⟩⟩, ⟨.polynomial 65, [88, 87, 24], ⟨368, true, (291547/1000000)⟩⟩, ⟨.polynomial 3, [109, 12, 38, 54, 67], ⟨29, true, (24207/200000)⟩⟩, ⟨.polynomial 8, [110, 53, 106, 14, 75], ⟨129, true, (25157/250000)⟩⟩, ⟨.polynomial 13, [15, 84, 0, 85, 71], ⟨189, true, (109357/1000000)⟩⟩, ⟨.polynomial 66, [95, 32, 94, 85, 18], ⟨139, true, (5167/40000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (5167/40000)⟩, ⟨189, true, (109357/1000000)⟩, ⟨129, true, (25157/250000)⟩, ⟨29, true, (24207/200000)⟩, ⟨368, true, (291547/1000000)⟩, ⟨138, true, (95049/250000)⟩, ⟨346, true, (327233/1000000)⟩, ⟨178, false, (200447/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨139, true, (5167/40000)⟩, ⟨189, true, (109357/1000000)⟩, ⟨129, true, (25157/250000)⟩, ⟨29, true, (24207/200000)⟩, ⟨368, true, (291547/1000000)⟩, ⟨138, true, (95049/250000)⟩, ⟨346, true, (327233/1000000)⟩, ⟨178, false, (200447/500000)⟩, ⟨127, true, (86359/250000)⟩, ⟨259, true, (67487/200000)⟩, ⟨258, true, (383301/1000000)⟩, ⟨249, true, (232363/500000)⟩, ⟨123, true, (191447/500000)⟩, ⟨18, true, (220271/500000)⟩, ⟨17, true, (323837/1000000)⟩, ⟨13, true, (363043/1000000)⟩, ⟨289, true, (361569/500000)⟩, ⟨128, true, (705397/1000000)⟩, ⟨689, false, (438071/1000000)⟩, ⟨268, false, (109611/200000)⟩, ⟨126, true, (57251/500000)⟩, ⟨16, true, (131407/1000000)⟩, ⟨579, true, (169837/1000000)⟩, ⟨689, true, (2943/12500)⟩, ⟨469, true, (46381/250000)⟩, ⟨468, true, (8929/62500)⟩, ⟨678, true, (105547/1000000)⟩, ⟨268, true, (21589/62500)⟩, ⟨267, true, (68967/500000)⟩, ⟨169, true, (96837/1000000)⟩, ⟨45, true, (195133/500000)⟩, ⟨28, true, (170613/500000)⟩, ⟨156, true, (144011/1000000)⟩, ⟨369, true, (36001/250000)⟩, ⟨589, true, (24833/200000)⟩, ⟨148, true, (81239/500000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 33, 41, 42, 47, 48, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 80, [27, 33, 69, 4, 18], ⟨236, true, (87721/500000)⟩⟩, ⟨.polynomial 14, [15, 69, 77, 9, 8], ⟨27, true, (77629/500000)⟩⟩, ⟨.polynomial 79, [33, 37, 15, 73, 41], ⟨48, true, (106247/500000)⟩⟩, ⟨.polynomial 15, [74, 58, 20, 62, 43], ⟨148, true, (162479/1000000)⟩⟩, ⟨.polynomial 16, [75, 38, 20, 63, 44], ⟨489, true, (30827/250000)⟩⟩, ⟨.polynomial 18, [14, 0, 21, 63, 47], ⟨589, true, (124199/1000000)⟩⟩, ⟨.polynomial 69, [81, 27, 73, 86, 18, 85, 49], ⟨36, true, (27731/200000)⟩⟩, ⟨.polynomial 20, [3, 87, 24, 86, 78, 28, 50], ⟨68, true, (66957/500000)⟩⟩]
def state66 : List Endpoint := [⟨68, true, (66957/500000)⟩, ⟨36, true, (27731/200000)⟩, ⟨589, true, (124199/1000000)⟩, ⟨489, true, (30827/250000)⟩, ⟨148, true, (162479/1000000)⟩, ⟨48, true, (106247/500000)⟩, ⟨27, true, (77629/500000)⟩, ⟨236, true, (87721/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 70, [38, 35, 67, 88, 5, 78, 55], ⟨246, true, (186217/1000000)⟩⟩, ⟨.polynomial 71, [24, 77, 71, 40, 23, 82, 48], ⟨37, true, (28479/250000)⟩⟩, ⟨.polynomial 72, [74, 37, 42, 83, 73, 20, 49], ⟨356, true, (69103/250000)⟩⟩, ⟨.polynomial 73, [74, 27, 40, 84, 11, 38, 50], ⟨369, true, (144017/1000000)⟩⟩, ⟨.polynomial 83, [79, 81, 75, 23, 18, 14, 56], ⟨146, true, (83273/500000)⟩⟩, ⟨.polynomial 24, [76, 29, 17, 15, 18, 82, 57], ⟨168, true, (2738/15625)⟩⟩, ⟨.polynomial 34, [15, 42, 30, 67, 16, 40, 53], ⟨679, true, (110751/1000000)⟩⟩, ⟨.polynomial 76, [96, 38, 28, 84, 46, 44, 54], ⟨69, true, (114269/1000000)⟩⟩]
def state67 : List Endpoint := [⟨69, true, (114269/1000000)⟩, ⟨679, true, (110751/1000000)⟩, ⟨168, true, (2738/15625)⟩, ⟨146, true, (83273/500000)⟩, ⟨369, true, (144017/1000000)⟩, ⟨356, true, (69103/250000)⟩, ⟨37, true, (28479/250000)⟩, ⟨246, true, (186217/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 36, [14, 92, 84], ⟨28, true, (170629/500000)⟩⟩, ⟨.polynomial 39, [96, 1, 41], ⟨49, true, (392793/1000000)⟩⟩, ⟨.polynomial 41, [39, 10, 4], ⟨18, true, (440553/1000000)⟩⟩, ⟨.polynomial 42, [11, 3, 42], ⟨89, true, (483623/1000000)⟩⟩, ⟨.polynomial 44, [11, 89, 44], ⟨249, true, (464741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [73, 89, 97, 19, 24, 59], ⟨279, false, (558909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [74, 90, 98, 20, 4, 1, 17], ⟨479, true, (113419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [75, 91, 99, 21, 4, 40], ⟨178, true, (971/5000)⟩⟩]
def state68 : List Endpoint := [⟨178, true, (971/5000)⟩, ⟨479, true, (113419/500000)⟩, ⟨279, false, (558909/1000000)⟩, ⟨249, true, (464741/1000000)⟩, ⟨89, true, (483623/1000000)⟩, ⟨18, true, (440553/1000000)⟩, ⟨49, true, (392793/1000000)⟩, ⟨28, true, (170629/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [76, 92, 100, 22, 4, 40], ⟨789, true, (102253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 14, 103, 18, 102, 25, 79], ⟨169, true, (48419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [76, 86, 102, 16, 105, 32, 51], ⟨467, true, (70619/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [76, 14, 48, 106, 25, 99, 35], ⟨267, true, (34487/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [77, 15, 49, 107, 11, 99, 45], ⟨268, true, (345433/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [77, 53, 13, 108, 105, 85, 4], ⟨678, true, (105549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [75, 96, 102, 104, 110, 23, 109], ⟨67, true, (99433/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [67, 84, 3, 51, 102, 27, 87], ⟨468, true, (71433/500000)⟩⟩]
def state69 : List Endpoint := [⟨468, true, (71433/500000)⟩, ⟨67, true, (99433/1000000)⟩, ⟨678, true, (105549/1000000)⟩, ⟨268, true, (345433/1000000)⟩, ⟨267, true, (34487/250000)⟩, ⟨467, true, (70619/500000)⟩, ⟨169, true, (48419/500000)⟩, ⟨789, true, (102253/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨468, true, (71433/500000)⟩, ⟨67, true, (99433/1000000)⟩, ⟨678, true, (105549/1000000)⟩, ⟨268, true, (345433/1000000)⟩, ⟨267, true, (34487/250000)⟩, ⟨467, true, (70619/500000)⟩, ⟨169, true, (48419/500000)⟩, ⟨789, true, (102253/500000)⟩, ⟨178, true, (971/5000)⟩, ⟨479, true, (113419/500000)⟩, ⟨279, false, (558909/1000000)⟩, ⟨249, true, (464741/1000000)⟩, ⟨28, true, (170629/500000)⟩, ⟨679, true, (110751/1000000)⟩, ⟨168, true, (2738/15625)⟩, ⟨369, true, (144017/1000000)⟩, ⟨246, true, (186217/1000000)⟩, ⟨68, true, (66957/500000)⟩, ⟨36, true, (27731/200000)⟩, ⟨589, true, (124199/1000000)⟩, ⟨148, true, (162479/1000000)⟩, ⟨236, true, (87721/500000)⟩, ⟨189, true, (109357/1000000)⟩, ⟨129, true, (25157/250000)⟩, ⟨259, true, (67487/200000)⟩, ⟨17, true, (323837/1000000)⟩, ⟨289, true, (361569/500000)⟩, ⟨128, true, (705397/1000000)⟩, ⟨268, false, (109611/200000)⟩, ⟨126, true, (57251/500000)⟩, ⟨579, true, (169837/1000000)⟩, ⟨45, true, (195133/500000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 20, 23, 24, 25, 26, 28, 31, 33, 34, 41, 46, 48, 49, 51, 52, 54, 62, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [32, 47, 4, 29, 11, 51, 9], ⟨469, true, (46389/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [33, 48, 5, 30, 25, 49, 31], ⟨569, true, (2367/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [34, 49, 6, 31, 28, 24, 9], ⟨689, true, (235451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,9, false⟩, [31, 5, 64, 7, 27, 1, 22], ⟨579, true, (21237/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [14, 17, 66, 8, 77, 29, 74], ⟨16, true, (13141/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [39, 2, 67, 8, 32, 28], ⟨126, true, (14313/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [40, 3, 68, 9, 43, 39, 54], ⟨156, false, (29001/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [41, 4, 69, 10, 41], ⟨689, false, (219031/500000)⟩⟩]
def state70 : List Endpoint := [⟨689, false, (219031/500000)⟩, ⟨156, false, (29001/62500)⟩, ⟨126, true, (14313/125000)⟩, ⟨16, true, (13141/100000)⟩, ⟨579, true, (21237/125000)⟩, ⟨689, true, (235451/1000000)⟩, ⟨569, true, (2367/15625)⟩, ⟨469, true, (46389/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 52, [55, 10], ⟨128, true, (705399/1000000)⟩⟩, ⟨.polynomial 53, [11, 22], ⟨289, true, (14463/20000)⟩⟩, ⟨.polynomial 55, [28, 5, 66], ⟨13, true, (72613/200000)⟩⟩, ⟨.polynomial 56, [6, 12, 58], ⟨17, true, (323843/1000000)⟩⟩, ⟨.polynomial 57, [7, 29, 26], ⟨18, true, (110139/250000)⟩⟩, ⟨.polynomial 58, [34, 7, 69], ⟨123, true, (191473/500000)⟩⟩, ⟨.polynomial 59, [30, 76, 13], ⟨249, true, (464773/1000000)⟩⟩, ⟨.polynomial 61, [78, 77, 13], ⟨259, true, (21093/62500)⟩⟩]
def state71 : List Endpoint := [⟨259, true, (21093/62500)⟩, ⟨249, true, (464773/1000000)⟩, ⟨123, true, (191473/500000)⟩, ⟨18, true, (110139/250000)⟩, ⟨17, true, (323843/1000000)⟩, ⟨13, true, (72613/200000)⟩, ⟨289, true, (14463/20000)⟩, ⟨128, true, (705399/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 62, [10, 20, 63], ⟨127, true, (86363/250000)⟩⟩, ⟨.polynomial 0, [52, 0, 78], ⟨178, false, (200439/500000)⟩⟩, ⟨.polynomial 63, [77, 72, 23], ⟨346, true, (163619/500000)⟩⟩, ⟨.polynomial 64, [74, 72, 27], ⟨138, true, (1901/5000)⟩⟩, ⟨.polynomial 65, [74, 73, 22], ⟨368, true, (291549/1000000)⟩⟩, ⟨.polynomial 3, [94, 11, 33, 44, 56], ⟨29, true, (1513/12500)⟩⟩, ⟨.polynomial 13, [13, 70, 45, 71, 59], ⟨189, true, (54679/500000)⟩⟩, ⟨.polynomial 66, [80, 29, 79, 71, 16], ⟨139, true, (129179/1000000)⟩⟩]
def state72 : List Endpoint := [⟨139, true, (129179/1000000)⟩, ⟨189, true, (54679/500000)⟩, ⟨29, true, (1513/12500)⟩, ⟨368, true, (291549/1000000)⟩, ⟨138, true, (1901/5000)⟩, ⟨346, true, (163619/500000)⟩, ⟨178, false, (200439/500000)⟩, ⟨127, true, (86363/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 80, [27, 39, 86, 3, 16], ⟨236, true, (175459/1000000)⟩⟩, ⟨.polynomial 14, [13, 86, 94, 8, 7], ⟨27, true, (15527/100000)⟩⟩, ⟨.polynomial 79, [38, 46, 13, 90, 61], ⟨48, true, (42501/200000)⟩⟩, ⟨.polynomial 16, [91, 46, 17, 79, 63], ⟨489, true, (123321/1000000)⟩⟩, ⟨.polynomial 69, [96, 23, 88, 100, 14, 99, 66], ⟨36, true, (69331/500000)⟩⟩, ⟨.polynomial 20, [49, 101, 20, 100, 93, 24, 67], ⟨68, true, (26783/200000)⟩⟩, ⟨.polynomial 70, [61, 33, 82, 102, 3, 93, 72], ⟨246, true, (93111/500000)⟩⟩, ⟨.polynomial 71, [20, 92, 86, 43, 19, 97, 66], ⟨37, true, (113923/1000000)⟩⟩]
def state73 : List Endpoint := [⟨37, true, (113923/1000000)⟩, ⟨246, true, (93111/500000)⟩, ⟨68, true, (26783/200000)⟩, ⟨36, true, (69331/500000)⟩, ⟨489, true, (123321/1000000)⟩, ⟨48, true, (42501/200000)⟩, ⟨27, true, (15527/100000)⟩, ⟨236, true, (175459/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨37, true, (113923/1000000)⟩, ⟨246, true, (93111/500000)⟩, ⟨68, true, (26783/200000)⟩, ⟨36, true, (69331/500000)⟩, ⟨489, true, (123321/1000000)⟩, ⟨27, true, (15527/100000)⟩, ⟨236, true, (175459/1000000)⟩, ⟨139, true, (129179/1000000)⟩, ⟨189, true, (54679/500000)⟩, ⟨29, true, (1513/12500)⟩, ⟨368, true, (291549/1000000)⟩, ⟨138, true, (1901/5000)⟩, ⟨346, true, (163619/500000)⟩, ⟨127, true, (86363/250000)⟩, ⟨259, true, (21093/62500)⟩, ⟨249, true, (464773/1000000)⟩, ⟨18, true, (110139/250000)⟩, ⟨17, true, (323843/1000000)⟩, ⟨289, true, (14463/20000)⟩, ⟨128, true, (705399/1000000)⟩, ⟨126, true, (14313/125000)⟩, ⟨16, true, (13141/100000)⟩, ⟨579, true, (21237/125000)⟩, ⟨689, true, (235451/1000000)⟩, ⟨469, true, (46389/250000)⟩, ⟨468, true, (71433/500000)⟩, ⟨678, true, (105549/1000000)⟩, ⟨268, true, (345433/1000000)⟩, ⟨267, true, (34487/250000)⟩, ⟨169, true, (48419/500000)⟩, ⟨28, true, (170629/500000)⟩, ⟨129, true, (25157/250000)⟩, ⟨127, false, (134773/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 26, 27, 28, 29, 31, 32, 34, 35, 36, 38, 44, 55, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 73, [52, 18, 29, 62, 7, 27, 35], ⟨369, true, (144021/1000000)⟩⟩, ⟨.polynomial 83, [57, 59, 53, 16, 13, 32, 39], ⟨146, true, (166553/1000000)⟩⟩, ⟨.polynomial 24, [54, 20, 12, 33, 13, 60, 40], ⟨168, true, (87617/500000)⟩⟩, ⟨.polynomial 34, [11, 31, 21, 48, 34, 29, 38], ⟨679, true, (55377/500000)⟩⟩, ⟨.polynomial 76, [73, 27, 20, 62, 34, 33, 39], ⟨69, true, (28569/250000)⟩⟩, ⟨.polynomial 36, [10, 70, 62], ⟨28, true, (34127/100000)⟩⟩, ⟨.polynomial 39, [73, 1, 30], ⟨49, true, (6138/15625)⟩⟩, ⟨.polynomial 41, [28, 9, 4], ⟨18, true, (440559/1000000)⟩⟩]
def state74 : List Endpoint := [⟨18, true, (440559/1000000)⟩, ⟨49, true, (6138/15625)⟩, ⟨28, true, (34127/100000)⟩, ⟨69, true, (28569/250000)⟩, ⟨679, true, (55377/500000)⟩, ⟨168, true, (87617/500000)⟩, ⟨146, true, (166553/1000000)⟩, ⟨369, true, (144021/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 42, [10, 3, 31], ⟨89, true, (241821/500000)⟩⟩, ⟨.polynomial 43, [15, 29, 61], ⟨123, true, (382963/1000000)⟩⟩, ⟨.polynomial 44, [11, 68, 34], ⟨249, true, (232389/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [55, 68, 76, 16, 20, 45], ⟨279, false, (139727/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [56, 69, 77, 17, 5, 1, 16], ⟨479, true, (226859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [57, 70, 78, 18, 5, 32], ⟨178, true, (97101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [58, 71, 79, 19, 5, 32], ⟨789, true, (204511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [58, 64, 80, 15, 82, 27, 40], ⟨467, true, (3531/25000)⟩⟩]
def state75 : List Endpoint := [⟨467, true, (3531/25000)⟩, ⟨789, true, (204511/1000000)⟩, ⟨178, true, (97101/500000)⟩, ⟨479, true, (226859/1000000)⟩, ⟨279, false, (139727/250000)⟩, ⟨249, true, (232389/500000)⟩, ⟨123, true, (382963/1000000)⟩, ⟨89, true, (241821/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [58, 14, 37, 83, 21, 77, 29], ⟨267, true, (137953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [59, 15, 38, 84, 11, 77, 36], ⟨268, true, (345437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [59, 42, 13, 85, 83, 65, 3], ⟨678, true, (2111/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [58, 74, 80, 82, 87, 22, 86], ⟨67, true, (49717/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [52, 65, 3, 40, 9, 68, 7], ⟨469, true, (5799/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [53, 66, 4, 41, 35, 67, 43], ⟨569, true, (15151/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [54, 67, 5, 42, 40, 30, 7], ⟨689, true, (47091/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [11, 19, 81, 6, 92, 40, 89], ⟨16, true, (131411/1000000)⟩⟩]
def state76 : List Endpoint := [⟨16, true, (131411/1000000)⟩, ⟨689, true, (47091/200000)⟩, ⟨569, true, (15151/100000)⟩, ⟨469, true, (5799/31250)⟩, ⟨67, true, (49717/500000)⟩, ⟨678, true, (2111/20000)⟩, ⟨268, true, (345437/1000000)⟩, ⟨267, true, (137953/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨16, true, (131411/1000000)⟩, ⟨689, true, (47091/200000)⟩, ⟨569, true, (15151/100000)⟩, ⟨469, true, (5799/31250)⟩, ⟨67, true, (49717/500000)⟩, ⟨678, true, (2111/20000)⟩, ⟨268, true, (345437/1000000)⟩, ⟨267, true, (137953/1000000)⟩, ⟨467, true, (3531/25000)⟩, ⟨178, true, (97101/500000)⟩, ⟨123, true, (382963/1000000)⟩, ⟨28, true, (34127/100000)⟩, ⟨679, true, (55377/500000)⟩, ⟨369, true, (144021/1000000)⟩, ⟨246, true, (93111/500000)⟩, ⟨68, true, (26783/200000)⟩, ⟨36, true, (69331/500000)⟩, ⟨189, true, (54679/500000)⟩, ⟨126, true, (14313/125000)⟩, ⟨169, true, (48419/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 18, 20, 23, 25, 26, 27, 32, 44, 53, 57, 58, 59, 60, 61, 62, 64, 66, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [21, 1, 39, 6, 23, 20, 29], ⟨156, false, (464011/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [22, 2, 40, 7, 22], ⟨689, false, (219029/500000)⟩⟩, ⟨.polynomial 52, [30, 7], ⟨128, true, (3527/5000)⟩⟩, ⟨.polynomial 53, [8, 15], ⟨289, true, (361577/500000)⟩⟩, ⟨.polynomial 55, [20, 4, 37], ⟨13, true, (363073/1000000)⟩⟩, ⟨.polynomial 56, [5, 9, 33], ⟨17, true, (64769/200000)⟩⟩, ⟨.polynomial 59, [20, 45, 9], ⟨249, true, (46479/100000)⟩⟩, ⟨.polynomial 61, [47, 46, 9], ⟨259, true, (33751/100000)⟩⟩]
def state77 : List Endpoint := [⟨259, true, (33751/100000)⟩, ⟨249, true, (46479/100000)⟩, ⟨17, true, (64769/200000)⟩, ⟨13, true, (363073/1000000)⟩, ⟨289, true, (361577/500000)⟩, ⟨128, true, (3527/5000)⟩, ⟨689, false, (219029/500000)⟩, ⟨156, false, (464011/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 62, [26, 15, 36], ⟨127, true, (345457/1000000)⟩⟩, ⟨.polynomial 0, [31, 0, 47], ⟨178, false, (400873/1000000)⟩⟩, ⟨.polynomial 63, [46, 41, 18], ⟨346, true, (8181/25000)⟩⟩, ⟨.polynomial 64, [43, 41, 20], ⟨138, true, (190101/500000)⟩⟩, ⟨.polynomial 65, [43, 42, 17], ⟨368, true, (5831/20000)⟩⟩, ⟨.polynomial 8, [62, 30, 59, 10, 39], ⟨129, true, (100629/1000000)⟩⟩, ⟨.polynomial 66, [48, 33, 47, 43, 13], ⟨139, true, (6459/50000)⟩⟩, ⟨.polynomial 80, [21, 28, 54, 2, 13], ⟨236, true, (87733/500000)⟩⟩]
def state78 : List Endpoint := [⟨236, true, (87733/500000)⟩, ⟨139, true, (6459/50000)⟩, ⟨129, true, (100629/1000000)⟩, ⟨368, true, (5831/20000)⟩, ⟨138, true, (190101/500000)⟩, ⟨346, true, (8181/25000)⟩, ⟨178, false, (400873/1000000)⟩, ⟨127, true, (345457/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 14, [10, 54, 61, 7, 6], ⟨27, true, (155273/1000000)⟩⟩, ⟨.polynomial 69, [61, 17, 54, 65, 27, 64, 41], ⟨36, true, (17333/125000)⟩⟩, ⟨.polynomial 71, [13, 56, 50, 29, 12, 60, 40], ⟨37, true, (56963/500000)⟩⟩, ⟨.polynomial 73, [52, 15, 38, 61, 4, 25, 41], ⟨369, true, (144023/1000000)⟩⟩, ⟨.polynomial 83, [57, 59, 53, 13, 9, 6, 45], ⟨146, true, (41639/250000)⟩⟩, ⟨.polynomial 24, [54, 17, 8, 7, 9, 60, 46], ⟨168, true, (35047/200000)⟩⟩, ⟨.polynomial 34, [39, 29, 18, 50, 8, 27, 44], ⟨679, true, (27689/250000)⟩⟩, ⟨.polynomial 36, [6, 68, 61], ⟨28, true, (341273/1000000)⟩⟩]
def state79 : List Endpoint := [⟨28, true, (341273/1000000)⟩, ⟨679, true, (27689/250000)⟩, ⟨168, true, (35047/200000)⟩, ⟨146, true, (41639/250000)⟩, ⟨369, true, (144023/1000000)⟩, ⟨37, true, (56963/500000)⟩, ⟨36, true, (17333/125000)⟩, ⟨27, true, (155273/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨28, true, (341273/1000000)⟩, ⟨679, true, (27689/250000)⟩, ⟨168, true, (35047/200000)⟩, ⟨146, true, (41639/250000)⟩, ⟨369, true, (144023/1000000)⟩, ⟨37, true, (56963/500000)⟩, ⟨36, true, (17333/125000)⟩, ⟨236, true, (87733/500000)⟩, ⟨127, true, (345457/1000000)⟩, ⟨259, true, (33751/100000)⟩, ⟨17, true, (64769/200000)⟩, ⟨289, true, (361577/500000)⟩, ⟨128, true, (3527/5000)⟩, ⟨16, true, (131411/1000000)⟩, ⟨678, true, (2111/20000)⟩, ⟨267, true, (137953/1000000)⟩, ⟨68, true, (26783/200000)⟩, ⟨126, true, (14313/125000)⟩, ⟨14, false, (189/251)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 8, 15, 16, 18, 20, 21, 24, 29, 31, 39, 42, 51, 53, 54, 57, 59, 60, 62, 63, 65, 66, 67, 69, 70, 71, 73] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 84, [6, 13, 21], ⟨13, true, (14523/40000)⟩⟩, ⟨.polynomial 85, [6, 30, 21], ⟨38, true, (149963/500000)⟩⟩, ⟨.polynomial 41, [15, 18, 4], ⟨18, true, (440561/1000000)⟩⟩, ⟨.polynomial 43, [10, 20, 24], ⟨123, true, (38297/100000)⟩⟩, ⟨.polynomial 77, [11, 29, 8], ⟨239, true, (412489/1000000)⟩⟩, ⟨.polynomial 86, [20, 30, 6], ⟨279, true, (341709/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [24, 9, 19, 37, 6, 32, 18], ⟨268, true, (172719/500000)⟩⟩]
def state80 : List Endpoint := [⟨268, true, (172719/500000)⟩, ⟨279, true, (341709/1000000)⟩, ⟨239, true, (412489/1000000)⟩, ⟨123, true, (38297/100000)⟩, ⟨18, true, (440561/1000000)⟩, ⟨38, true, (149963/500000)⟩, ⟨13, true, (14523/40000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-341273/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-14523/40000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-440561/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-412489/1000000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-38297/100000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-361577/500000),[])]
def factor10 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-3527/5000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-33751/100000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-131411/1000000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-64769/200000),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-2111/20000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-345457/1000000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-172719/500000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-341709/1000000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-149963/500000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (341273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((341273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (14523/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((14523/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (440561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((440561/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (412489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((412489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (38297/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((38297/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (361577/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((361577/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (3527/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((3527/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (33751/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((33751/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (131411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((131411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (64769/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((64769/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (2111/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((2111/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (345457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((345457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (172719/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((172719/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (341709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((341709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have he := hb (⟨38, true, (149963/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((149963/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((86983/500000),(41167/100000)), ((133291/1000000),(106177/250000)), ((123479/200000),(214461/250000)), ((138093/250000),(214461/250000)), ((548181/1000000),(214461/250000)), ((91317/125000),(174337/200000)), ((226067/1000000),(354117/1000000)), ((103359/250000),(535383/1000000)), ((59347/125000),(409473/500000)), ((44869/250000),(80797/200000)), ((429321/500000),1), ((52313/250000),(541637/1000000)), ((133291/1000000),(90001/200000)), ((109971/125000),1)]

def box0 : Box := [((26643/200000),(217967/500000)), ((125121/1000000),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((35861/62500),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((11749/31250),(845881/1000000)), ((31/251),(133933/250000)), ((702049/1000000),1), ((123773/1000000),(31657/55000)), ((125121/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(26643/200000)⟩, ⟨1,1,true,(125121/1000000)⟩, ⟨2,0,false,(462259/1000000)⟩, ⟨2,5,true,(10949/20000)⟩, ⟨3,0,false,(217967/500000)⟩, ⟨3,5,true,(35861/62500)⟩, ⟨4,12,true,(125121/1000000)⟩, ⟨5,11,true,(123773/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((26643/200000),(217967/500000)), ((125121/1000000),(439561/1000000)), ((281027/500000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((363269/500000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((11749/31250),(845881/1000000)), ((31/251),(133933/250000)), ((33931/40000),1), ((123773/1000000),(557593/1000000)), ((125121/1000000),(31657/55000)), ((51661/62500),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(232003/500000)⟩, ⟨6,2,true,(53761/100000)⟩, ⟨7,1,false,(439561/1000000)⟩, ⟨7,2,true,(281027/500000)⟩, ⟨8,11,false,(557593/1000000)⟩, ⟨9,10,true,(33931/40000)⟩, ⟨9,13,true,(51661/62500)⟩, ⟨10,5,true,(363269/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((26643/200000),(217967/500000)), ((125121/1000000),(439561/1000000)), ((281027/500000),(876449/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((363269/500000),(876227/1000000)), ((88431/500000),(62947/125000)), ((266669/1000000),(161721/250000)), ((11749/31250),(845881/1000000)), ((31/251),(133933/250000)), ((10629/12500),1), ((123773/1000000),(557593/1000000)), ((125121/1000000),(536411/1000000)), ((871679/1000000),1)]
def cutGroup2 : List Cut := [⟨10,10,true,(10629/12500)⟩, ⟨11,12,false,(107797/200000)⟩, ⟨12,2,false,(876449/1000000)⟩, ⟨13,5,false,(876227/1000000)⟩, ⟨13,12,false,(536411/1000000)⟩, ⟨13,13,true,(871679/1000000)⟩, ⟨14,6,true,(88431/500000)⟩, ⟨15,6,false,(62947/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((26643/200000),(217967/500000)), ((125121/1000000),(439561/1000000)), ((281027/500000),(876449/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((363269/500000),(876227/1000000)), ((218121/1000000),(62947/125000)), ((296333/1000000),(5933/10000)), ((217927/500000),(422931/500000)), ((6189/50000),(89517/200000)), ((10629/12500),1), ((123773/1000000),(557593/1000000)), ((125121/1000000),(536411/1000000)), ((871679/1000000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(5933/10000)⟩, ⟨16,9,true,(6189/50000)⟩, ⟨17,8,true,(217927/500000)⟩, ⟨18,8,false,(422931/500000)⟩, ⟨19,9,false,(453837/1000000)⟩, ⟨20,7,true,(296333/1000000)⟩, ⟨21,9,false,(89517/200000)⟩, ⟨22,6,true,(218121/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26643/200000),(217967/500000)), ((125121/1000000),(439561/1000000)), ((281027/500000),(175281/200000)), ((529671/1000000),(876227/1000000)), ((529671/1000000),(175281/200000)), ((363269/500000),(876227/1000000)), ((218121/1000000),(62947/125000)), ((198027/500000),(5933/10000)), ((46683/100000),(422931/500000)), ((150261/1000000),(89517/200000)), ((10629/12500),1), ((123773/1000000),(557593/1000000)), ((125121/1000000),(536411/1000000)), ((871679/1000000),1)]
def cutGroup4 : List Cut := [⟨23,9,true,(150261/1000000)⟩, ⟨24,8,true,(455463/1000000)⟩, ⟨25,7,true,(198027/500000)⟩, ⟨26,8,true,(46683/100000)⟩, ⟨27,3,false,(876227/1000000)⟩, ⟨28,4,false,(876449/1000000)⟩, ⟨29,2,false,(175281/200000)⟩, ⟨30,4,false,(175281/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((171609/1000000),(217967/500000)), ((131989/1000000),(439561/1000000)), ((281027/500000),(175281/200000)), ((530727/1000000),(219053/250000)), ((529671/1000000),(175281/200000)), ((363269/500000),(219053/250000)), ((218121/1000000),(62947/125000)), ((198027/500000),(5933/10000)), ((46683/100000),(422931/500000)), ((150261/1000000),(89517/200000)), ((10629/12500),1), ((123773/1000000),(557593/1000000)), ((7823/62500),(268161/500000)), ((871679/1000000),1)]
def cutGroup5 : List Cut := [⟨31,3,false,(219053/250000)⟩, ⟨32,5,false,(219053/250000)⟩, ⟨32,12,false,(268161/500000)⟩, ⟨33,12,true,(7823/62500)⟩, ⟨34,1,true,(7823/62500)⟩, ⟨35,3,true,(530727/1000000)⟩, ⟨0,0,true,(171609/1000000)⟩, ⟨1,1,true,(131989/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((171609/1000000),(435651/1000000)), ((131989/1000000),(439331/1000000)), ((569063/1000000),(175281/200000)), ((530727/1000000),(219053/250000)), ((529671/1000000),(175281/200000)), ((728301/1000000),(219053/250000)), ((218121/1000000),(62947/125000)), ((198027/500000),(5933/10000)), ((46683/100000),(422931/500000)), ((150261/1000000),(89517/200000)), ((855143/1000000),1), ((3879/20000),(138697/250000)), ((131989/1000000),(268161/500000)), ((871679/1000000),1)]
def cutGroup6 : List Cut := [⟨36,11,true,(3879/20000)⟩, ⟨3,0,false,(435651/1000000)⟩, ⟨4,12,true,(131989/1000000)⟩, ⟨7,1,false,(439331/1000000)⟩, ⟨7,2,true,(569063/1000000)⟩, ⟨8,11,false,(138697/250000)⟩, ⟨9,10,true,(855143/1000000)⟩, ⟨10,5,true,(728301/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((171609/1000000),(435651/1000000)), ((131989/1000000),(439331/1000000)), ((592613/1000000),(863689/1000000)), ((530727/1000000),(219053/250000)), ((529671/1000000),(175281/200000)), ((728301/1000000),(87507/100000)), ((218121/1000000),(366509/1000000)), ((198027/500000),(273199/500000)), ((46683/100000),(827181/1000000)), ((150261/1000000),(89517/200000)), ((855143/1000000),1), ((3879/20000),(138697/250000)), ((131989/1000000),(106823/200000)), ((437667/500000),1)]
def cutGroup7 : List Cut := [⟨12,2,false,(863689/1000000)⟩, ⟨13,5,false,(87507/100000)⟩, ⟨13,12,false,(106823/200000)⟩, ⟨13,13,true,(437667/500000)⟩, ⟨15,2,true,(592613/1000000)⟩, ⟨15,6,false,(366509/1000000)⟩, ⟨15,7,false,(273199/500000)⟩, ⟨18,8,false,(827181/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((171609/1000000),(215913/500000)), ((131989/1000000),(439331/1000000)), ((592613/1000000),(863689/1000000)), ((530727/1000000),(87507/100000)), ((529671/1000000),(175281/200000)), ((728301/1000000),(87507/100000)), ((224989/1000000),(366509/1000000)), ((404023/1000000),(273199/500000)), ((236849/500000),(827181/1000000)), ((35077/200000),(417939/1000000)), ((855143/1000000),1), ((3879/20000),(138697/250000)), ((131989/1000000),(97863/200000)), ((437667/500000),1)]
def cutGroup8 : List Cut := [⟨19,9,false,(417939/1000000)⟩, ⟨20,0,false,(215913/500000)⟩, ⟨22,6,true,(224989/1000000)⟩, ⟨22,12,false,(97863/200000)⟩, ⟨23,9,true,(35077/200000)⟩, ⟨25,7,true,(404023/1000000)⟩, ⟨26,8,true,(236849/500000)⟩, ⟨27,3,false,(87507/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((171609/1000000),(215913/500000)), ((6631/50000),(439331/1000000)), ((592613/1000000),(863461/1000000)), ((530727/1000000),(863461/1000000)), ((529671/1000000),(863461/1000000)), ((728301/1000000),(43643/50000)), ((224989/1000000),(366509/1000000)), ((404023/1000000),(273199/500000)), ((236849/500000),(827181/1000000)), ((35077/200000),(417939/1000000)), ((855143/1000000),1), ((3879/20000),(138697/250000)), ((6631/50000),(97863/200000)), ((437667/500000),1)]
def cutGroup9 : List Cut := [⟨28,4,false,(863689/1000000)⟩, ⟨29,2,false,(863461/1000000)⟩, ⟨30,4,false,(863461/1000000)⟩, ⟨31,3,false,(43643/50000)⟩, ⟨32,5,false,(43643/50000)⟩, ⟨33,12,true,(6631/50000)⟩, ⟨34,1,true,(6631/50000)⟩, ⟨37,3,false,(863461/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((86983/500000),(215913/500000)), ((133067/1000000),(106177/250000)), ((592613/1000000),(863461/1000000)), ((548181/1000000),(863461/1000000)), ((530727/1000000),(863461/1000000)), ((728301/1000000),(43643/50000)), ((224989/1000000),(366509/1000000)), ((404023/1000000),(273199/500000)), ((236849/500000),(827181/1000000)), ((35077/200000),(417939/1000000)), ((855143/1000000),1), ((52313/250000),(541637/1000000)), ((133067/1000000),(97863/200000)), ((437667/500000),1)]
def cutGroup10 : List Cut := [⟨37,4,true,(530727/1000000)⟩, ⟨35,3,true,(548181/1000000)⟩, ⟨0,0,true,(86983/500000)⟩, ⟨1,1,true,(133067/1000000)⟩, ⟨36,11,true,(52313/250000)⟩, ⟨4,12,true,(133067/1000000)⟩, ⟨7,1,false,(106177/250000)⟩, ⟨8,11,false,(541637/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((86983/500000),(215913/500000)), ((133067/1000000),(106177/250000)), ((123479/200000),(214461/250000)), ((548181/1000000),(863461/1000000)), ((530727/1000000),(863461/1000000)), ((91317/125000),(27271/31250)), ((224989/1000000),(354117/1000000)), ((404023/1000000),(273199/500000)), ((236849/500000),(827181/1000000)), ((35077/200000),(417939/1000000)), ((429321/500000),1), ((52313/250000),(541637/1000000)), ((133067/1000000),(97863/200000)), ((109971/125000),1)]
def cutGroup11 : List Cut := [⟨9,10,true,(856221/1000000)⟩, ⟨10,5,true,(91317/125000)⟩, ⟨10,10,true,(429321/500000)⟩, ⟨12,2,false,(214461/250000)⟩, ⟨13,5,false,(27271/31250)⟩, ⟨13,13,true,(109971/125000)⟩, ⟨15,2,true,(123479/200000)⟩, ⟨15,6,false,(354117/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((86983/500000),(41167/100000)), ((133067/1000000),(106177/250000)), ((123479/200000),(214461/250000)), ((548181/1000000),(863461/1000000)), ((530727/1000000),(863461/1000000)), ((91317/125000),(27271/31250)), ((226067/1000000),(354117/1000000)), ((103359/250000),(535383/1000000)), ((236849/500000),(409473/500000)), ((44869/250000),(80797/200000)), ((429321/500000),1), ((52313/250000),(541637/1000000)), ((133067/1000000),(90001/200000)), ((109971/125000),1)]
def cutGroup12 : List Cut := [⟨15,7,false,(535383/1000000)⟩, ⟨18,8,false,(409473/500000)⟩, ⟨19,9,false,(80797/200000)⟩, ⟨20,0,false,(41167/100000)⟩, ⟨22,6,true,(226067/1000000)⟩, ⟨22,12,false,(90001/200000)⟩, ⟨23,9,true,(44869/250000)⟩, ⟨25,7,true,(103359/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨26,8,true,(59347/125000)⟩, ⟨28,4,false,(214461/250000)⟩, ⟨32,5,false,(174337/200000)⟩, ⟨33,12,true,(133291/1000000)⟩, ⟨34,1,true,(133291/1000000)⟩, ⟨37,3,false,(214461/250000)⟩, ⟨37,4,true,(548181/1000000)⟩, ⟨35,3,true,(138093/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (7,9,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((3147557059/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-48715174837/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((44507162367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((3080916351/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-223266037383/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8444722149/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7050085591/62500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-90139341937/500000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-33828615679/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-113111000519/500000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((3444686541/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-33015524703/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-22580538107/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-191512276587/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-140888463449/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-231260583267/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((5813493861/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-101732637919/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (7,9,8) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨168, false, (2997156553/7812500000)⟩, ⟨158, false, (44790271981/62500000000)⟩, ⟨156, false, (438544678011/1000000000000)⟩, ⟨148, false, (325274268039/500000000000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨138, false, (1043617211/1562500000)⟩, ⟨134, false, (172627927161/200000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨125, false, (10028326927/12500000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨239, false, (724553/1000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨18, false, (697719/1000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨58, false, (403345442617/500000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨45, false, (309299510257/500000000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨34, false, (99302211107/125000000000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨25, false, (3768856857/6250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (231260583267/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨156, true, (167896084781/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (4301747177/31250000000)⟩, ⟨145, true, (135902373221/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨345, true, (35539/250000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨245, true, (3183263769/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (29445083631/50000000000)⟩, ⟨34, true, (40759197237/100000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (2997156553/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((2997156553/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (44790271981/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((44790271981/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (438544678011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((438544678011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (325274268039/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((325274268039/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (418301704697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((418301704697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (1043617211/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1043617211/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (172627927161/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((172627927161/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (866709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((866709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (88921540199/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((88921540199/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (6466348219/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((6466348219/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (19497310943/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((19497310943/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10028326927/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10028326927/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (869840119269/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((869840119269/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (724553/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((724553/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (126316396361/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((126316396361/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (155388360933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((155388360933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (697719/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((697719/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (247074159123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((247074159123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (403345442617/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((403345442617/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (697719/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((697719/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (309299510257/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((309299510257/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (149633514459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((149633514459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (214461/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((214461/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (99302211107/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((99302211107/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (116717006159/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((116717006159/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (3768856857/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((3768856857/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (231260583267/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-231260583267/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (145551345459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-145551345459/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (167896084781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-167896084781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (4301747177/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-4301747177/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (135902373221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-135902373221/1000000000000))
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
    floor_seed hs (3,5,1) true (55706219441/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-55706219441/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (36106192599/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-36106192599/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (35539/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-35539/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (14658144561/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-14658144561/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5454788513/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5454788513/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (40929270243/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-40929270243/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (3183263769/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-3183263769/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (29445083631/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-29445083631/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (40759197237/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-40759197237/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [[(-1,[245, 128]), (1,[124, 258]), (-1,[248, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(1,[126, 289]), (-1,[128, 269]), (-1,[129, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (-1,[167, 28]), (1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 0 2 7 8
def clause : Clause := [[(1,[27, 368]), (-1,[278, 36]), (-1,[78, 236]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(1,[128, 679]), (-1,[189, 267]), (-1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(-1,[15]), (1,[16]), (-1,[56]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (8,4,5,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1461681/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,9)]), (-1,[(8,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (-1,[67, 238]), (1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(-1,[136, 289]), (-1,[169, 238]), (1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(-1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (1,[168, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 1 7 2 6 8 9
def clause : Clause := [[(-1,[268, 179]), (1,[689, 127]), (-1,[289, 167]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 9 0 2 1 8
def clause : Clause := [[(-1,[12, 689]), (1,[128, 69]), (-1,[18, 269]), (-1,[28, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [[(-1,[12, 268]), (1,[26, 128]), (-1,[28, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [[(-1,[136, 189]), (-1,[138, 169]), (1,[139, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(1,[126, 689]), (-1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,2,4,6,7⟩
def clause : Clause := [[(-1,[248, 678]), (1,[268, 478]), (-1,[278, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 2 1 6
def clause : Clause := [[(-1,[12, 678]), (-1,[126, 78]), (-1,[16, 278]), (1,[26, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(1,[245, 68]), (-1,[458, 26]), (-1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 1 6 2 3 7 8
def clause : Clause := [[(1,[237, 168]), (-1,[378, 126]), (-1,[278, 136]), (-1,[238, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(1,[36, 167]), (-1,[16, 367]), (-1,[67, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨8,2,4,1,6⟩
def clause : Clause := [[(-1,[248, 168]), (1,[128, 468]), (-1,[268, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 6 0 2 7 8
def clause : Clause := [[(1,[27, 168]), (-1,[278, 16]), (-1,[78, 126]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,6,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 5 4 3 2 0 false (377/1000) (66/125) (38/125) (1461681/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (377/1000) (35539/250000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (35539/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-35539/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 8) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C77.terms (by
      have h := p.upper_area.1
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 63, 49], ⟨27, false, (280869/1000000)⟩⟩, ⟨.polynomial 1, [71, 70, 36], ⟨45, true, (64731/200000)⟩⟩, ⟨.polynomial 2, [71, 67, 31], ⟨58, true, (20863/50000)⟩⟩, ⟨.polynomial 3, [12, 57, 52], ⟨178, false, (455693/1000000)⟩⟩, ⟨.polynomial 4, [77, 73, 76, 74, 24], ⟨36, true, (37453/250000)⟩⟩, ⟨.polynomial 5, [81, 53, 79, 57, 14], ⟨29, true, (58753/500000)⟩⟩, ⟨.polynomial 6, [66, 59, 63, 62, 18], ⟨258, true, (302513/1000000)⟩⟩, ⟨.polynomial 7, [60, 57, 59, 58, 14], ⟨126, true, (14027/125000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (14027/125000)⟩, ⟨258, true, (302513/1000000)⟩, ⟨29, true, (58753/500000)⟩, ⟨36, true, (37453/250000)⟩, ⟨178, false, (455693/1000000)⟩, ⟨58, true, (20863/50000)⟩, ⟨45, true, (64731/200000)⟩, ⟨27, false, (280869/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 52, 79, 55, 31], ⟨358, true, (59433/500000)⟩⟩, ⟨.polynomial 9, [52, 47, 0, 51, 14], ⟨356, true, (49849/200000)⟩⟩, ⟨.polynomial 10, [69, 52, 2, 56, 24], ⟨146, true, (199071/1000000)⟩⟩, ⟨.polynomial 11, [70, 41, 63, 47, 22], ⟨149, true, (95777/1000000)⟩⟩, ⟨.polynomial 12, [65, 42, 64, 43, 23], ⟨189, true, (122999/1000000)⟩⟩, ⟨.polynomial 13, [56, 40, 55, 43, 15], ⟨139, true, (27571/200000)⟩⟩, ⟨.polynomial 14, [6, 52, 65, 56, 14], ⟨236, true, (149243/1000000)⟩⟩, ⟨.polynomial 15, [82, 64, 78, 69, 11], ⟨27, true, (113879/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (113879/1000000)⟩, ⟨236, true, (149243/1000000)⟩, ⟨139, true, (27571/200000)⟩, ⟨189, true, (122999/1000000)⟩, ⟨149, true, (95777/1000000)⟩, ⟨146, true, (199071/1000000)⟩, ⟨356, true, (49849/200000)⟩, ⟨358, true, (59433/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 65, 79, 9, 40], ⟨578, true, (71689/500000)⟩⟩, ⟨.polynomial 17, [74, 48, 70, 51, 27], ⟨148, true, (186897/1000000)⟩⟩, ⟨.polynomial 18, [0, 93, 71, 88, 75, 86, 30], ⟨68, true, (124011/1000000)⟩⟩, ⟨.polynomial 19, [11, 82, 47, 93, 73, 0, 35], ⟨267, true, (50867/500000)⟩⟩, ⟨.polynomial 20, [67, 4, 18, 82, 92, 78, 43], ⟨257, true, (15901/125000)⟩⟩, ⟨.polynomial 21, [63, 69, 59, 73, 61, 71, 34], ⟨168, true, (42511/250000)⟩⟩, ⟨.polynomial 22, [20, 64, 91, 68, 92, 65, 43], ⟨456, true, (14163/62500)⟩⟩, ⟨.polynomial 23, [74, 9, 71, 65, 73, 63, 37], ⟨689, true, (20417/100000)⟩⟩]
def state2 : List Endpoint := [⟨689, true, (20417/100000)⟩, ⟨456, true, (14163/62500)⟩, ⟨168, true, (42511/250000)⟩, ⟨257, true, (15901/125000)⟩, ⟨267, true, (50867/500000)⟩, ⟨68, true, (124011/1000000)⟩, ⟨148, true, (186897/1000000)⟩, ⟨578, true, (71689/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 19, 87, 9, 98, 63, 28], ⟨27, true, (128517/1000000)⟩⟩, ⟨.polynomial 25, [12, 10, 73, 67, 77, 63, 34], ⟨369, true, (34921/250000)⟩⟩, ⟨.polynomial 26, [8, 81, 79, 3, 83, 58, 38], ⟨568, true, (254633/1000000)⟩⟩, ⟨.polynomial 27, [14, 7, 75, 55, 79, 53, 36], ⟨679, true, (3321/31250)⟩⟩, ⟨.polynomial 28, [3, 91, 77], ⟨28, true, (314517/1000000)⟩⟩, ⟨.polynomial 29, [99, 98, 6], ⟨45, true, (6447/15625)⟩⟩, ⟨.polynomial 30, [100, 98, 19], ⟨14, true, (385071/1000000)⟩⟩, ⟨.polynomial 31, [100, 48, 33], ⟨15, false, (592619/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, false, (592619/1000000)⟩, ⟨14, true, (385071/1000000)⟩, ⟨45, true, (6447/15625)⟩, ⟨28, true, (314517/1000000)⟩, ⟨679, true, (3321/31250)⟩, ⟨568, true, (254633/1000000)⟩, ⟨369, true, (34921/250000)⟩, ⟨27, true, (128517/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [101, 13, 5], ⟨58, true, (117911/250000)⟩⟩, ⟨.polynomial 33, [101, 14, 11], ⟨18, true, (77411/200000)⟩⟩, ⟨.polynomial 34, [15, 98, 10], ⟨89, true, (421181/1000000)⟩⟩, ⟨.polynomial 35, [20, 85, 9], ⟨239, true, (381927/1000000)⟩⟩, ⟨.polynomial 36, [15, 85, 19], ⟨258, true, (181793/500000)⟩⟩, ⟨.polynomial 37, [29, 17, 65], ⟨127, true, (6139/20000)⟩⟩, ⟨.polynomial 38, [95, 46], ⟨468, true, (157743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [63, 88, 102, 14, 115, 48], ⟨127, false, (95883/200000)⟩⟩]
def state4 : List Endpoint := [⟨127, false, (95883/200000)⟩, ⟨468, true, (157743/1000000)⟩, ⟨127, true, (6139/20000)⟩, ⟨258, true, (181793/500000)⟩, ⟨239, true, (381927/1000000)⟩, ⟨89, true, (421181/1000000)⟩, ⟨18, true, (77411/200000)⟩, ⟨58, true, (117911/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨127, false, (95883/200000)⟩, ⟨468, true, (157743/1000000)⟩, ⟨127, true, (6139/20000)⟩, ⟨258, true, (181793/500000)⟩, ⟨239, true, (381927/1000000)⟩, ⟨89, true, (421181/1000000)⟩, ⟨18, true, (77411/200000)⟩, ⟨58, true, (117911/250000)⟩, ⟨15, false, (592619/1000000)⟩, ⟨14, true, (385071/1000000)⟩, ⟨45, true, (6447/15625)⟩, ⟨28, true, (314517/1000000)⟩, ⟨679, true, (3321/31250)⟩, ⟨27, true, (128517/1000000)⟩, ⟨257, true, (15901/125000)⟩, ⟨68, true, (124011/1000000)⟩, ⟨148, true, (186897/1000000)⟩, ⟨139, true, (27571/200000)⟩, ⟨189, true, (122999/1000000)⟩, ⟨149, true, (95777/1000000)⟩, ⟨146, true, (199071/1000000)⟩, ⟨356, true, (49849/200000)⟩, ⟨126, true, (14027/125000)⟩, ⟨29, true, (58753/500000)⟩, ⟨36, true, (37453/250000)⟩, ⟨27, false, (280869/1000000)⟩, ⟨158, false, (44790271981/62500000000)⟩, ⟨148, false, (325274268039/500000000000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨134, false, (172627927161/200000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨125, false, (10028326927/12500000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨18, false, (697719/1000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨58, false, (403345442617/500000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨45, false, (309299510257/500000000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨25, false, (3768856857/6250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨128, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨245, true, (3183263769/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (29445083631/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 21, 22, 26, 27, 28, 29, 30, 32, 34, 35, 39, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 68, 70, 71, 73, 74, 77, 79, 81, 82, 83, 85, 86, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 112, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [45, 60, 72, 13, 23, 30], ⟨279, false, (249003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [46, 61, 73, 14, 11, 70, 52], ⟨457, true, (178723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [47, 62, 74, 15, 11, 70, 18], ⟨147, true, (39949/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [48, 63, 75, 16, 10, 6], ⟨578, true, (166377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [49, 64, 76, 17, 10, 67], ⟨178, true, (43069/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [50, 65, 77, 18, 10, 64], ⟨789, true, (222143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 27, 82, 30, 79, 23, 54], ⟨169, true, (48931/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [48, 27, 82, 84, 20, 74, 9], ⟨267, true, (131651/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (131651/1000000)⟩, ⟨169, true, (48931/500000)⟩, ⟨789, true, (222143/1000000)⟩, ⟨178, true, (43069/200000)⟩, ⟨578, true, (166377/1000000)⟩, ⟨147, true, (39949/125000)⟩, ⟨457, true, (178723/1000000)⟩, ⟨279, false, (249003/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [49, 28, 83, 85, 19, 74, 71], ⟨268, true, (344449/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [50, 29, 84, 86, 81, 59, 4], ⟨678, true, (109307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [47, 67, 77, 81, 89, 34, 87], ⟨67, true, (203/2000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [11, 58, 3, 33, 74, 6], ⟨168, true, (23129/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [12, 59, 4, 34, 71, 30, 6], ⟨689, true, (256971/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,5, false⟩, [44, 3, 73, 5, 77, 46], ⟨257, false, (40557/100000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [45, 4, 74, 6, 80, 15], ⟨478, true, (101587/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [14, 27, 76, 7, 95, 89, 88], ⟨16, true, (63867/500000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (63867/500000)⟩, ⟨478, true, (101587/1000000)⟩, ⟨257, false, (40557/100000)⟩, ⟨689, true, (256971/1000000)⟩, ⟨168, true, (23129/125000)⟩, ⟨67, true, (203/2000)⟩, ⟨678, true, (109307/1000000)⟩, ⟨268, true, (344449/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,3, false⟩, [46, 3, 77, 7, 86, 20], ⟨236, true, (32353/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [47, 4, 78, 8, 80, 79], ⟨126, true, (121071/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [48, 5, 79, 9, 50, 36], ⟨168, false, (180527/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [47, 9, 71, 72, 101, 98, 30], ⟨27, true, (142249/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [48, 10, 72, 73, 37, 13, 38], ⟨179, true, (113901/1000000)⟩⟩, ⟨.polynomial 39, [31, 67], ⟨245, true, (121193/500000)⟩⟩, ⟨.polynomial 40, [69, 12], ⟨128, true, (709157/1000000)⟩⟩, ⟨.polynomial 41, [13, 35], ⟨289, true, (722429/1000000)⟩⟩]
def state7 : List Endpoint := [⟨289, true, (722429/1000000)⟩, ⟨128, true, (709157/1000000)⟩, ⟨245, true, (121193/500000)⟩, ⟨179, true, (113901/1000000)⟩, ⟨27, true, (142249/1000000)⟩, ⟨168, false, (180527/500000)⟩, ⟨126, true, (121071/1000000)⟩, ⟨236, true, (32353/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [4, 96, 84], ⟨28, true, (328249/1000000)⟩⟩, ⟨.polynomial 42, [49, 9, 80], ⟨13, true, (185273/500000)⟩⟩, ⟨.polynomial 43, [10, 15, 73], ⟨17, true, (161117/500000)⟩⟩, ⟨.polynomial 44, [11, 42, 15], ⟨18, true, (436777/1000000)⟩⟩, ⟨.polynomial 45, [11, 10, 83], ⟨123, true, (93959/250000)⟩⟩, ⟨.polynomial 46, [96, 89, 14], ⟨248, true, (287587/1000000)⟩⟩, ⟨.polynomial 47, [44, 90, 26], ⟨258, true, (77317/200000)⟩⟩, ⟨.polynomial 48, [13, 23, 78], ⟨127, true, (172861/500000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (172861/500000)⟩, ⟨258, true, (77317/200000)⟩, ⟨248, true, (287587/1000000)⟩, ⟨123, true, (93959/250000)⟩, ⟨18, true, (436777/1000000)⟩, ⟨17, true, (161117/500000)⟩, ⟨13, true, (185273/500000)⟩, ⟨28, true, (328249/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (172861/500000)⟩, ⟨258, true, (77317/200000)⟩, ⟨248, true, (287587/1000000)⟩, ⟨123, true, (93959/250000)⟩, ⟨18, true, (436777/1000000)⟩, ⟨17, true, (161117/500000)⟩, ⟨13, true, (185273/500000)⟩, ⟨28, true, (328249/1000000)⟩, ⟨289, true, (722429/1000000)⟩, ⟨128, true, (709157/1000000)⟩, ⟨245, true, (121193/500000)⟩, ⟨179, true, (113901/1000000)⟩, ⟨168, false, (180527/500000)⟩, ⟨16, true, (63867/500000)⟩, ⟨257, false, (40557/100000)⟩, ⟨67, true, (203/2000)⟩, ⟨678, true, (109307/1000000)⟩, ⟨268, true, (344449/1000000)⟩, ⟨267, true, (131651/1000000)⟩, ⟨169, true, (48931/500000)⟩, ⟨147, true, (39949/125000)⟩, ⟨457, true, (178723/1000000)⟩, ⟨279, false, (249003/500000)⟩, ⟨127, false, (95883/200000)⟩, ⟨58, true, (117911/250000)⟩, ⟨15, false, (592619/1000000)⟩, ⟨45, true, (6447/15625)⟩, ⟨149, true, (95777/1000000)⟩, ⟨36, true, (37453/250000)⟩, ⟨27, false, (280869/1000000)⟩, ⟨158, false, (44790271981/62500000000)⟩, ⟨148, false, (325274268039/500000000000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨134, false, (172627927161/200000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨125, false, (10028326927/12500000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨18, false, (697719/1000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨58, false, (403345442617/500000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨45, false, (309299510257/500000000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (29445083631/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 21, 22, 23, 24, 25, 29, 30, 31, 32, 39, 40, 42, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 99, 100, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [36, 0, 61], ⟨178, false, (388971/1000000)⟩⟩, ⟨.polynomial 49, [56, 55, 17], ⟨368, true, (295307/1000000)⟩⟩, ⟨.polynomial 5, [78, 10, 9, 65, 38], ⟨29, true, (127677/1000000)⟩⟩, ⟨.polynomial 7, [12, 65, 66, 20, 37], ⟨126, true, (61349/500000)⟩⟩, ⟨.polynomial 50, [10, 55, 75, 62, 29], ⟨139, true, (14557/100000)⟩⟩, ⟨.polynomial 51, [70, 62, 1, 63, 45], ⟨156, true, (86239/500000)⟩⟩, ⟨.polynomial 52, [73, 56, 2, 26, 29], ⟨146, true, (208829/1000000)⟩⟩, ⟨.polynomial 12, [16, 58, 70, 59, 45], ⟨189, true, (31189/250000)⟩⟩]
def state9 : List Endpoint := [⟨189, true, (31189/250000)⟩, ⟨146, true, (208829/1000000)⟩, ⟨156, true, (86239/500000)⟩, ⟨139, true, (14557/100000)⟩, ⟨126, true, (61349/500000)⟩, ⟨29, true, (127677/1000000)⟩, ⟨368, true, (295307/1000000)⟩, ⟨178, false, (388971/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [4, 6, 25, 65, 20], ⟨236, true, (189077/1000000)⟩⟩, ⟨.polynomial 15, [14, 70, 79, 9, 8], ⟨27, true, (159703/1000000)⟩⟩, ⟨.polynomial 15, [15, 71, 80, 10, 39], ⟨178, true, (22117/100000)⟩⟩, ⟨.polynomial 53, [77, 0, 72, 31, 34], ⟨478, true, (1049/10000)⟩⟩, ⟨.polynomial 16, [36, 73, 82, 13, 61], ⟨578, true, (170959/1000000)⟩⟩, ⟨.polynomial 54, [17, 74, 83, 22, 62], ⟨178, true, (228269/1000000)⟩⟩, ⟨.polynomial 17, [16, 66, 23, 67, 51], ⟨148, true, (191909/1000000)⟩⟩, ⟨.polynomial 18, [0, 90, 24, 88, 17, 28, 54], ⟨68, true, (13857/100000)⟩⟩]
def state10 : List Endpoint := [⟨68, true, (13857/100000)⟩, ⟨148, true, (191909/1000000)⟩, ⟨178, true, (228269/1000000)⟩, ⟨578, true, (170959/1000000)⟩, ⟨478, true, (1049/10000)⟩, ⟨178, true, (22117/100000)⟩, ⟨27, true, (159703/1000000)⟩, ⟨236, true, (189077/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [83, 86, 1, 6, 18, 21, 52], ⟨47, true, (55643/250000)⟩⟩, ⟨.polynomial 56, [43, 78, 70, 7, 41, 83, 31], ⟨48, true, (119693/500000)⟩⟩, ⟨.polynomial 57, [46, 79, 73, 25, 33, 86, 53], ⟨37, true, (30307/250000)⟩⟩, ⟨.polynomial 58, [77, 36, 13, 87, 76, 20, 55], ⟨356, true, (294641/1000000)⟩⟩, ⟨.polynomial 59, [77, 28, 39, 88, 15, 37, 56], ⟨369, true, (38187/250000)⟩⟩, ⟨.polynomial 60, [71, 29, 37, 84, 7, 83, 43], ⟨168, true, (50819/250000)⟩⟩, ⟨.polynomial 22, [48, 79, 94, 82, 95, 80, 69], ⟨456, true, (240429/1000000)⟩⟩, ⟨.polynomial 61, [33, 79, 44, 26, 89, 81, 56], ⟨257, true, (81979/500000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (81979/500000)⟩, ⟨456, true, (240429/1000000)⟩, ⟨168, true, (50819/250000)⟩, ⟨369, true, (38187/250000)⟩, ⟨356, true, (294641/1000000)⟩, ⟨37, true, (30307/250000)⟩, ⟨48, true, (119693/500000)⟩, ⟨47, true, (55643/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [9, 88, 33, 1, 26, 18, 63], ⟨568, true, (136779/500000)⟩⟩, ⟨.polynomial 62, [42, 36, 33, 75, 87, 11, 48], ⟨689, true, (266257/1000000)⟩⟩, ⟨.polynomial 27, [18, 44, 34, 76, 89, 42, 62], ⟨679, true, (58251/500000)⟩⟩, ⟨.polynomial 63, [103, 1, 31, 89, 34, 46, 63], ⟨69, true, (117803/1000000)⟩⟩, ⟨.polynomial 28, [18, 98, 89], ⟨28, true, (345703/1000000)⟩⟩, ⟨.polynomial 64, [10, 12, 88], ⟨34, true, (273/625)⟩⟩, ⟨.polynomial 29, [103, 102, 7], ⟨45, true, (426429/1000000)⟩⟩, ⟨.polynomial 30, [104, 44, 24], ⟨14, true, (429563/1000000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (429563/1000000)⟩, ⟨45, true, (426429/1000000)⟩, ⟨34, true, (273/625)⟩, ⟨28, true, (345703/1000000)⟩, ⟨69, true, (117803/1000000)⟩, ⟨679, true, (58251/500000)⟩, ⟨689, true, (266257/1000000)⟩, ⟨568, true, (136779/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [104, 16, 7], ⟨58, true, (63141/125000)⟩⟩, ⟨.polynomial 33, [46, 17, 11], ⟨18, true, (23479/50000)⟩⟩, ⟨.polynomial 34, [18, 6, 8], ⟨89, true, (52263/100000)⟩⟩, ⟨.polynomial 35, [26, 97, 14], ⟨239, true, (17393/40000)⟩⟩, ⟨.polynomial 65, [102, 97, 24], ⟨248, true, (2909/10000)⟩⟩, ⟨.polynomial 36, [13, 98, 24], ⟨258, true, (427917/1000000)⟩⟩, ⟨.polynomial 37, [34, 56, 88], ⟨127, true, (347349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [88, 100, 109, 29, 36, 73], ⟨279, false, (24799/50000)⟩⟩]
def state13 : List Endpoint := [⟨279, false, (24799/50000)⟩, ⟨127, true, (347349/1000000)⟩, ⟨258, true, (427917/1000000)⟩, ⟨248, true, (2909/10000)⟩, ⟨239, true, (17393/40000)⟩, ⟨89, true, (52263/100000)⟩, ⟨18, true, (23479/50000)⟩, ⟨58, true, (63141/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨279, false, (24799/50000)⟩, ⟨127, true, (347349/1000000)⟩, ⟨258, true, (427917/1000000)⟩, ⟨248, true, (2909/10000)⟩, ⟨239, true, (17393/40000)⟩, ⟨89, true, (52263/100000)⟩, ⟨18, true, (23479/50000)⟩, ⟨58, true, (63141/125000)⟩, ⟨14, true, (429563/1000000)⟩, ⟨45, true, (426429/1000000)⟩, ⟨34, true, (273/625)⟩, ⟨28, true, (345703/1000000)⟩, ⟨679, true, (58251/500000)⟩, ⟨257, true, (81979/500000)⟩, ⟨456, true, (240429/1000000)⟩, ⟨168, true, (50819/250000)⟩, ⟨356, true, (294641/1000000)⟩, ⟨48, true, (119693/500000)⟩, ⟨68, true, (13857/100000)⟩, ⟨148, true, (191909/1000000)⟩, ⟨27, true, (159703/1000000)⟩, ⟨189, true, (31189/250000)⟩, ⟨146, true, (208829/1000000)⟩, ⟨139, true, (14557/100000)⟩, ⟨126, true, (61349/500000)⟩, ⟨17, true, (161117/500000)⟩, ⟨289, true, (722429/1000000)⟩, ⟨128, true, (709157/1000000)⟩, ⟨245, true, (121193/500000)⟩, ⟨16, true, (63867/500000)⟩, ⟨127, false, (95883/200000)⟩, ⟨149, true, (95777/1000000)⟩, ⟨36, true, (37453/250000)⟩, ⟨158, false, (44790271981/62500000000)⟩, ⟨148, false, (325274268039/500000000000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨134, false, (172627927161/200000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨125, false, (10028326927/12500000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨18, false, (697719/1000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨58, false, (403345442617/500000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨45, false, (309299510257/500000000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (29445083631/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 20, 22, 24, 25, 30, 32, 33, 35, 36, 45, 48, 49, 50, 53, 63, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [52, 64, 73, 20, 9, 28, 56], ⟨457, true, (23647/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [53, 65, 74, 21, 9, 71, 20], ⟨147, true, (331471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [54, 66, 75, 22, 19, 5], ⟨478, true, (3301/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [55, 67, 76, 23, 10, 5], ⟨578, true, (92931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [56, 68, 77, 24, 10, 31], ⟨178, true, (58701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [57, 69, 78, 25, 10, 31], ⟨789, true, (49603/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 22, 81, 38, 80, 29, 60], ⟨169, true, (98699/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [56, 21, 82, 83, 17, 84], ⟨36, true, (154203/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (154203/1000000)⟩, ⟨169, true, (98699/1000000)⟩, ⟨789, true, (49603/200000)⟩, ⟨178, true, (58701/250000)⟩, ⟨578, true, (92931/500000)⟩, ⟨478, true, (3301/31250)⟩, ⟨147, true, (331471/1000000)⟩, ⟨457, true, (23647/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [56, 30, 37, 84, 28, 77, 9], ⟨267, true, (73433/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [57, 31, 38, 85, 20, 12, 36], ⟨268, true, (90763/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [58, 32, 39, 86, 83, 7, 5], ⟨678, true, (114213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [55, 73, 80, 83, 89, 3, 87], ⟨67, true, (102157/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [42, 65, 3, 36, 15, 31, 9], ⟨468, true, (168001/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [43, 66, 4, 37, 39, 34, 7], ⟨689, true, (136121/500000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [52, 3, 78, 5, 17, 1], ⟨478, true, (109869/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 27, 80, 6, 94, 40, 89], ⟨16, true, (135983/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (135983/1000000)⟩, ⟨478, true, (109869/1000000)⟩, ⟨689, true, (136121/500000)⟩, ⟨468, true, (168001/1000000)⟩, ⟨67, true, (102157/1000000)⟩, ⟨678, true, (114213/1000000)⟩, ⟨268, true, (90763/250000)⟩, ⟨267, true, (73433/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,3, false⟩, [53, 2, 81, 6, 87, 20], ⟨236, true, (192121/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [54, 3, 82, 7, 44, 83], ⟨126, true, (62607/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,1, true⟩, [55, 4, 83, 8, 60, 52, 49], ⟨146, false, (441827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [56, 5, 84, 9, 60, 52, 73], ⟨156, false, (83613/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [57, 6, 85, 10, 57], ⟨689, false, (410657/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [56, 10, 78, 79, 44, 14, 42], ⟨179, true, (117289/1000000)⟩⟩, ⟨.polynomial 40, [75, 11], ⟨128, true, (714063/1000000)⟩⟩, ⟨.polynomial 41, [12, 35], ⟨289, true, (147513/200000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (147513/200000)⟩, ⟨128, true, (714063/1000000)⟩, ⟨179, true, (117289/1000000)⟩, ⟨689, false, (410657/1000000)⟩, ⟨156, false, (83613/200000)⟩, ⟨146, false, (441827/1000000)⟩, ⟨126, true, (62607/500000)⟩, ⟨236, true, (192121/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨289, true, (147513/200000)⟩, ⟨128, true, (714063/1000000)⟩, ⟨179, true, (117289/1000000)⟩, ⟨689, false, (410657/1000000)⟩, ⟨156, false, (83613/200000)⟩, ⟨146, false, (441827/1000000)⟩, ⟨126, true, (62607/500000)⟩, ⟨236, true, (192121/1000000)⟩, ⟨16, true, (135983/1000000)⟩, ⟨478, true, (109869/1000000)⟩, ⟨468, true, (168001/1000000)⟩, ⟨67, true, (102157/1000000)⟩, ⟨678, true, (114213/1000000)⟩, ⟨268, true, (90763/250000)⟩, ⟨267, true, (73433/500000)⟩, ⟨169, true, (98699/1000000)⟩, ⟨178, true, (58701/250000)⟩, ⟨578, true, (92931/500000)⟩, ⟨147, true, (331471/1000000)⟩, ⟨457, true, (23647/125000)⟩, ⟨279, false, (24799/50000)⟩, ⟨58, true, (63141/125000)⟩, ⟨45, true, (426429/1000000)⟩, ⟨28, true, (345703/1000000)⟩, ⟨257, true, (81979/500000)⟩, ⟨168, true, (50819/250000)⟩, ⟨68, true, (13857/100000)⟩, ⟨127, false, (95883/200000)⟩, ⟨158, false, (44790271981/62500000000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨134, false, (172627927161/200000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨125, false, (10028326927/12500000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨18, false, (697719/1000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨58, false, (403345442617/500000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 24, 31, 33, 35, 37, 39, 42, 54, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [8, 11, 46], ⟨17, true, (16557/50000)⟩⟩, ⟨.polynomial 44, [9, 27, 26], ⟨18, true, (477829/1000000)⟩⟩, ⟨.polynomial 45, [9, 8, 55], ⟨123, true, (82067/200000)⟩⟩, ⟨.polynomial 46, [65, 60, 12], ⟨248, true, (295869/1000000)⟩⟩, ⟨.polynomial 47, [28, 61, 21], ⟨258, true, (22141/50000)⟩⟩, ⟨.polynomial 48, [11, 19, 51], ⟨127, true, (9127/25000)⟩⟩, ⟨.polynomial 66, [39, 12, 19], ⟨168, false, (339427/1000000)⟩⟩, ⟨.polynomial 3, [40, 1, 64], ⟨178, false, (369613/1000000)⟩⟩]
def state17 : List Endpoint := [⟨178, false, (369613/1000000)⟩, ⟨168, false, (339427/1000000)⟩, ⟨127, true, (9127/25000)⟩, ⟨258, true, (22141/50000)⟩, ⟨248, true, (295869/1000000)⟩, ⟨123, true, (82067/200000)⟩, ⟨18, true, (477829/1000000)⟩, ⟨17, true, (16557/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 67, [60, 58, 24], ⟨138, true, (105201/250000)⟩⟩, ⟨.polynomial 49, [60, 59, 21], ⟨368, true, (300213/1000000)⟩⟩, ⟨.polynomial 68, [80, 23, 33, 16, 43], ⟨26, true, (9309/100000)⟩⟩, ⟨.polynomial 5, [81, 11, 34, 70, 44], ⟨29, true, (131851/1000000)⟩⟩, ⟨.polynomial 7, [13, 70, 71, 25, 43], ⟨126, true, (125741/1000000)⟩⟩, ⟨.polynomial 69, [84, 62, 35, 8, 54], ⟨245, true, (133123/500000)⟩⟩, ⟨.polynomial 51, [75, 67, 1, 68, 51], ⟨156, true, (87581/500000)⟩⟩, ⟨.polynomial 52, [78, 61, 2, 33, 42], ⟨146, true, (213973/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (213973/1000000)⟩, ⟨156, true, (87581/500000)⟩, ⟨245, true, (133123/500000)⟩, ⟨126, true, (125741/1000000)⟩, ⟨29, true, (131851/1000000)⟩, ⟨26, true, (9309/100000)⟩, ⟨368, true, (300213/1000000)⟩, ⟨138, true, (105201/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [17, 63, 75, 64, 51], ⟨189, true, (5013/40000)⟩⟩, ⟨.polynomial 70, [70, 0, 8, 32, 10], ⟨139, true, (156699/1000000)⟩⟩, ⟨.polynomial 71, [26, 8, 44, 71, 11], ⟨36, true, (158239/1000000)⟩⟩, ⟨.polynomial 14, [6, 9, 32, 72, 12], ⟨236, true, (210687/1000000)⟩⟩, ⟨.polynomial 72, [33, 35, 78, 45, 23], ⟨126, true, (33323/250000)⟩⟩, ⟨.polynomial 15, [20, 78, 87, 15, 13], ⟨27, true, (175179/1000000)⟩⟩, ⟨.polynomial 16, [43, 79, 88, 17, 67], ⟨578, true, (188831/1000000)⟩⟩, ⟨.polynomial 54, [21, 80, 89, 24, 68], ⟨178, true, (14839/62500)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (14839/62500)⟩, ⟨578, true, (188831/1000000)⟩, ⟨27, true, (175179/1000000)⟩, ⟨126, true, (33323/250000)⟩, ⟨236, true, (210687/1000000)⟩, ⟨36, true, (158239/1000000)⟩, ⟨139, true, (156699/1000000)⟩, ⟨189, true, (5013/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 17, [20, 72, 25, 73, 58], ⟨148, true, (97793/500000)⟩⟩, ⟨.polynomial 73, [21, 37, 82, 35, 57], ⟨478, true, (22229/200000)⟩⟩, ⟨.polynomial 18, [1, 15, 27, 95, 22, 34, 62], ⟨68, true, (143529/1000000)⟩⟩, ⟨.polynomial 58, [81, 40, 12, 91, 80, 22, 60], ⟨356, true, (313781/1000000)⟩⟩, ⟨.polynomial 60, [74, 28, 40, 87, 4, 86, 48], ⟨168, true, (209821/1000000)⟩⟩, ⟨.polynomial 22, [51, 82, 97, 85, 98, 83, 72], ⟨456, true, (242577/1000000)⟩⟩, ⟨.polynomial 61, [16, 82, 49, 27, 92, 84, 60], ⟨257, true, (89321/500000)⟩⟩, ⟨.polynomial 26, [6, 91, 32, 1, 27, 16, 67], ⟨568, true, (2237/8000)⟩⟩]
def state20 : List Endpoint := [⟨568, true, (2237/8000)⟩, ⟨257, true, (89321/500000)⟩, ⟨456, true, (242577/1000000)⟩, ⟨168, true, (209821/1000000)⟩, ⟨356, true, (313781/1000000)⟩, ⟨68, true, (143529/1000000)⟩, ⟨478, true, (22229/200000)⟩, ⟨148, true, (97793/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [45, 34, 32, 78, 90, 8, 59], ⟨689, true, (55591/200000)⟩⟩, ⟨.polynomial 27, [16, 47, 33, 79, 92, 45, 66], ⟨679, true, (30323/250000)⟩⟩, ⟨.polynomial 63, [104, 1, 32, 92, 57, 49, 67], ⟨69, true, (1971/15625)⟩⟩, ⟨.polynomial 74, [105, 47, 14, 101, 43, 92, 27], ⟨26, true, (96491/1000000)⟩⟩, ⟨.polynomial 28, [14, 102, 93], ⟨28, true, (361179/1000000)⟩⟩, ⟨.polynomial 29, [106, 105, 7], ⟨45, true, (428577/1000000)⟩⟩, ⟨.polynomial 30, [107, 46, 22], ⟨14, true, (110739/250000)⟩⟩, ⟨.polynomial 31, [107, 79, 43], ⟨15, false, (28607/50000)⟩⟩]
def state21 : List Endpoint := [⟨15, false, (28607/50000)⟩, ⟨14, true, (110739/250000)⟩, ⟨45, true, (428577/1000000)⟩, ⟨28, true, (361179/1000000)⟩, ⟨26, true, (96491/1000000)⟩, ⟨69, true, (1971/15625)⟩, ⟨679, true, (30323/250000)⟩, ⟨689, true, (55591/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨15, false, (28607/50000)⟩, ⟨14, true, (110739/250000)⟩, ⟨45, true, (428577/1000000)⟩, ⟨28, true, (361179/1000000)⟩, ⟨26, true, (96491/1000000)⟩, ⟨69, true, (1971/15625)⟩, ⟨679, true, (30323/250000)⟩, ⟨689, true, (55591/200000)⟩, ⟨568, true, (2237/8000)⟩, ⟨257, true, (89321/500000)⟩, ⟨456, true, (242577/1000000)⟩, ⟨168, true, (209821/1000000)⟩, ⟨356, true, (313781/1000000)⟩, ⟨68, true, (143529/1000000)⟩, ⟨478, true, (22229/200000)⟩, ⟨148, true, (97793/500000)⟩, ⟨578, true, (188831/1000000)⟩, ⟨27, true, (175179/1000000)⟩, ⟨126, true, (33323/250000)⟩, ⟨236, true, (210687/1000000)⟩, ⟨36, true, (158239/1000000)⟩, ⟨139, true, (156699/1000000)⟩, ⟨189, true, (5013/40000)⟩, ⟨146, true, (213973/1000000)⟩, ⟨245, true, (133123/500000)⟩, ⟨29, true, (131851/1000000)⟩, ⟨17, true, (16557/50000)⟩, ⟨289, true, (147513/200000)⟩, ⟨128, true, (714063/1000000)⟩, ⟨146, false, (441827/1000000)⟩, ⟨16, true, (135983/1000000)⟩, ⟨267, true, (73433/500000)⟩, ⟨127, false, (95883/200000)⟩, ⟨158, false, (44790271981/62500000000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨125, false, (10028326927/12500000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨18, false, (697719/1000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 39, 40, 41, 45, 48, 54, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [71, 13, 8], ⟨58, true, (258077/500000)⟩⟩, ⟨.polynomial 33, [31, 14, 12], ⟨18, true, (489333/1000000)⟩⟩, ⟨.polynomial 34, [15, 7, 9], ⟨89, true, (136907/250000)⟩⟩, ⟨.polynomial 75, [22, 21, 59], ⟨123, true, (436979/1000000)⟩⟩, ⟨.polynomial 65, [69, 64, 18], ⟨248, true, (59429/200000)⟩⟩, ⟨.polynomial 36, [14, 65, 21], ⟨258, true, (460473/1000000)⟩⟩, ⟨.polynomial 37, [24, 37, 55], ⟨127, true, (186579/500000)⟩⟩, ⟨.polynomial 76, [17, 36], ⟨145, true, (137809/1000000)⟩⟩]
def state22 : List Endpoint := [⟨145, true, (137809/1000000)⟩, ⟨127, true, (186579/500000)⟩, ⟨258, true, (460473/1000000)⟩, ⟨248, true, (59429/200000)⟩, ⟨123, true, (436979/1000000)⟩, ⟨89, true, (136907/250000)⟩, ⟨18, true, (489333/1000000)⟩, ⟨58, true, (258077/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 77, [0], ⟨134, false, (862191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [57, 69, 78, 26, 34, 44], ⟨279, false, (123787/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [58, 70, 79, 27, 12, 34, 62], ⟨457, true, (194357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [59, 71, 80, 28, 12, 77, 26], ⟨147, true, (6727/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [60, 72, 81, 29, 11, 6], ⟨578, true, (194543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [61, 73, 82, 30, 11, 41], ⟨178, true, (59929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [62, 74, 83, 31, 11, 41], ⟨789, true, (25601/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 27, 86, 35, 85, 36, 65], ⟨169, true, (19981/200000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (19981/200000)⟩, ⟨789, true, (25601/100000)⟩, ⟨178, true, (59929/250000)⟩, ⟨578, true, (194543/1000000)⟩, ⟨147, true, (6727/20000)⟩, ⟨457, true, (194357/1000000)⟩, ⟨279, false, (123787/250000)⟩, ⟨134, false, (862191/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [61, 39, 46, 88, 33, 81, 9], ⟨267, true, (19443/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [62, 40, 47, 89, 20, 12, 45], ⟨268, true, (186177/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [63, 41, 48, 90, 87, 32, 4], ⟨678, true, (29023/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [61, 77, 84, 87, 23, 39, 91], ⟨67, true, (103283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [61, 76, 38, 39, 84, 77], ⟨156, true, (90911/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,8, true⟩, [53, 70, 4, 39, 24, 64, 90], ⟨68, false, (17029/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [54, 71, 5, 40, 88, 10], ⟨146, true, (220551/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [55, 72, 6, 41, 18, 38, 37], ⟨468, true, (87311/500000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (87311/500000)⟩, ⟨146, true, (220551/1000000)⟩, ⟨68, false, (17029/62500)⟩, ⟨156, true, (90911/500000)⟩, ⟨67, true, (103283/1000000)⟩, ⟨678, true, (29023/250000)⟩, ⟨268, true, (186177/500000)⟩, ⟨267, true, (19443/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [56, 73, 7, 42, 51, 46, 9], ⟨689, true, (11217/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,2, false⟩, [62, 36, 7, 43, 98, 28], ⟨26, true, (50001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [63, 37, 8, 44, 22, 93], ⟨236, true, (5289/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [64, 38, 9, 45, 64], ⟨168, false, (322047/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,6, false⟩, [64, 9, 88, 11, 64], ⟨267, false, (58879/250000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [65, 10, 89, 12, 24, 5], ⟨478, true, (57057/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [20, 36, 91, 13, 103, 56, 100], ⟨16, true, (2152/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [66, 6, 92, 13, 70, 64, 81], ⟨156, false, (408457/1000000)⟩⟩]
def state25 : List Endpoint := [⟨156, false, (408457/1000000)⟩, ⟨16, true, (2152/15625)⟩, ⟨478, true, (57057/500000)⟩, ⟨267, false, (58879/250000)⟩, ⟨168, false, (322047/1000000)⟩, ⟨236, true, (5289/25000)⟩, ⟨26, true, (50001/500000)⟩, ⟨689, true, (11217/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨156, false, (408457/1000000)⟩, ⟨16, true, (2152/15625)⟩, ⟨478, true, (57057/500000)⟩, ⟨267, false, (58879/250000)⟩, ⟨168, false, (322047/1000000)⟩, ⟨236, true, (5289/25000)⟩, ⟨26, true, (50001/500000)⟩, ⟨689, true, (11217/40000)⟩, ⟨468, true, (87311/500000)⟩, ⟨146, true, (220551/1000000)⟩, ⟨68, false, (17029/62500)⟩, ⟨156, true, (90911/500000)⟩, ⟨67, true, (103283/1000000)⟩, ⟨678, true, (29023/250000)⟩, ⟨268, true, (186177/500000)⟩, ⟨267, true, (19443/125000)⟩, ⟨169, true, (19981/200000)⟩, ⟨178, true, (59929/250000)⟩, ⟨578, true, (194543/1000000)⟩, ⟨457, true, (194357/1000000)⟩, ⟨134, false, (862191/1000000)⟩, ⟨58, true, (258077/500000)⟩, ⟨15, false, (28607/50000)⟩, ⟨45, true, (428577/1000000)⟩, ⟨28, true, (361179/1000000)⟩, ⟨257, true, (89321/500000)⟩, ⟨168, true, (209821/1000000)⟩, ⟨68, true, (143529/1000000)⟩, ⟨126, true, (33323/250000)⟩, ⟨139, true, (156699/1000000)⟩, ⟨189, true, (5013/40000)⟩, ⟨127, false, (95883/200000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨16, false, (247074159123/1000000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨13, false, (149633514459/250000000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (36106192599/62500000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 31, 32, 34, 35, 41, 43, 45, 50, 53, 54, 64, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [33, 7, 57, 14, 33], ⟨689, false, (80271/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [33, 14, 50, 51, 30, 17, 31], ⟨179, true, (60659/500000)⟩⟩, ⟨.polynomial 40, [47, 15], ⟨128, true, (357971/500000)⟩⟩, ⟨.polynomial 78, [70, 4, 12], ⟨14, true, (451279/1000000)⟩⟩, ⟨.polynomial 43, [5, 16, 49], ⟨17, true, (334011/1000000)⟩⟩, ⟨.polynomial 44, [6, 32, 31], ⟨18, true, (245539/500000)⟩⟩, ⟨.polynomial 45, [11, 34, 58], ⟨123, true, (109463/250000)⟩⟩, ⟨.polynomial 46, [68, 63, 9], ⟨248, true, (150057/500000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (150057/500000)⟩, ⟨123, true, (109463/250000)⟩, ⟨18, true, (245539/500000)⟩, ⟨17, true, (334011/1000000)⟩, ⟨14, true, (451279/1000000)⟩, ⟨128, true, (357971/500000)⟩, ⟨179, true, (60659/500000)⟩, ⟨689, false, (80271/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [33, 64, 26], ⟨258, true, (93237/200000)⟩⟩, ⟨.polynomial 48, [37, 24, 54], ⟨127, true, (95459/250000)⟩⟩, ⟨.polynomial 3, [45, 0, 66], ⟨178, false, (352857/1000000)⟩⟩, ⟨.polynomial 79, [25, 68, 18], ⟨289, true, (745779/1000000)⟩⟩, ⟨.polynomial 67, [63, 61, 29], ⟨138, true, (106429/250000)⟩⟩, ⟨.polynomial 49, [63, 62, 26], ⟨368, true, (75523/250000)⟩⟩, ⟨.polynomial 5, [82, 2, 38, 72, 49], ⟨29, true, (67483/500000)⟩⟩, ⟨.polynomial 80, [9, 61, 80, 62, 37], ⟨189, true, (127141/1000000)⟩⟩]
def state27 : List Endpoint := [⟨189, true, (127141/1000000)⟩, ⟨29, true, (67483/500000)⟩, ⟨368, true, (75523/250000)⟩, ⟨138, true, (106429/250000)⟩, ⟨289, true, (745779/1000000)⟩, ⟨178, false, (352857/1000000)⟩, ⟨127, true, (95459/250000)⟩, ⟨258, true, (93237/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [68, 0, 3, 32, 20], ⟨139, true, (8439/50000)⟩⟩, ⟨.polynomial 71, [18, 3, 44, 69, 21], ⟨36, true, (170641/1000000)⟩⟩, ⟨.polynomial 14, [46, 4, 32, 70, 22], ⟨236, true, (2907/12500)⟩⟩, ⟨.polynomial 81, [47, 32, 33, 64, 23], ⟨267, true, (19447/125000)⟩⟩, ⟨.polynomial 81, [48, 33, 34, 65, 23], ⟨168, true, (212737/1000000)⟩⟩, ⟨.polynomial 72, [35, 37, 78, 0, 20], ⟨126, true, (7099/50000)⟩⟩, ⟨.polynomial 15, [17, 78, 86, 12, 11], ⟨27, true, (18867/100000)⟩⟩, ⟨.polynomial 16, [44, 79, 87, 14, 67], ⟨578, true, (195681/1000000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (195681/1000000)⟩, ⟨27, true, (18867/100000)⟩, ⟨126, true, (7099/50000)⟩, ⟨168, true, (212737/1000000)⟩, ⟨267, true, (19447/125000)⟩, ⟨236, true, (2907/12500)⟩, ⟨36, true, (170641/1000000)⟩, ⟨139, true, (8439/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [18, 80, 88, 21, 68], ⟨178, true, (120219/500000)⟩⟩, ⟨.polynomial 17, [17, 72, 22, 73, 61], ⟨148, true, (98697/500000)⟩⟩, ⟨.polynomial 73, [18, 39, 82, 34, 60], ⟨478, true, (114889/1000000)⟩⟩, ⟨.polynomial 82, [75, 33, 18, 94, 19, 93, 37], ⟨245, true, (147847/500000)⟩⟩, ⟨.polynomial 18, [2, 34, 25, 95, 20, 29, 65], ⟨68, true, (73379/500000)⟩⟩, ⟨.polynomial 58, [82, 43, 40, 92, 81, 20, 64], ⟨356, true, (64683/200000)⟩⟩, ⟨.polynomial 22, [53, 82, 96, 85, 97, 83, 72], ⟨456, true, (24291/100000)⟩⟩, ⟨.polynomial 61, [3, 82, 50, 24, 92, 84, 51], ⟨257, true, (190683/1000000)⟩⟩]
def state29 : List Endpoint := [⟨257, true, (190683/1000000)⟩, ⟨456, true, (24291/100000)⟩, ⟨356, true, (64683/200000)⟩, ⟨68, true, (73379/500000)⟩, ⟨245, true, (147847/500000)⟩, ⟨478, true, (114889/1000000)⟩, ⟨148, true, (98697/500000)⟩, ⟨178, true, (120219/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [6, 91, 29, 1, 24, 43, 69], ⟨568, true, (283769/1000000)⟩⟩, ⟨.polynomial 83, [82, 11, 89, 85, 96, 78, 37], ⟨237, true, (94713/1000000)⟩⟩, ⟨.polynomial 62, [48, 32, 22, 79, 91, 9, 65], ⟨689, true, (142769/500000)⟩⟩, ⟨.polynomial 27, [19, 15, 23, 80, 93, 48, 70], ⟨679, true, (124141/1000000)⟩⟩, ⟨.polynomial 63, [104, 1, 30, 93, 60, 52, 71], ⟨69, true, (16357/125000)⟩⟩, ⟨.polynomial 74, [105, 50, 15, 101, 38, 93, 26], ⟨26, true, (52159/500000)⟩⟩, ⟨.polynomial 28, [15, 102, 94], ⟨28, true, (37467/100000)⟩⟩, ⟨.polynomial 31, [105, 79, 39], ⟨15, false, (140633/250000)⟩⟩]
def state30 : List Endpoint := [⟨15, false, (140633/250000)⟩, ⟨28, true, (37467/100000)⟩, ⟨26, true, (52159/500000)⟩, ⟨69, true, (16357/125000)⟩, ⟨679, true, (124141/1000000)⟩, ⟨689, true, (142769/500000)⟩, ⟨237, true, (94713/1000000)⟩, ⟨568, true, (283769/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨15, false, (140633/250000)⟩, ⟨28, true, (37467/100000)⟩, ⟨26, true, (52159/500000)⟩, ⟨69, true, (16357/125000)⟩, ⟨679, true, (124141/1000000)⟩, ⟨689, true, (142769/500000)⟩, ⟨237, true, (94713/1000000)⟩, ⟨568, true, (283769/1000000)⟩, ⟨257, true, (190683/1000000)⟩, ⟨356, true, (64683/200000)⟩, ⟨68, true, (73379/500000)⟩, ⟨478, true, (114889/1000000)⟩, ⟨148, true, (98697/500000)⟩, ⟨578, true, (195681/1000000)⟩, ⟨27, true, (18867/100000)⟩, ⟨126, true, (7099/50000)⟩, ⟨168, true, (212737/1000000)⟩, ⟨267, true, (19447/125000)⟩, ⟨236, true, (2907/12500)⟩, ⟨36, true, (170641/1000000)⟩, ⟨139, true, (8439/50000)⟩, ⟨189, true, (127141/1000000)⟩, ⟨29, true, (67483/500000)⟩, ⟨17, true, (334011/1000000)⟩, ⟨14, true, (451279/1000000)⟩, ⟨16, true, (2152/15625)⟩, ⟨146, true, (220551/1000000)⟩, ⟨268, true, (186177/500000)⟩, ⟨127, false, (95883/200000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨123, false, (126316396361/200000000000)⟩, ⟨234, false, (155388360933/250000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨125, true, (5454788513/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 41, 49, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [59, 10, 7], ⟨58, true, (523527/1000000)⟩⟩, ⟨.polynomial 33, [26, 11, 17], ⟨18, true, (497223/1000000)⟩⟩, ⟨.polynomial 34, [12, 5, 7], ⟨89, true, (35197/62500)⟩⟩, ⟨.polynomial 65, [57, 53, 14], ⟨248, true, (300889/1000000)⟩⟩, ⟨.polynomial 36, [12, 54, 17], ⟨258, true, (119841/250000)⟩⟩, ⟨.polynomial 37, [20, 22, 45], ⟨127, true, (97639/250000)⟩⟩, ⟨.polynomial 84, [21, 33, 22], ⟨128, true, (727071/1000000)⟩⟩, ⟨.polynomial 85, [34, 58, 12], ⟨289, true, (187723/250000)⟩⟩]
def state31 : List Endpoint := [⟨289, true, (187723/250000)⟩, ⟨128, true, (727071/1000000)⟩, ⟨127, true, (97639/250000)⟩, ⟨258, true, (119841/250000)⟩, ⟨248, true, (300889/1000000)⟩, ⟨89, true, (35197/62500)⟩, ⟨18, true, (497223/1000000)⟩, ⟨58, true, (523527/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 2,9, false⟩, [47, 58, 65, 22, 30, 38], ⟨279, false, (7727/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [48, 59, 66, 23, 33, 64, 21], ⟨147, true, (42387/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [49, 60, 67, 24, 9, 5], ⟨578, true, (7991/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [50, 61, 68, 25, 9, 4], ⟨178, true, (243879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [51, 62, 69, 26, 9, 4], ⟨789, true, (261757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 22, 72, 32, 71, 33, 54], ⟨169, true, (20243/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [51, 40, 39, 74, 28, 68, 8], ⟨267, true, (162903/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [52, 41, 40, 75, 16, 11, 8], ⟨268, true, (381017/1000000)⟩⟩]
def state32 : List Endpoint := [⟨268, true, (381017/1000000)⟩, ⟨267, true, (162903/1000000)⟩, ⟨169, true, (20243/200000)⟩, ⟨789, true, (261757/1000000)⟩, ⟨178, true, (243879/1000000)⟩, ⟨578, true, (7991/40000)⟩, ⟨147, true, (42387/125000)⟩, ⟨279, false, (7727/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [53, 42, 41, 76, 73, 27, 4], ⟨678, true, (117431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 66, 71, 23, 19, 36, 77], ⟨67, true, (10631/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [53, 65, 33, 36, 71, 66], ⟨156, true, (37897/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [47, 59, 4, 34, 74, 9], ⟨146, true, (227459/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [48, 60, 5, 35, 16, 32, 31], ⟨468, true, (35801/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [49, 61, 6, 36, 14, 9], ⟨168, true, (213267/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [50, 62, 7, 37, 14, 43, 9], ⟨689, true, (288007/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,2, false⟩, [55, 1, 7, 38, 84, 24], ⟨26, true, (107081/1000000)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (107081/1000000)⟩, ⟨689, true, (288007/1000000)⟩, ⟨168, true, (213267/1000000)⟩, ⟨468, true, (35801/200000)⟩, ⟨146, true, (227459/1000000)⟩, ⟨156, true, (37897/200000)⟩, ⟨67, true, (10631/100000)⟩, ⟨678, true, (117431/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨26, true, (107081/1000000)⟩, ⟨689, true, (288007/1000000)⟩, ⟨168, true, (213267/1000000)⟩, ⟨468, true, (35801/200000)⟩, ⟨146, true, (227459/1000000)⟩, ⟨156, true, (37897/200000)⟩, ⟨67, true, (10631/100000)⟩, ⟨678, true, (117431/1000000)⟩, ⟨268, true, (381017/1000000)⟩, ⟨267, true, (162903/1000000)⟩, ⟨169, true, (20243/200000)⟩, ⟨178, true, (243879/1000000)⟩, ⟨578, true, (7991/40000)⟩, ⟨279, false, (7727/15625)⟩, ⟨248, true, (300889/1000000)⟩, ⟨15, false, (140633/250000)⟩, ⟨28, true, (37467/100000)⟩, ⟨679, true, (124141/1000000)⟩, ⟨257, true, (190683/1000000)⟩, ⟨68, true, (73379/500000)⟩, ⟨126, true, (7099/50000)⟩, ⟨139, true, (8439/50000)⟩, ⟨189, true, (127141/1000000)⟩, ⟨17, true, (334011/1000000)⟩, ⟨127, false, (95883/200000)⟩, ⟨368, false, (418301704697/1000000000000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (55706219441/100000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 20, 24, 25, 28, 32, 34, 39, 44, 45, 47, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [28, 2, 8, 20, 28], ⟨168, false, (38087/125000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,6, false⟩, [28, 8, 44, 10, 28], ⟨267, false, (234177/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [29, 9, 45, 11, 16, 5], ⟨478, true, (58457/500000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 1,6, true⟩, [30, 10, 46, 12, 23, 2], ⟨167, false, (24597/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [17, 21, 48, 13, 57, 27, 54], ⟨16, true, (34581/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [31, 6, 49, 13, 31], ⟨689, false, (98173/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [31, 13, 44, 45, 27, 16, 28], ⟨179, true, (62973/500000)⟩⟩, ⟨.polynomial 78, [59, 2, 11], ⟨14, true, (458783/1000000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (458783/1000000)⟩, ⟨179, true, (62973/500000)⟩, ⟨689, false, (98173/250000)⟩, ⟨16, true, (34581/250000)⟩, ⟨167, false, (24597/200000)⟩, ⟨478, true, (58457/500000)⟩, ⟨267, false, (234177/1000000)⟩, ⟨168, false, (38087/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [3, 14, 42], ⟨17, true, (168817/500000)⟩⟩, ⟨.polynomial 44, [4, 28, 11], ⟨18, true, (498349/1000000)⟩⟩, ⟨.polynomial 46, [56, 53, 7], ⟨248, true, (151457/500000)⟩⟩, ⟨.polynomial 47, [29, 54, 23], ⟨258, true, (241729/500000)⟩⟩, ⟨.polynomial 48, [32, 21, 46], ⟨127, true, (397883/1000000)⟩⟩, ⟨.polynomial 66, [33, 21, 15], ⟨128, true, (92033/125000)⟩⟩, ⟨.polynomial 3, [42, 1, 57], ⟨178, false, (33681/100000)⟩⟩, ⟨.polynomial 79, [23, 59, 16], ⟨289, true, (95253/125000)⟩⟩]
def state35 : List Endpoint := [⟨289, true, (95253/125000)⟩, ⟨178, false, (33681/100000)⟩, ⟨128, true, (92033/125000)⟩, ⟨127, true, (397883/1000000)⟩, ⟨258, true, (241729/500000)⟩, ⟨248, true, (151457/500000)⟩, ⟨18, true, (498349/1000000)⟩, ⟨17, true, (168817/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 67, [56, 54, 27], ⟨138, true, (429879/1000000)⟩⟩, ⟨.polynomial 80, [7, 52, 67, 53, 32], ⟨189, true, (26103/200000)⟩⟩, ⟨.polynomial 70, [59, 0, 1, 28, 17], ⟨139, true, (91317/500000)⟩⟩, ⟨.polynomial 86, [14, 58, 25, 60, 15], ⟨36, true, (184989/1000000)⟩⟩, ⟨.polynomial 81, [40, 27, 28, 54, 19], ⟨267, true, (85507/500000)⟩⟩, ⟨.polynomial 81, [41, 28, 29, 55, 19], ⟨168, true, (222513/1000000)⟩⟩, ⟨.polynomial 72, [30, 32, 66, 0, 16], ⟨126, true, (75451/500000)⟩⟩, ⟨.polynomial 15, [14, 66, 72, 10, 8], ⟨27, true, (203091/1000000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (203091/1000000)⟩, ⟨126, true, (75451/500000)⟩, ⟨168, true, (222513/1000000)⟩, ⟨267, true, (85507/500000)⟩, ⟨36, true, (184989/1000000)⟩, ⟨139, true, (91317/500000)⟩, ⟨189, true, (26103/200000)⟩, ⟨138, true, (429879/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [14, 67, 73, 10, 57], ⟨178, true, (122967/500000)⟩⟩, ⟨.polynomial 17, [14, 61, 11, 62, 54], ⟨148, true, (200863/1000000)⟩⟩, ⟨.polynomial 73, [15, 33, 69, 29, 53], ⟨478, true, (117449/1000000)⟩⟩, ⟨.polynomial 18, [1, 27, 13, 79, 16, 22, 57], ⟨68, true, (30323/200000)⟩⟩, ⟨.polynomial 58, [70, 36, 33, 76, 69, 16, 56], ⟨356, true, (20753/62500)⟩⟩, ⟨.polynomial 62, [37, 22, 13, 63, 73, 4, 53], ⟨689, true, (147813/500000)⟩⟩, ⟨.polynomial 27, [12, 9, 14, 64, 75, 37, 58], ⟨679, true, (5169/40000)⟩⟩, ⟨.polynomial 63, [84, 1, 21, 75, 47, 41, 59], ⟨69, true, (33757/250000)⟩⟩]
def state37 : List Endpoint := [⟨69, true, (33757/250000)⟩, ⟨679, true, (5169/40000)⟩, ⟨689, true, (147813/500000)⟩, ⟨356, true, (20753/62500)⟩, ⟨68, true, (30323/200000)⟩, ⟨478, true, (117449/1000000)⟩, ⟨148, true, (200863/1000000)⟩, ⟨178, true, (122967/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨69, true, (33757/250000)⟩, ⟨679, true, (5169/40000)⟩, ⟨689, true, (147813/500000)⟩, ⟨356, true, (20753/62500)⟩, ⟨68, true, (30323/200000)⟩, ⟨478, true, (117449/1000000)⟩, ⟨148, true, (200863/1000000)⟩, ⟨27, true, (203091/1000000)⟩, ⟨126, true, (75451/500000)⟩, ⟨168, true, (222513/1000000)⟩, ⟨267, true, (85507/500000)⟩, ⟨36, true, (184989/1000000)⟩, ⟨139, true, (91317/500000)⟩, ⟨189, true, (26103/200000)⟩, ⟨17, true, (168817/500000)⟩, ⟨14, true, (458783/1000000)⟩, ⟨16, true, (34581/250000)⟩, ⟨146, true, (227459/1000000)⟩, ⟨678, true, (117431/1000000)⟩, ⟨268, true, (381017/1000000)⟩, ⟨127, false, (95883/200000)⟩, ⟨289, false, (866709/1000000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨35, false, (214461/250000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (14658144561/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 23, 24, 27, 36, 39, 40, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [7, 38, 33], ⟨28, true, (389091/1000000)⟩⟩, ⟨.polynomial 33, [17, 5, 10], ⟨18, true, (128113/250000)⟩⟩, ⟨.polynomial 34, [6, 2, 4], ⟨89, true, (582269/1000000)⟩⟩, ⟨.polynomial 65, [39, 36, 8], ⟨248, true, (303449/1000000)⟩⟩, ⟨.polynomial 37, [12, 14, 33], ⟨127, true, (103729/250000)⟩⟩, ⟨.polynomial 84, [13, 24, 14], ⟨128, true, (11788/15625)⟩⟩, ⟨.polynomial 87, [16, 39, 24], ⟨268, true, (76289/200000)⟩⟩, ⟨.polynomial 85, [0, 41, 9], ⟨289, true, (770071/1000000)⟩⟩]
def state38 : List Endpoint := [⟨289, true, (770071/1000000)⟩, ⟨268, true, (76289/200000)⟩, ⟨128, true, (11788/15625)⟩, ⟨127, true, (103729/250000)⟩, ⟨248, true, (303449/1000000)⟩, ⟨89, true, (582269/1000000)⟩, ⟨18, true, (128113/250000)⟩, ⟨28, true, (389091/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [36, 41, 46, 15, 23, 45, 14], ⟨147, true, (171339/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [37, 42, 47, 16, 7, 3], ⟨178, true, (126181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [38, 43, 48, 17, 7, 2], ⟨789, true, (53877/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 14, 51, 22, 50, 23, 41], ⟨169, true, (102717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [38, 29, 28, 53, 19, 48, 7], ⟨267, true, (85899/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [39, 30, 29, 54, 12, 9, 7], ⟨268, true, (9787/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [40, 31, 30, 55, 52, 19, 4], ⟨678, true, (7443/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [35, 44, 2, 23, 11, 21, 20], ⟨468, true, (183421/1000000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (183421/1000000)⟩, ⟨678, true, (7443/62500)⟩, ⟨268, true, (9787/25000)⟩, ⟨267, true, (85899/500000)⟩, ⟨169, true, (102717/1000000)⟩, ⟨789, true, (53877/200000)⟩, ⟨178, true, (126181/500000)⟩, ⟨147, true, (171339/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [36, 45, 3, 24, 10, 6], ⟨168, true, (225783/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [37, 46, 4, 25, 9, 30, 6], ⟨689, true, (298291/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,1, false⟩, [41, 1, 4, 26, 41], ⟨126, false, (21043/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,9, false⟩, [42, 2, 5, 27, 54, 40], ⟨269, false, (82443/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [43, 3, 6, 28, 43], ⟨168, false, (285311/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, false⟩, [44, 11, 54, 16, 63, 20], ⟨27, true, (205497/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,1, false⟩, [44, 7, 55, 9, 3, 45], ⟨127, false, (476881/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,6, false⟩, [45, 8, 56, 10, 45], ⟨267, false, (5813/25000)⟩⟩]
def state40 : List Endpoint := [⟨267, false, (5813/25000)⟩, ⟨127, false, (476881/1000000)⟩, ⟨27, true, (205497/1000000)⟩, ⟨168, false, (285311/1000000)⟩, ⟨269, false, (82443/500000)⟩, ⟨126, false, (21043/100000)⟩, ⟨689, true, (298291/1000000)⟩, ⟨168, true, (225783/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 2,9, false⟩, [46, 9, 57, 11, 4, 45], ⟨279, false, (487759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [47, 10, 58, 12, 21, 9], ⟨478, true, (23929/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 27, 60, 13, 68, 40, 65], ⟨16, true, (139643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [48, 9, 61, 13, 48], ⟨689, false, (382229/1000000)⟩⟩, ⟨.polynomial 0, [6, 66, 61], ⟨28, true, (391497/1000000)⟩⟩, ⟨.polynomial 44, [2, 33, 12], ⟨18, true, (517041/1000000)⟩⟩, ⟨.polynomial 46, [66, 63, 4], ⟨248, true, (61129/200000)⟩⟩, ⟨.polynomial 66, [39, 17, 14], ⟨128, true, (153633/200000)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (153633/200000)⟩, ⟨248, true, (61129/200000)⟩, ⟨18, true, (517041/1000000)⟩, ⟨28, true, (391497/1000000)⟩, ⟨689, false, (382229/1000000)⟩, ⟨16, true, (139643/1000000)⟩, ⟨478, true, (23929/200000)⟩, ⟨279, false, (487759/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨128, true, (153633/200000)⟩, ⟨248, true, (61129/200000)⟩, ⟨18, true, (517041/1000000)⟩, ⟨28, true, (391497/1000000)⟩, ⟨689, false, (382229/1000000)⟩, ⟨16, true, (139643/1000000)⟩, ⟨267, false, (5813/25000)⟩, ⟨127, false, (476881/1000000)⟩, ⟨168, false, (285311/1000000)⟩, ⟨678, true, (7443/62500)⟩, ⟨268, true, (9787/25000)⟩, ⟨169, true, (102717/1000000)⟩, ⟨147, true, (171339/500000)⟩, ⟨126, true, (75451/500000)⟩, ⟨268, false, (88921540199/200000000000)⟩, ⟨128, false, (6466348219/7812500000)⟩, ⟨258, false, (19497310943/25000000000)⟩, ⟨124, false, (869840119269/1000000000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨28, false, (116717006159/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (145551345459/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨124, true, (40929270243/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 8, 9, 11, 17, 18, 20, 23, 40, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 69, 70, 73, 74] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [28, 10, 3, 13, 15], ⟨26, true, (115363/1000000)⟩⟩, ⟨.polynomial 52, [26, 21, 14, 13, 8], ⟨146, true, (118073/500000)⟩⟩, ⟨.polynomial 81, [15, 11, 12, 22, 10], ⟨267, true, (2978/15625)⟩⟩, ⟨.polynomial 81, [16, 12, 13, 23, 9], ⟨168, true, (29233/125000)⟩⟩, ⟨.polynomial 72, [14, 15, 28, 0, 8], ⟨126, true, (20263/125000)⟩⟩, ⟨.polynomial 54, [7, 28, 31, 5, 24], ⟨178, true, (64003/250000)⟩⟩, ⟨.polynomial 17, [7, 27, 6, 28, 22], ⟨148, true, (102843/500000)⟩⟩, ⟨.polynomial 88, [8, 3, 17, 0, 22], ⟨468, true, (45911/250000)⟩⟩]
def state42 : List Endpoint := [⟨468, true, (45911/250000)⟩, ⟨148, true, (102843/500000)⟩, ⟨178, true, (64003/250000)⟩, ⟨126, true, (20263/125000)⟩, ⟨168, true, (29233/125000)⟩, ⟨267, true, (2978/15625)⟩, ⟨146, true, (118073/500000)⟩, ⟨26, true, (115363/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [9, 17, 31, 0, 22], ⟨478, true, (3007/25000)⟩⟩, ⟨.polynomial 18, [2, 8, 9, 36, 10, 14, 26], ⟨68, true, (39619/250000)⟩⟩, ⟨.polynomial 89, [33, 15, 36, 5, 13, 30, 18], ⟨27, true, (225969/1000000)⟩⟩, ⟨.polynomial 33, [16, 1, 7], ⟨18, true, (531983/1000000)⟩⟩, ⟨.polynomial 37, [7, 9, 32], ⟨127, true, (6964/15625)⟩⟩, ⟨.polynomial 90, [0, 36, 7], ⟨128, true, (198677/250000)⟩⟩, ⟨.polynomial 90, [1, 29, 37], ⟨178, false, (288997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [34, 38, 41, 4, 3, 1], ⟨178, true, (66069/250000)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (66069/250000)⟩, ⟨178, false, (288997/1000000)⟩, ⟨128, true, (198677/250000)⟩, ⟨127, true, (6964/15625)⟩, ⟨18, true, (531983/1000000)⟩, ⟨27, true, (225969/1000000)⟩, ⟨68, true, (39619/250000)⟩, ⟨478, true, (3007/25000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨178, true, (66069/250000)⟩, ⟨178, false, (288997/1000000)⟩, ⟨478, true, (3007/25000)⟩, ⟨126, true, (20263/125000)⟩, ⟨267, true, (2978/15625)⟩, ⟨146, true, (118073/500000)⟩, ⟨16, true, (139643/1000000)⟩, ⟨127, false, (476881/1000000)⟩, ⟨14, false, (697719/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 7, 11, 13, 14, 21, 23, 34, 36, 39, 42, 43] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [8, 5, 6, 12, 11, 2, 0], ⟨678, true, (121289/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, true⟩, [8, 10, 5, 4, 11, 2], ⟨678, false, (14533/125000)⟩⟩]
def state44 : List Endpoint := [⟨678, false, (14533/125000)⟩, ⟨678, true, (121289/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 1) (u := 0) (low := (121289/1000000)) (high := (14533/125000))
    hstate44 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  exact Stage1.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmpm
