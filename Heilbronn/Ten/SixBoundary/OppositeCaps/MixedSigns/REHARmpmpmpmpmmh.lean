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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpmpmpmm

/-! The scalar contradiction of the HA/RE route Rmpmpmpmpmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmpmmh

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

def splitBox : Box := [((12521/100000),(434391/1000000)), ((124069/1000000),(457903/1000000)), ((13329/25000),(108351/125000)), ((132909/250000),(108351/125000)), ((106319/200000),(108351/125000)), ((551763/1000000),(87479/100000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((811457/1000000),1), ((12521/100000),(54363/125000)), ((125907/400000),(252733/500000)), ((72289/100000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27264632913/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-51726124989/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((21055502447/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-78064579541/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((505226907/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-54935772929/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-329075703/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-90601756233/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1882740407/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((3236229001/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-22370236103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((768804577/16000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-21064863529/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-1618903019/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨18, false, (37479/50000)⟩, ⟨59, false, (96583901799/200000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨48, false, (370799/500000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨34, false, (101151689367/125000000000)⟩, ⟨25, false, (127105530371/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (40962811581/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (896265617/7812500000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (151301894907/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨34, true, (4273751077/12500000000)⟩, ⟨29, true, (22713119719/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87817433697/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (103965668823/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((103965668823/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (102247069103/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((102247069103/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (533279470791/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((533279470791/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (1104081/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((1104081/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (32807218307/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((32807218307/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (10881678961/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((10881678961/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11704913863/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11704913863/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (170410728163/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((170410728163/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (410106891933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((410106891933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (1104081/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((1104081/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (41245233477/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((41245233477/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (16312180099/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((16312180099/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (387274406127/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((387274406127/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (324794338869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((324794338869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (436899840621/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((436899840621/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (742739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((742739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (64974064981/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((64974064981/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (742739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((742739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (80476513389/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((80476513389/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87479/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87479/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (37479/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((37479/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (96583901799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((96583901799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87479/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87479/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (149372060809/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((149372060809/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (370799/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((370799/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (37479/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((37479/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (65873597053/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((65873597053/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (4060887129/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((4060887129/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (108351/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((108351/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (101151689367/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((101151689367/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (127105530371/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((127105530371/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (40962811581/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-40962811581/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (896265617/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-896265617/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (12945319129/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-12945319129/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (10635819073/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-10635819073/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (66789594423/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-66789594423/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (389817231731/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-389817231731/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (174463384169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-174463384169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (151301894907/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-151301894907/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (542546786319/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-542546786319/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106496035617/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106496035617/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4273751077/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4273751077/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (22713119719/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-22713119719/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (87817433697/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-87817433697/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(1,[236, 49]), (-1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 3 5 7 8 9
def clause : Clause := [[(-1,[578, 239]), (-1,[789, 235]), (1,[589, 237]), (-1,[579, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 3 4 5 9
def clause : Clause := [[(-1,[345, 279]), (-1,[459, 237]), (-1,[359, 247]), (1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (1,[479, 58]), (-1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 2 3 5 9
def clause : Clause := [[(-1,[235, 789]), (1,[359, 278]), (-1,[259, 378]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (-1,[347, 289]), (-1,[247, 389]), (1,[237, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,2,3,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (8,3,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [[(1,[158, 69]), (-1,[189, 56]), (-1,[589, 16]), (-1,[159, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [[(1,[126, 79]), (-1,[169, 27]), (-1,[269, 17]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (-1,[346, 29]), (-1,[46, 239]), (1,[36, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 9 5 1 6 8
def clause : Clause := [[(1,[156, 289]), (-1,[168, 259]), (-1,[568, 129]), (-1,[158, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 4 2 5 8 9
def clause : Clause := [[(1,[258, 349]), (-1,[589, 234]), (-1,[289, 345]), (-1,[259, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 7 2 5 8 9
def clause : Clause := [[(1,[258, 479]), (-1,[589, 247]), (-1,[289, 457]), (-1,[259, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,2,3,8,9⟩
def clause : Clause := [[(-1,[235, 589]), (1,[258, 359]), (-1,[259, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 7 2 3 8 9
def clause : Clause := [[(-1,[238, 579]), (1,[389, 257]), (-1,[289, 357]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨0,2,4,5,8⟩
def clause : Clause := [[(1,[24, 58]), (-1,[25, 48]), (-1,[28, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 4 2 7 8 9
def clause : Clause := [[(1,[278, 349]), (-1,[789, 234]), (-1,[289, 347]), (-1,[279, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (1,[479, 258]), (-1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨9,2,3,5,8⟩
def clause : Clause := [[(-1,[239, 589]), (-1,[259, 389]), (1,[289, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,2,5,7,9⟩
def clause : Clause := [[(-1,[258, 789]), (1,[278, 589]), (-1,[289, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,3,5,7,9⟩
def clause : Clause := [[(-1,[358, 789]), (1,[378, 589]), (-1,[389, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 7 8 2 5 1 9
def clause : Clause := [[(-1,[125, 789]), (-1,[159, 278]), (-1,[129, 578]), (1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (1,[567, 89]), (-1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,0,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 76, 41], ⟨45, true, (300721/1000000)⟩⟩, ⟨.polynomial 1, [90, 76, 88, 82, 29], ⟨28, true, (104393/1000000)⟩⟩, ⟨.polynomial 2, [85, 78, 84, 82, 28], ⟨36, true, (30861/250000)⟩⟩, ⟨.polynomial 3, [83, 78, 81, 79, 29], ⟨68, true, (137367/1000000)⟩⟩, ⟨.polynomial 4, [73, 52, 72, 57, 9], ⟨235, true, (64963/250000)⟩⟩, ⟨.polynomial 5, [73, 51, 72, 53, 22], ⟨138, true, (171389/1000000)⟩⟩, ⟨.polynomial 6, [75, 48, 71, 59, 11], ⟨245, true, (215371/1000000)⟩⟩, ⟨.polynomial 7, [72, 57, 71, 59, 25], ⟨147, true, (31111/200000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (31111/200000)⟩, ⟨245, true, (215371/1000000)⟩, ⟨138, true, (171389/1000000)⟩, ⟨235, true, (64963/250000)⟩, ⟨68, true, (137367/1000000)⟩, ⟨36, true, (30861/250000)⟩, ⟨28, true, (104393/1000000)⟩, ⟨45, true, (300721/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 42, 56, 46, 11], ⟨145, true, (13659/100000)⟩⟩, ⟨.polynomial 9, [57, 41, 55, 43, 10], ⟨359, true, (213107/1000000)⟩⟩, ⟨.polynomial 10, [72, 55, 69, 58, 26], ⟨156, true, (6303/50000)⟩⟩, ⟨.polynomial 11, [79, 45, 68, 59, 22], ⟨139, true, (9931/62500)⟩⟩, ⟨.polynomial 12, [77, 46, 69, 3, 23], ⟨149, true, (18901/200000)⟩⟩, ⟨.polynomial 13, [11, 59, 88, 80, 23], ⟨38, true, (113549/1000000)⟩⟩, ⟨.polynomial 14, [89, 45, 84, 47, 14], ⟨78, true, (87037/500000)⟩⟩, ⟨.polynomial 15, [82, 47, 69, 61, 25], ⟨389, true, (62909/500000)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (62909/500000)⟩, ⟨78, true, (87037/500000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨149, true, (18901/200000)⟩, ⟨139, true, (9931/62500)⟩, ⟨156, true, (6303/50000)⟩, ⟨359, true, (213107/1000000)⟩, ⟨145, true, (13659/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 48, 70, 50, 25], ⟨189, true, (36377/250000)⟩⟩, ⟨.polynomial 17, [61, 105, 73, 100, 83, 97, 40], ⟨236, true, (19837/200000)⟩⟩, ⟨.polynomial 18, [51, 95, 49, 17, 50, 97, 42], ⟨579, true, (107687/1000000)⟩⟩, ⟨.polynomial 19, [67, 15, 8, 5, 64, 94, 39], ⟨356, true, (40531/200000)⟩⟩, ⟨.polynomial 20, [53, 86, 51, 15, 1, 87, 20], ⟨237, true, (115669/1000000)⟩⟩, ⟨.polynomial 21, [54, 84, 52, 14, 53, 85, 34], ⟨579, true, (1141/10000)⟩⟩, ⟨.polynomial 22, [75, 77, 60, 1, 12, 86, 26], ⟨257, true, (165233/1000000)⟩⟩, ⟨.polynomial 23, [69, 107, 98, 89, 9, 83, 51], ⟨289, true, (296479/1000000)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (296479/1000000)⟩, ⟨257, true, (165233/1000000)⟩, ⟨579, true, (1141/10000)⟩, ⟨237, true, (115669/1000000)⟩, ⟨356, true, (40531/200000)⟩, ⟨579, true, (107687/1000000)⟩, ⟨236, true, (19837/200000)⟩, ⟨189, true, (36377/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 80, 69, 87, 75, 81, 39], ⟨146, true, (178007/1000000)⟩⟩, ⟨.polynomial 25, [73, 81, 70, 85, 5, 82, 40], ⟨156, true, (154701/1000000)⟩⟩, ⟨.polynomial 26, [113, 75, 101, 95, 24, 79, 55], ⟨258, true, (307333/1000000)⟩⟩, ⟨.polynomial 27, [115, 72, 107, 95, 112, 79, 54], ⟨246, true, (8847/62500)⟩⟩, ⟨.polynomial 28, [27, 73, 104, 80, 108, 76, 55], ⟨456, true, (195639/1000000)⟩⟩, ⟨.polynomial 29, [1, 17, 85, 81, 92, 74, 45], ⟨469, true, (19301/125000)⟩⟩, ⟨.polynomial 30, [91, 18, 86, 78, 90, 75, 46], ⟨569, true, (27759/200000)⟩⟩, ⟨.polynomial 31, [18, 13, 88, 82, 94, 76, 45], ⟨369, true, (105167/1000000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (105167/1000000)⟩, ⟨569, true, (27759/200000)⟩, ⟨469, true, (19301/125000)⟩, ⟨456, true, (195639/1000000)⟩, ⟨246, true, (8847/62500)⟩, ⟨258, true, (307333/1000000)⟩, ⟨156, true, (154701/1000000)⟩, ⟨146, true, (178007/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [119, 69, 5, 112, 30, 3, 54], ⟨246, true, (72501/500000)⟩⟩, ⟨.polynomial 33, [120, 69, 108, 97, 31, 73, 43], ⟨47, true, (24293/200000)⟩⟩, ⟨.polynomial 34, [0, 66, 105, 73, 111, 67, 56], ⟨479, true, (4903/50000)⟩⟩, ⟨.polynomial 35, [81, 109, 110, 80, 21, 9, 63], ⟨168, true, (62329/500000)⟩⟩, ⟨.polynomial 36, [82, 108, 111, 4, 22, 5, 64], ⟨689, true, (33079/250000)⟩⟩, ⟨.polynomial 37, [32, 68, 97, 80, 103, 70, 40], ⟨278, true, (6889/50000)⟩⟩, ⟨.polynomial 38, [86, 69, 72, 81, 26, 71, 41], ⟨178, true, (16503/125000)⟩⟩, ⟨.polynomial 39, [121, 70, 85, 110, 25, 17, 61], ⟨379, true, (160401/1000000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (160401/1000000)⟩, ⟨178, true, (16503/125000)⟩, ⟨278, true, (6889/50000)⟩, ⟨689, true, (33079/250000)⟩, ⟨168, true, (62329/500000)⟩, ⟨479, true, (4903/50000)⟩, ⟨47, true, (24293/200000)⟩, ⟨246, true, (72501/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [109, 71, 90, 16, 104, 24, 42], ⟨237, true, (122301/1000000)⟩⟩, ⟨.polynomial 41, [38, 113, 9], ⟨39, true, (321611/1000000)⟩⟩, ⟨.polynomial 42, [122, 118, 13], ⟨45, true, (381639/1000000)⟩⟩, ⟨.polynomial 43, [123, 117, 18], ⟨14, true, (364007/1000000)⟩⟩, ⟨.polynomial 44, [10, 29, 80], ⟨48, true, (388539/1000000)⟩⟩, ⟨.polynomial 45, [67, 30, 78], ⟨57, false, (151929/250000)⟩⟩, ⟨.polynomial 46, [42, 118, 9], ⟨89, true, (362683/1000000)⟩⟩, ⟨.polynomial 47, [6, 111, 97], ⟨234, true, (308301/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (308301/1000000)⟩, ⟨89, true, (362683/1000000)⟩, ⟨57, false, (151929/250000)⟩, ⟨48, true, (388539/1000000)⟩, ⟨14, true, (364007/1000000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨39, true, (321611/1000000)⟩, ⟨237, true, (122301/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨234, true, (308301/1000000)⟩, ⟨89, true, (362683/1000000)⟩, ⟨57, false, (151929/250000)⟩, ⟨48, true, (388539/1000000)⟩, ⟨14, true, (364007/1000000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨39, true, (321611/1000000)⟩, ⟨379, true, (160401/1000000)⟩, ⟨178, true, (16503/125000)⟩, ⟨278, true, (6889/50000)⟩, ⟨168, true, (62329/500000)⟩, ⟨479, true, (4903/50000)⟩, ⟨47, true, (24293/200000)⟩, ⟨246, true, (72501/500000)⟩, ⟨369, true, (105167/1000000)⟩, ⟨569, true, (27759/200000)⟩, ⟨469, true, (19301/125000)⟩, ⟨456, true, (195639/1000000)⟩, ⟨156, true, (154701/1000000)⟩, ⟨146, true, (178007/1000000)⟩, ⟨257, true, (165233/1000000)⟩, ⟨579, true, (1141/10000)⟩, ⟨236, true, (19837/200000)⟩, ⟨189, true, (36377/250000)⟩, ⟨78, true, (87037/500000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨149, true, (18901/200000)⟩, ⟨139, true, (9931/62500)⟩, ⟨359, true, (213107/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨147, true, (31111/200000)⟩, ⟨138, true, (171389/1000000)⟩, ⟨235, true, (64963/250000)⟩, ⟨36, true, (30861/250000)⟩, ⟨28, true, (104393/1000000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨59, false, (96583901799/200000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨48, false, (370799/500000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨25, false, (127105530371/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (40962811581/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87817433697/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 30, 31, 33, 34, 35, 36, 38, 39, 40, 42, 43, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 91, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 109, 110, 112, 113, 115, 120, 121, 122, 123, 124, 128, 130, 133, 134, 135, 136, 137] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [22, 81, 14], ⟨239, true, (37169/125000)⟩⟩, ⟨.polynomial 49, [14, 82, 17], ⟨249, true, (39241/100000)⟩⟩, ⟨.polynomial 50, [89, 11, 69], ⟨248, true, (16189/50000)⟩⟩, ⟨.polynomial 51, [88, 84, 18], ⟨259, true, (64959/200000)⟩⟩, ⟨.polynomial 52, [24, 13, 68], ⟨258, true, (396013/1000000)⟩⟩, ⟨.polynomial 53, [82, 12, 16], ⟨349, true, (351461/1000000)⟩⟩, ⟨.polynomial 54, [72, 70, 14], ⟨158, true, (214919/500000)⟩⟩, ⟨.polynomial 55, [71, 28, 70], ⟨589, true, (3001/10000)⟩⟩]
def state6 : List Endpoint := [⟨589, true, (3001/10000)⟩, ⟨158, true, (214919/500000)⟩, ⟨349, true, (351461/1000000)⟩, ⟨258, true, (396013/1000000)⟩, ⟨259, true, (64959/200000)⟩, ⟨248, true, (16189/50000)⟩, ⟨249, true, (39241/100000)⟩, ⟨239, true, (37169/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [107, 10], ⟨27, true, (113259/1000000)⟩⟩, ⟨.polynomial 57, [5, 71], ⟨59, true, (123019/1000000)⟩⟩, ⟨.polynomial 58, [109, 53], ⟨29, true, (128443/1000000)⟩⟩, ⟨.polynomial 59, [84, 46], ⟨389, true, (34307/250000)⟩⟩, ⟨.polynomial 60, [12], ⟨123, true, (308301/1000000)⟩⟩, ⟨.polynomial 61, [42], ⟨134, false, (86341/100000)⟩⟩, ⟨.polynomial 62, [93], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 100, 109, 112, 106, 97, 80], ⟨169, true, (13489/125000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨123, true, (308301/1000000)⟩, ⟨389, true, (34307/250000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨59, true, (123019/1000000)⟩, ⟨27, true, (113259/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [76, 88, 108, 49, 109, 89, 9], ⟨568, true, (183529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 89, 109, 50, 41, 88, 25], ⟨678, true, (56009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 90, 110, 51, 19, 6, 41], ⟨689, true, (171071/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 36, 113, 114, 22, 112], ⟨68, true, (2388/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [79, 37, 114, 115, 121, 20, 52], ⟨236, true, (18369/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [80, 38, 115, 116, 55, 18, 16], ⟨268, true, (22067/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [80, 41, 114, 117, 13, 109, 105], ⟨267, true, (120887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [80, 90, 47, 35, 124, 23, 112], ⟨237, true, (143537/1000000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (143537/1000000)⟩, ⟨267, true, (120887/1000000)⟩, ⟨268, true, (22067/125000)⟩, ⟨236, true, (18369/125000)⟩, ⟨68, true, (2388/15625)⟩, ⟨689, true, (171071/1000000)⟩, ⟨678, true, (56009/500000)⟩, ⟨568, true, (183529/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [76, 101, 111, 0, 22, 18], ⟨479, true, (107453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [77, 102, 112, 1, 111, 100, 54], ⟨157, true, (4487/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [78, 103, 113, 2, 108, 53, 52], ⟨179, true, (118309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 99, 111, 6, 25, 21, 53], ⟨469, true, (43481/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 100, 112, 7, 24, 56, 93], ⟨569, true, (143369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 101, 113, 8, 109, 36, 2], ⟨679, true, (73667/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [77, 97, 39, 117, 129, 35, 123], ⟨57, true, (45023/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [78, 98, 40, 118, 128, 126, 11], ⟨67, true, (20313/200000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (20313/200000)⟩, ⟨57, true, (45023/125000)⟩, ⟨679, true, (73667/500000)⟩, ⟨569, true, (143369/1000000)⟩, ⟨469, true, (43481/250000)⟩, ⟨179, true, (118309/1000000)⟩, ⟨157, true, (4487/20000)⟩, ⟨479, true, (107453/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨67, true, (20313/200000)⟩, ⟨57, true, (45023/125000)⟩, ⟨679, true, (73667/500000)⟩, ⟨569, true, (143369/1000000)⟩, ⟨469, true, (43481/250000)⟩, ⟨157, true, (4487/20000)⟩, ⟨479, true, (107453/1000000)⟩, ⟨267, true, (120887/1000000)⟩, ⟨268, true, (22067/125000)⟩, ⟨236, true, (18369/125000)⟩, ⟨68, true, (2388/15625)⟩, ⟨689, true, (171071/1000000)⟩, ⟨678, true, (56009/500000)⟩, ⟨568, true, (183529/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨123, true, (308301/1000000)⟩, ⟨389, true, (34307/250000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨59, true, (123019/1000000)⟩, ⟨589, true, (3001/10000)⟩, ⟨259, true, (64959/200000)⟩, ⟨239, true, (37169/125000)⟩, ⟨234, true, (308301/1000000)⟩, ⟨89, true, (362683/1000000)⟩, ⟨14, true, (364007/1000000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨39, true, (321611/1000000)⟩, ⟨178, true, (16503/125000)⟩, ⟨278, true, (6889/50000)⟩, ⟨168, true, (62329/500000)⟩, ⟨47, true, (24293/200000)⟩, ⟨246, true, (72501/500000)⟩, ⟨369, true, (105167/1000000)⟩, ⟨156, true, (154701/1000000)⟩, ⟨146, true, (178007/1000000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨139, true, (9931/62500)⟩, ⟨145, true, (13659/100000)⟩, ⟨147, true, (31111/200000)⟩, ⟨138, true, (171389/1000000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨59, false, (96583901799/200000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87817433697/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 28, 31, 32, 33, 36, 37, 38, 40, 41, 42, 44, 45, 46, 50, 51, 57, 59, 61, 62, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [54, 71, 30, 88, 22, 72, 21], ⟨579, true, (31167/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [54, 5, 85, 34, 99, 27, 93], ⟨16, true, (125539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [55, 6, 86, 35, 91, 87], ⟨126, true, (1588/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [55, 38, 0, 89, 27, 86, 85], ⟨346, true, (31367/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [56, 39, 1, 90, 92, 78, 44], ⟨467, true, (25033/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [55, 8, 89, 91, 95, 82, 23], ⟨368, true, (26357/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [55, 37, 14, 3, 28, 76, 27], ⟨569, true, (15389/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [54, 81, 85, 88, 108, 107, 106], ⟨27, true, (3659/25000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (3659/25000)⟩, ⟨569, true, (15389/100000)⟩, ⟨368, true, (26357/200000)⟩, ⟨467, true, (25033/250000)⟩, ⟨346, true, (31367/100000)⟩, ⟨126, true, (1588/15625)⟩, ⟨16, true, (125539/1000000)⟩, ⟨579, true, (31167/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [55, 82, 86, 89, 25, 97, 95], ⟨127, true, (362899/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [53, 77, 15, 80, 33, 99, 32], ⟨237, true, (20773/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 78, 16, 81, 6, 4, 44], ⟨367, true, (146891/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 79, 17, 82, 47, 42, 25], ⟨167, true, (12351/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [54, 80, 11, 81, 108, 49, 40], ⟨37, true, (225721/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [55, 81, 12, 82, 75, 33], ⟨57, false, (539773/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [56, 82, 13, 83, 107, 39], ⟨78, true, (94523/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,9, false⟩, [57, 83, 14, 84, 76, 75], ⟨79, false, (324089/500000)⟩⟩]
def state11 : List Endpoint := [⟨79, false, (324089/500000)⟩, ⟨78, true, (94523/500000)⟩, ⟨57, false, (539773/1000000)⟩, ⟨37, true, (225721/1000000)⟩, ⟨167, true, (12351/100000)⟩, ⟨367, true, (146891/1000000)⟩, ⟨237, true, (20773/125000)⟩, ⟨127, true, (362899/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 84, 15, 85, 95, 57, 54], ⟨137, true, (114677/500000)⟩⟩, ⟨.polynomial 63, [17, 29], ⟨58, true, (720433/1000000)⟩⟩, ⟨.polynomial 64, [5, 50, 99], ⟨34, true, (220093/500000)⟩⟩, ⟨.polynomial 65, [17, 19, 7], ⟨17, true, (175307/500000)⟩⟩, ⟨.polynomial 66, [18, 30, 51], ⟨18, true, (403029/1000000)⟩⟩, ⟨.polynomial 67, [21, 112, 23], ⟨79, true, (341899/1000000)⟩⟩, ⟨.polynomial 68, [32, 113, 33], ⟨89, true, (416903/1000000)⟩⟩, ⟨.polynomial 69, [13, 111, 104], ⟨234, true, (44023/125000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (44023/125000)⟩, ⟨89, true, (416903/1000000)⟩, ⟨79, true, (341899/1000000)⟩, ⟨18, true, (403029/1000000)⟩, ⟨17, true, (175307/500000)⟩, ⟨34, true, (220093/500000)⟩, ⟨58, true, (720433/1000000)⟩, ⟨137, true, (114677/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [33, 21, 100], ⟨123, true, (21349/62500)⟩⟩, ⟨.polynomial 71, [34, 109, 59], ⟨239, true, (345119/1000000)⟩⟩, ⟨.polynomial 72, [59, 110, 30], ⟨249, true, (205963/500000)⟩⟩, ⟨.polynomial 73, [113, 111, 20], ⟨259, true, (33989/100000)⟩⟩, ⟨.polynomial 74, [35, 112, 30], ⟨279, true, (361221/1000000)⟩⟩, ⟨.polynomial 75, [37, 113, 40], ⟨289, true, (440607/1000000)⟩⟩, ⟨.polynomial 76, [111, 19, 25], ⟨346, true, (340023/1000000)⟩⟩, ⟨.polynomial 77, [26, 102, 43], ⟨468, true, (6103/20000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (6103/20000)⟩, ⟨346, true, (340023/1000000)⟩, ⟨289, true, (440607/1000000)⟩, ⟨279, true, (361221/1000000)⟩, ⟨259, true, (33989/100000)⟩, ⟨249, true, (205963/500000)⟩, ⟨239, true, (345119/1000000)⟩, ⟨123, true, (21349/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨468, true, (6103/20000)⟩, ⟨346, true, (340023/1000000)⟩, ⟨289, true, (440607/1000000)⟩, ⟨279, true, (361221/1000000)⟩, ⟨259, true, (33989/100000)⟩, ⟨249, true, (205963/500000)⟩, ⟨239, true, (345119/1000000)⟩, ⟨123, true, (21349/62500)⟩, ⟨234, true, (44023/125000)⟩, ⟨89, true, (416903/1000000)⟩, ⟨79, true, (341899/1000000)⟩, ⟨18, true, (403029/1000000)⟩, ⟨17, true, (175307/500000)⟩, ⟨34, true, (220093/500000)⟩, ⟨58, true, (720433/1000000)⟩, ⟨137, true, (114677/500000)⟩, ⟨79, false, (324089/500000)⟩, ⟨78, true, (94523/500000)⟩, ⟨57, false, (539773/1000000)⟩, ⟨237, true, (20773/125000)⟩, ⟨127, true, (362899/1000000)⟩, ⟨27, true, (3659/25000)⟩, ⟨569, true, (15389/100000)⟩, ⟨467, true, (25033/250000)⟩, ⟨16, true, (125539/1000000)⟩, ⟨579, true, (31167/200000)⟩, ⟨67, true, (20313/200000)⟩, ⟨57, true, (45023/125000)⟩, ⟨157, true, (4487/20000)⟩, ⟨236, true, (18369/125000)⟩, ⟨689, true, (171071/1000000)⟩, ⟨568, true, (183529/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨59, true, (123019/1000000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨178, true, (16503/125000)⟩, ⟨168, true, (62329/500000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 27, 30, 31, 32, 33, 37, 41, 43, 45, 46, 47, 48, 51, 52, 59, 61, 63, 69, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 133] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [28, 68, 38], ⟨158, true, (224687/500000)⟩⟩, ⟨.polynomial 79, [69, 26, 68], ⟨589, true, (68367/200000)⟩⟩, ⟨.polynomial 80, [98, 39, 97, 15, 68], ⟨24, true, (182629/1000000)⟩⟩, ⟨.polynomial 1, [99, 17, 98, 43, 69], ⟨28, true, (113843/1000000)⟩⟩, ⟨.polynomial 81, [18, 93, 40, 15, 64], ⟨15, true, (66633/500000)⟩⟩, ⟨.polynomial 82, [95, 22, 19, 31, 23], ⟨68, true, (16813/100000)⟩⟩, ⟨.polynomial 4, [14, 84, 13, 88, 40], ⟨235, true, (65459/200000)⟩⟩, ⟨.polynomial 5, [14, 83, 95, 85, 65], ⟨138, true, (97449/500000)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (97449/500000)⟩, ⟨235, true, (65459/200000)⟩, ⟨68, true, (16813/100000)⟩, ⟨15, true, (66633/500000)⟩, ⟨28, true, (113843/1000000)⟩, ⟨24, true, (182629/1000000)⟩, ⟨589, true, (68367/200000)⟩, ⟨158, true, (224687/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 83, [3, 6, 22, 77, 51], ⟨59, true, (68801/500000)⟩⟩, ⟨.polynomial 9, [87, 7, 85, 78, 52], ⟨359, true, (126979/500000)⟩⟩, ⟨.polynomial 11, [17, 79, 94, 88, 62], ⟨139, true, (10377/62500)⟩⟩, ⟨.polynomial 13, [7, 87, 25, 99, 62], ⟨38, true, (4789/40000)⟩⟩, ⟨.polynomial 14, [26, 79, 21, 80, 54], ⟨78, true, (8139/40000)⟩⟩, ⟨.polynomial 15, [101, 11, 15, 89, 64], ⟨389, true, (187561/1000000)⟩⟩, ⟨.polynomial 84, [19, 83, 98, 85, 64], ⟨149, true, (10223/100000)⟩⟩, ⟨.polynomial 16, [99, 13, 17, 84, 65], ⟨189, true, (97459/500000)⟩⟩]
def state15 : List Endpoint := [⟨189, true, (97459/500000)⟩, ⟨149, true, (10223/100000)⟩, ⟨389, true, (187561/1000000)⟩, ⟨78, true, (8139/40000)⟩, ⟨38, true, (4789/40000)⟩, ⟨139, true, (10377/62500)⟩, ⟨359, true, (126979/500000)⟩, ⟨59, true, (68801/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [0, 106, 14, 40, 85, 10, 59], ⟨69, true, (93739/1000000)⟩⟩, ⟨.polynomial 86, [49, 38, 100, 29, 101, 43, 33], ⟨126, true, (105213/1000000)⟩⟩, ⟨.polynomial 22, [100, 21, 89, 37, 8, 104, 64], ⟨257, true, (26643/125000)⟩⟩, ⟨.polynomial 87, [32, 102, 20, 54, 110, 25, 72], ⟨36, true, (150677/1000000)⟩⟩, ⟨.polynomial 24, [101, 103, 95, 25, 21, 104, 76], ⟨146, true, (207709/1000000)⟩⟩, ⟨.polynomial 88, [60, 25, 52, 105, 20, 104, 69], ⟨156, true, (9137/50000)⟩⟩, ⟨.polynomial 89, [20, 30, 24, 104, 26, 101, 68], ⟨258, true, (83801/200000)⟩⟩, ⟨.polynomial 28, [60, 98, 113, 104, 114, 101, 88], ⟨456, true, (207221/1000000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (207221/1000000)⟩, ⟨258, true, (83801/200000)⟩, ⟨156, true, (9137/50000)⟩, ⟨146, true, (207709/1000000)⟩, ⟨36, true, (150677/1000000)⟩, ⟨257, true, (26643/125000)⟩, ⟨126, true, (105213/1000000)⟩, ⟨69, true, (93739/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [114, 39, 50, 102, 51, 99, 89], ⟨567, true, (16751/100000)⟩⟩, ⟨.polynomial 31, [10, 54, 109, 26, 30, 100, 80], ⟨369, true, (136879/1000000)⟩⟩, ⟨.polynomial 32, [121, 26, 3, 117, 22, 2, 87], ⟨246, true, (84417/500000)⟩⟩, ⟨.polynomial 33, [122, 97, 41, 113, 23, 100, 78], ⟨47, true, (125511/1000000)⟩⟩, ⟨.polynomial 91, [26, 114, 30, 101, 32, 98, 79], ⟨479, true, (31633/250000)⟩⟩, ⟨.polynomial 35, [105, 53, 43, 104, 17, 7, 95], ⟨168, true, (142943/1000000)⟩⟩, ⟨.polynomial 92, [112, 62, 71, 4, 111, 52, 63], ⟨469, true, (181733/1000000)⟩⟩, ⟨.polynomial 37, [24, 98, 35, 105, 37, 99, 76], ⟨278, true, (85269/500000)⟩⟩]
def state17 : List Endpoint := [⟨278, true, (85269/500000)⟩, ⟨469, true, (181733/1000000)⟩, ⟨168, true, (142943/1000000)⟩, ⟨479, true, (31633/250000)⟩, ⟨47, true, (125511/1000000)⟩, ⟨246, true, (84417/500000)⟩, ⟨369, true, (136879/1000000)⟩, ⟨567, true, (16751/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [110, 99, 101, 106, 21, 100, 77], ⟨178, true, (66613/500000)⟩⟩, ⟨.polynomial 39, [125, 100, 109, 43, 21, 58, 94], ⟨379, true, (186979/1000000)⟩⟩, ⟨.polynomial 40, [42, 101, 114, 36, 120, 20, 78], ⟨237, true, (85483/500000)⟩⟩, ⟨.polynomial 41, [15, 18, 9], ⟨39, true, (76259/200000)⟩⟩, ⟨.polynomial 42, [127, 126, 12], ⟨45, true, (393221/1000000)⟩⟩, ⟨.polynomial 43, [128, 61, 16], ⟨14, true, (53281/125000)⟩⟩, ⟨.polynomial 93, [128, 64, 13], ⟨57, true, (14483/40000)⟩⟩, ⟨.polynomial 46, [33, 22, 69], ⟨89, true, (21647/50000)⟩⟩]
def state18 : List Endpoint := [⟨89, true, (21647/50000)⟩, ⟨57, true, (14483/40000)⟩, ⟨14, true, (53281/125000)⟩, ⟨45, true, (393221/1000000)⟩, ⟨39, true, (76259/200000)⟩, ⟨237, true, (85483/500000)⟩, ⟨379, true, (186979/1000000)⟩, ⟨178, true, (66613/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [5, 126, 120], ⟨234, true, (178483/500000)⟩⟩, ⟨.polynomial 48, [70, 124, 15], ⟨239, true, (376831/1000000)⟩⟩, ⟨.polynomial 49, [15, 125, 11], ⟨249, true, (443567/1000000)⟩⟩, ⟨.polynomial 50, [129, 11, 113], ⟨248, true, (178269/500000)⟩⟩, ⟨.polynomial 94, [129, 26, 22], ⟨125, true, (380953/1000000)⟩⟩, ⟨.polynomial 52, [26, 13, 113], ⟨258, true, (238341/500000)⟩⟩, ⟨.polynomial 53, [126, 12, 17], ⟨349, true, (406511/1000000)⟩⟩, ⟨.polynomial 54, [75, 115, 14], ⟨158, true, (28161/62500)⟩⟩]
def state19 : List Endpoint := [⟨158, true, (28161/62500)⟩, ⟨349, true, (406511/1000000)⟩, ⟨258, true, (238341/500000)⟩, ⟨125, true, (380953/1000000)⟩, ⟨248, true, (178269/500000)⟩, ⟨249, true, (443567/1000000)⟩, ⟨239, true, (376831/1000000)⟩, ⟨234, true, (178483/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 95, [60, 66], ⟨15, true, (10351/62500)⟩⟩, ⟨.polynomial 60, [8], ⟨123, true, (178483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [115, 125, 74, 30, 64, 126, 2], ⟨568, true, (95493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [116, 126, 75, 31, 38, 125, 18], ⟨678, true, (118141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [116, 28, 142, 143, 48, 8, 6], ⟨268, true, (199331/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [116, 32, 77, 144, 149, 12, 3], ⟨236, true, (84979/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [117, 33, 78, 145, 75, 140, 74], ⟨267, true, (17659/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [73, 30, 81, 145, 69, 42], ⟨68, true, (21327/125000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (21327/125000)⟩, ⟨267, true, (17659/125000)⟩, ⟨236, true, (84979/500000)⟩, ⟨268, true, (199331/1000000)⟩, ⟨678, true, (118141/1000000)⟩, ⟨568, true, (95493/250000)⟩, ⟨123, true, (178483/500000)⟩, ⟨15, true, (10351/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨68, true, (21327/125000)⟩, ⟨267, true, (17659/125000)⟩, ⟨236, true, (84979/500000)⟩, ⟨268, true, (199331/1000000)⟩, ⟨678, true, (118141/1000000)⟩, ⟨568, true, (95493/250000)⟩, ⟨15, true, (10351/62500)⟩, ⟨349, true, (406511/1000000)⟩, ⟨125, true, (380953/1000000)⟩, ⟨249, true, (443567/1000000)⟩, ⟨239, true, (376831/1000000)⟩, ⟨234, true, (178483/500000)⟩, ⟨89, true, (21647/50000)⟩, ⟨57, true, (14483/40000)⟩, ⟨14, true, (53281/125000)⟩, ⟨45, true, (393221/1000000)⟩, ⟨39, true, (76259/200000)⟩, ⟨237, true, (85483/500000)⟩, ⟨379, true, (186979/1000000)⟩, ⟨178, true, (66613/500000)⟩, ⟨278, true, (85269/500000)⟩, ⟨168, true, (142943/1000000)⟩, ⟨479, true, (31633/250000)⟩, ⟨47, true, (125511/1000000)⟩, ⟨246, true, (84417/500000)⟩, ⟨369, true, (136879/1000000)⟩, ⟨156, true, (9137/50000)⟩, ⟨146, true, (207709/1000000)⟩, ⟨126, true, (105213/1000000)⟩, ⟨69, true, (93739/1000000)⟩, ⟨189, true, (97459/500000)⟩, ⟨149, true, (10223/100000)⟩, ⟨389, true, (187561/1000000)⟩, ⟨78, true, (8139/40000)⟩, ⟨38, true, (4789/40000)⟩, ⟨139, true, (10377/62500)⟩, ⟨359, true, (126979/500000)⟩, ⟨59, true, (68801/500000)⟩, ⟨138, true, (97449/500000)⟩, ⟨24, true, (182629/1000000)⟩, ⟨589, true, (68367/200000)⟩, ⟨346, true, (340023/1000000)⟩, ⟨289, true, (440607/1000000)⟩, ⟨279, true, (361221/1000000)⟩, ⟨259, true, (33989/100000)⟩, ⟨58, true, (720433/1000000)⟩, ⟨79, false, (324089/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 53, 54, 57, 58, 59, 60, 70, 72, 79, 88, 89, 90, 91, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 79, 33, 13, 100, 80, 30], ⟨179, true, (135183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [71, 92, 98, 18, 9, 90, 53], ⟨157, true, (14311/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 88, 30, 4, 11, 9, 33], ⟨469, true, (200359/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 89, 31, 5, 47, 39, 83], ⟨569, true, (77201/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 90, 32, 6, 47, 22, 3], ⟨679, true, (43981/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 91, 33, 7, 47, 37, 35], ⟨689, true, (28213/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [71, 87, 26, 103, 112, 21, 51], ⟨57, true, (74437/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [72, 88, 27, 104, 111, 109, 7], ⟨67, true, (6507/62500)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (6507/62500)⟩, ⟨57, true, (74437/200000)⟩, ⟨689, true, (28213/125000)⟩, ⟨679, true, (43981/250000)⟩, ⟨569, true, (77201/500000)⟩, ⟨469, true, (200359/1000000)⟩, ⟨157, true, (14311/62500)⟩, ⟨179, true, (135183/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [73, 89, 28, 105, 52, 90, 48], ⟨579, true, (163971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [73, 6, 103, 33, 114, 23, 109], ⟨16, true, (133013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [74, 7, 104, 34, 108, 105], ⟨126, true, (107629/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [72, 7, 105, 107, 110, 98, 43], ⟨368, true, (17533/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [72, 33, 15, 1, 56, 92, 52], ⟨569, true, (168679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [71, 97, 101, 104, 120, 52, 119], ⟨27, true, (147749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [69, 92, 36, 95, 25, 113, 24], ⟨237, true, (188531/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [70, 93, 37, 96, 56, 3, 40], ⟨367, true, (43277/250000)⟩⟩]
def state22 : List Endpoint := [⟨367, true, (43277/250000)⟩, ⟨237, true, (188531/1000000)⟩, ⟨27, true, (147749/1000000)⟩, ⟨569, true, (168679/1000000)⟩, ⟨368, true, (17533/125000)⟩, ⟨126, true, (107629/1000000)⟩, ⟨16, true, (133013/1000000)⟩, ⟨579, true, (163971/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [71, 94, 38, 97, 43, 37, 64], ⟨167, true, (133627/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [70, 95, 8, 96, 120, 51, 33], ⟨37, true, (48073/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [71, 96, 9, 97, 90, 55], ⟨57, false, (134291/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [72, 97, 10, 98, 64, 31], ⟨78, true, (25793/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [73, 98, 11, 99, 82, 64], ⟨257, false, (234469/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 99, 12, 100, 110, 59, 56], ⟨137, true, (240573/1000000)⟩⟩, ⟨.polynomial 63, [14, 26], ⟨58, true, (729103/1000000)⟩⟩, ⟨.polynomial 64, [5, 46, 114], ⟨34, true, (114719/250000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (114719/250000)⟩, ⟨58, true, (729103/1000000)⟩, ⟨137, true, (240573/1000000)⟩, ⟨257, false, (234469/500000)⟩, ⟨78, true, (25793/125000)⟩, ⟨57, false, (134291/250000)⟩, ⟨37, true, (48073/200000)⟩, ⟨167, true, (133627/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨34, true, (114719/250000)⟩, ⟨58, true, (729103/1000000)⟩, ⟨137, true, (240573/1000000)⟩, ⟨257, false, (234469/500000)⟩, ⟨78, true, (25793/125000)⟩, ⟨57, false, (134291/250000)⟩, ⟨167, true, (133627/1000000)⟩, ⟨367, true, (43277/250000)⟩, ⟨237, true, (188531/1000000)⟩, ⟨27, true, (147749/1000000)⟩, ⟨569, true, (168679/1000000)⟩, ⟨126, true, (107629/1000000)⟩, ⟨16, true, (133013/1000000)⟩, ⟨579, true, (163971/1000000)⟩, ⟨67, true, (6507/62500)⟩, ⟨57, true, (74437/200000)⟩, ⟨689, true, (28213/125000)⟩, ⟨679, true, (43981/250000)⟩, ⟨469, true, (200359/1000000)⟩, ⟨157, true, (14311/62500)⟩, ⟨68, true, (21327/125000)⟩, ⟨267, true, (17659/125000)⟩, ⟨236, true, (84979/500000)⟩, ⟨268, true, (199331/1000000)⟩, ⟨568, true, (95493/250000)⟩, ⟨15, true, (10351/62500)⟩, ⟨45, true, (393221/1000000)⟩, ⟨178, true, (66613/500000)⟩, ⟨168, true, (142943/1000000)⟩, ⟨246, true, (84417/500000)⟩, ⟨369, true, (136879/1000000)⟩, ⟨156, true, (9137/50000)⟩, ⟨69, true, (93739/1000000)⟩, ⟨38, true, (4789/40000)⟩, ⟨79, false, (324089/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 39, 43, 45, 48, 49, 50, 53, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 96, [60, 15, 67], ⟨78, false, (81921/200000)⟩⟩, ⟨.polynomial 65, [13, 15, 7], ⟨17, true, (5793/15625)⟩⟩, ⟨.polynomial 67, [16, 34, 19], ⟨79, true, (14951/40000)⟩⟩, ⟨.polynomial 68, [23, 35, 19], ⟨89, true, (490059/1000000)⟩⟩, ⟨.polynomial 69, [12, 89, 83], ⟨234, true, (374531/1000000)⟩⟩, ⟨.polynomial 70, [27, 16, 79], ⟨123, true, (370587/1000000)⟩⟩, ⟨.polynomial 71, [28, 88, 36], ⟨239, true, (399837/1000000)⟩⟩, ⟨.polynomial 72, [36, 89, 25], ⟨249, true, (462193/1000000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (462193/1000000)⟩, ⟨239, true, (399837/1000000)⟩, ⟨123, true, (370587/1000000)⟩, ⟨234, true, (374531/1000000)⟩, ⟨89, true, (490059/1000000)⟩, ⟨79, true, (14951/40000)⟩, ⟨17, true, (5793/15625)⟩, ⟨78, false, (81921/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 97, [92, 19, 39], ⟨125, true, (383369/1000000)⟩⟩, ⟨.polynomial 73, [93, 91, 19], ⟨259, true, (354679/1000000)⟩⟩, ⟨.polynomial 98, [21, 33, 38], ⟨128, true, (449903/1000000)⟩⟩, ⟨.polynomial 74, [32, 93, 28], ⟨279, true, (102549/250000)⟩⟩, ⟨.polynomial 75, [35, 94, 28], ⟨289, true, (103607/200000)⟩⟩, ⟨.polynomial 76, [92, 20, 48], ⟨346, true, (2289/6250)⟩⟩, ⟨.polynomial 78, [33, 81, 41], ⟨158, true, (227601/500000)⟩⟩, ⟨.polynomial 79, [82, 28, 81], ⟨589, true, (349971/1000000)⟩⟩]
def state25 : List Endpoint := [⟨589, true, (349971/1000000)⟩, ⟨158, true, (227601/500000)⟩, ⟨346, true, (2289/6250)⟩, ⟨289, true, (103607/200000)⟩, ⟨279, true, (102549/250000)⟩, ⟨128, true, (449903/1000000)⟩, ⟨259, true, (354679/1000000)⟩, ⟨125, true, (383369/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 80, [111, 42, 110, 16, 81], ⟨24, true, (189887/1000000)⟩⟩, ⟨.polynomial 1, [112, 18, 111, 50, 82], ⟨28, true, (116761/1000000)⟩⟩, ⟨.polynomial 82, [107, 22, 19, 32, 23], ⟨68, true, (177037/1000000)⟩⟩, ⟨.polynomial 4, [14, 96, 13, 100, 57], ⟨235, true, (350431/1000000)⟩⟩, ⟨.polynomial 83, [45, 4, 21, 88, 62], ⟨59, true, (76877/500000)⟩⟩, ⟨.polynomial 99, [1, 5, 11, 96, 71], ⟨359, true, (33579/125000)⟩⟩, ⟨.polynomial 11, [16, 90, 105, 99, 73], ⟨139, true, (8467/50000)⟩⟩, ⟨.polynomial 100, [38, 89, 20, 90, 22], ⟨579, true, (21171/125000)⟩⟩]
def state26 : List Endpoint := [⟨579, true, (21171/125000)⟩, ⟨139, true, (8467/50000)⟩, ⟨359, true, (33579/125000)⟩, ⟨59, true, (76877/500000)⟩, ⟨235, true, (350431/1000000)⟩, ⟨68, true, (177037/1000000)⟩, ⟨28, true, (116761/1000000)⟩, ⟨24, true, (189887/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [6, 99, 25, 111, 74], ⟨38, true, (12169/100000)⟩⟩, ⟨.polynomial 14, [26, 91, 21, 92, 66], ⟨78, true, (109057/500000)⟩⟩, ⟨.polynomial 84, [18, 94, 109, 96, 75], ⟨149, true, (110699/1000000)⟩⟩, ⟨.polynomial 16, [110, 11, 14, 95, 76], ⟨189, true, (42167/200000)⟩⟩, ⟨.polynomial 85, [0, 117, 12, 40, 96, 9, 70], ⟨69, true, (6313/62500)⟩⟩, ⟨.polynomial 86, [65, 38, 111, 27, 112, 43, 63], ⟨126, true, (109099/1000000)⟩⟩, ⟨.polynomial 22, [111, 18, 100, 38, 8, 115, 75], ⟨257, true, (14951/62500)⟩⟩, ⟨.polynomial 87, [31, 113, 17, 70, 121, 24, 83], ⟨36, true, (81919/500000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (81919/500000)⟩, ⟨257, true, (14951/62500)⟩, ⟨126, true, (109099/1000000)⟩, ⟨69, true, (6313/62500)⟩, ⟨189, true, (42167/200000)⟩, ⟨149, true, (110699/1000000)⟩, ⟨78, true, (109057/500000)⟩, ⟨38, true, (12169/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [112, 114, 106, 24, 18, 115, 87], ⟨146, true, (220883/1000000)⟩⟩, ⟨.polynomial 88, [61, 23, 57, 116, 18, 115, 80], ⟨156, true, (196563/1000000)⟩⟩, ⟨.polynomial 28, [60, 108, 123, 114, 124, 111, 98], ⟨456, true, (208879/1000000)⟩⟩, ⟨.polynomial 90, [124, 37, 49, 112, 50, 109, 99], ⟨567, true, (86459/500000)⟩⟩, ⟨.polynomial 31, [9, 58, 119, 22, 28, 110, 90], ⟨369, true, (4763/31250)⟩⟩, ⟨.polynomial 101, [132, 2, 17, 127, 131, 23, 102], ⟨246, true, (17789/100000)⟩⟩, ⟨.polynomial 33, [132, 107, 39, 123, 20, 110, 88], ⟨47, true, (126817/1000000)⟩⟩, ⟨.polynomial 102, [116, 124, 30, 118, 33, 111, 96], ⟨147, true, (160991/1000000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (160991/1000000)⟩, ⟨47, true, (126817/1000000)⟩, ⟨246, true, (17789/100000)⟩, ⟨369, true, (4763/31250)⟩, ⟨567, true, (86459/500000)⟩, ⟨456, true, (208879/1000000)⟩, ⟨156, true, (196563/1000000)⟩, ⟨146, true, (220883/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [24, 125, 27, 112, 30, 109, 90], ⟨479, true, (27569/200000)⟩⟩, ⟨.polynomial 103, [35, 108, 30, 117, 128, 60, 44], ⟨138, true, (20813/100000)⟩⟩, ⟨.polynomial 104, [129, 18, 29, 118, 35, 109, 45], ⟨389, true, (215621/1000000)⟩⟩, ⟨.polynomial 35, [118, 55, 44, 117, 18, 9, 108], ⟨168, true, (148633/1000000)⟩⟩, ⟨.polynomial 37, [24, 110, 34, 117, 37, 111, 88], ⟨278, true, (37229/200000)⟩⟩, ⟨.polynomial 38, [122, 111, 113, 118, 22, 112, 89], ⟨178, true, (133783/1000000)⟩⟩, ⟨.polynomial 39, [137, 112, 121, 43, 21, 22, 106], ⟨379, true, (99689/500000)⟩⟩, ⟨.polynomial 40, [42, 113, 126, 34, 132, 4, 90], ⟨237, true, (193259/1000000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (193259/1000000)⟩, ⟨379, true, (99689/500000)⟩, ⟨178, true, (133783/1000000)⟩, ⟨278, true, (37229/200000)⟩, ⟨168, true, (148633/1000000)⟩, ⟨389, true, (215621/1000000)⟩, ⟨138, true, (20813/100000)⟩, ⟨479, true, (27569/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨237, true, (193259/1000000)⟩, ⟨379, true, (99689/500000)⟩, ⟨178, true, (133783/1000000)⟩, ⟨278, true, (37229/200000)⟩, ⟨168, true, (148633/1000000)⟩, ⟨389, true, (215621/1000000)⟩, ⟨138, true, (20813/100000)⟩, ⟨479, true, (27569/200000)⟩, ⟨147, true, (160991/1000000)⟩, ⟨47, true, (126817/1000000)⟩, ⟨246, true, (17789/100000)⟩, ⟨369, true, (4763/31250)⟩, ⟨567, true, (86459/500000)⟩, ⟨456, true, (208879/1000000)⟩, ⟨156, true, (196563/1000000)⟩, ⟨146, true, (220883/1000000)⟩, ⟨36, true, (81919/500000)⟩, ⟨257, true, (14951/62500)⟩, ⟨126, true, (109099/1000000)⟩, ⟨69, true, (6313/62500)⟩, ⟨189, true, (42167/200000)⟩, ⟨149, true, (110699/1000000)⟩, ⟨78, true, (109057/500000)⟩, ⟨38, true, (12169/100000)⟩, ⟨579, true, (21171/125000)⟩, ⟨139, true, (8467/50000)⟩, ⟨59, true, (76877/500000)⟩, ⟨68, true, (177037/1000000)⟩, ⟨28, true, (116761/1000000)⟩, ⟨24, true, (189887/1000000)⟩, ⟨346, true, (2289/6250)⟩, ⟨289, true, (103607/200000)⟩, ⟨279, true, (102549/250000)⟩, ⟨259, true, (354679/1000000)⟩, ⟨17, true, (5793/15625)⟩, ⟨58, true, (729103/1000000)⟩, ⟨57, false, (134291/250000)⟩, ⟨27, true, (147749/1000000)⟩, ⟨569, true, (168679/1000000)⟩, ⟨16, true, (133013/1000000)⟩, ⟨67, true, (6507/62500)⟩, ⟨57, true, (74437/200000)⟩, ⟨689, true, (28213/125000)⟩, ⟨469, true, (200359/1000000)⟩, ⟨157, true, (14311/62500)⟩, ⟨236, true, (84979/500000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 34, 35, 36, 38, 46, 49, 53, 57, 58, 60, 62, 63, 64, 66, 67, 70, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [16, 19, 11], ⟨39, true, (208631/500000)⟩⟩, ⟨.polynomial 42, [101, 100, 14], ⟨45, true, (394879/1000000)⟩⟩, ⟨.polynomial 43, [102, 41, 17], ⟨14, true, (27931/62500)⟩⟩, ⟨.polynomial 105, [103, 22, 46], ⟨49, true, (394367/1000000)⟩⟩, ⟨.polynomial 46, [31, 23, 46], ⟨89, true, (503749/1000000)⟩⟩, ⟨.polynomial 47, [5, 100, 94], ⟨234, true, (379259/1000000)⟩⟩, ⟨.polynomial 48, [51, 98, 17], ⟨239, true, (207687/500000)⟩⟩, ⟨.polynomial 50, [102, 10, 86], ⟨248, true, (74429/200000)⟩⟩]
def state30 : List Endpoint := [⟨248, true, (74429/200000)⟩, ⟨239, true, (207687/500000)⟩, ⟨234, true, (379259/1000000)⟩, ⟨89, true, (503749/1000000)⟩, ⟨49, true, (394367/1000000)⟩, ⟨14, true, (27931/62500)⟩, ⟨45, true, (394879/1000000)⟩, ⟨39, true, (208631/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [102, 26, 22], ⟨125, true, (199331/500000)⟩⟩, ⟨.polynomial 52, [26, 12, 86], ⟨258, true, (518361/1000000)⟩⟩, ⟨.polynomial 53, [99, 11, 17], ⟨349, true, (430223/1000000)⟩⟩, ⟨.polynomial 54, [55, 88, 13], ⟨158, true, (455759/1000000)⟩⟩, ⟨.polynomial 55, [89, 36, 88], ⟨589, true, (44421/125000)⟩⟩, ⟨.polynomial 95, [47, 49], ⟨15, true, (88037/500000)⟩⟩, ⟨.polynomial 60, [8], ⟨123, true, (379259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [89, 99, 54, 31, 11, 4, 36], ⟨469, true, (216713/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (216713/1000000)⟩, ⟨123, true, (379259/1000000)⟩, ⟨15, true, (88037/500000)⟩, ⟨589, true, (44421/125000)⟩, ⟨158, true, (455759/1000000)⟩, ⟨349, true, (430223/1000000)⟩, ⟨258, true, (518361/1000000)⟩, ⟨125, true, (199331/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [90, 100, 55, 32, 51, 101, 4], ⟨568, true, (96999/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 101, 56, 33, 39, 100, 19], ⟨678, true, (121191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [91, 31, 117, 118, 46, 10, 8], ⟨268, true, (209513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [91, 34, 58, 119, 124, 13, 4], ⟨236, true, (11207/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [91, 4, 39, 120, 57, 115, 52], ⟨267, true, (148383/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [57, 33, 61, 120, 56, 43], ⟨68, true, (7163/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 99, 44, 63, 120, 100, 42], ⟨179, true, (143133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [91, 112, 118, 23, 14, 110, 74], ⟨157, true, (115767/500000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (115767/500000)⟩, ⟨179, true, (143133/1000000)⟩, ⟨68, true, (7163/40000)⟩, ⟨267, true, (148383/1000000)⟩, ⟨236, true, (11207/62500)⟩, ⟨268, true, (209513/1000000)⟩, ⟨678, true, (121191/1000000)⟩, ⟨568, true, (96999/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 108, 42, 4, 56, 25, 1], ⟨679, true, (95401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [92, 109, 43, 5, 56, 30, 45], ⟨689, true, (255609/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [90, 105, 29, 121, 130, 24, 61], ⟨57, true, (188323/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [91, 106, 30, 122, 129, 127, 5], ⟨67, true, (105323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [91, 12, 120, 38, 131, 25, 126], ⟨16, true, (33873/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [92, 13, 121, 39, 125, 122], ⟨126, true, (27477/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [92, 44, 0, 124, 125, 112, 38], ⟨467, true, (6297/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [91, 69, 123, 125, 128, 116, 36], ⟨368, true, (4531/31250)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (4531/31250)⟩, ⟨467, true, (6297/62500)⟩, ⟨126, true, (27477/250000)⟩, ⟨16, true, (33873/250000)⟩, ⟨67, true, (105323/1000000)⟩, ⟨57, true, (188323/500000)⟩, ⟨689, true, (255609/1000000)⟩, ⟨679, true, (95401/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨368, true, (4531/31250)⟩, ⟨467, true, (6297/62500)⟩, ⟨126, true, (27477/250000)⟩, ⟨16, true, (33873/250000)⟩, ⟨67, true, (105323/1000000)⟩, ⟨57, true, (188323/500000)⟩, ⟨689, true, (255609/1000000)⟩, ⟨679, true, (95401/500000)⟩, ⟨157, true, (115767/500000)⟩, ⟨68, true, (7163/40000)⟩, ⟨267, true, (148383/1000000)⟩, ⟨236, true, (11207/62500)⟩, ⟨268, true, (209513/1000000)⟩, ⟨678, true, (121191/1000000)⟩, ⟨568, true, (96999/250000)⟩, ⟨469, true, (216713/1000000)⟩, ⟨15, true, (88037/500000)⟩, ⟨589, true, (44421/125000)⟩, ⟨258, true, (518361/1000000)⟩, ⟨239, true, (207687/500000)⟩, ⟨234, true, (379259/1000000)⟩, ⟨89, true, (503749/1000000)⟩, ⟨45, true, (394879/1000000)⟩, ⟨39, true, (208631/500000)⟩, ⟨178, true, (133783/1000000)⟩, ⟨168, true, (148633/1000000)⟩, ⟨138, true, (20813/100000)⟩, ⟨479, true, (27569/200000)⟩, ⟨47, true, (126817/1000000)⟩, ⟨246, true, (17789/100000)⟩, ⟨369, true, (4763/31250)⟩, ⟨156, true, (196563/1000000)⟩, ⟨146, true, (220883/1000000)⟩, ⟨69, true, (6313/62500)⟩, ⟨38, true, (12169/100000)⟩, ⟨579, true, (21171/125000)⟩, ⟨139, true, (8467/50000)⟩, ⟨59, true, (76877/500000)⟩, ⟨24, true, (189887/1000000)⟩, ⟨346, true, (2289/6250)⟩, ⟨259, true, (354679/1000000)⟩, ⟨58, true, (729103/1000000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 25, 26, 27, 30, 31, 34, 36, 38, 39, 41, 42, 43, 46, 47, 51, 55, 56, 57, 58, 61, 62, 65, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [55, 25, 12, 2, 40, 74, 17], ⟨569, true, (21947/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [54, 79, 83, 86, 102, 39, 101], ⟨27, true, (149191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [55, 80, 84, 87, 82, 34, 33], ⟨167, true, (138973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [53, 75, 30, 78, 23, 96, 22], ⟨237, true, (199141/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 76, 31, 79, 43, 4, 34], ⟨367, true, (18487/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 77, 40, 78, 102, 39, 28], ⟨37, true, (248061/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [54, 78, 41, 79, 72, 43], ⟨57, false, (267137/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [55, 79, 42, 80, 48, 28], ⟨78, true, (220563/1000000)⟩⟩]
def state34 : List Endpoint := [⟨78, true, (220563/1000000)⟩, ⟨57, false, (267137/500000)⟩, ⟨37, true, (248061/1000000)⟩, ⟨367, true, (18487/100000)⟩, ⟨237, true, (199141/1000000)⟩, ⟨167, true, (138973/1000000)⟩, ⟨27, true, (149191/1000000)⟩, ⟨569, true, (21947/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [56, 80, 43, 81, 65, 48], ⟨257, false, (116573/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 81, 44, 82, 92, 35, 45], ⟨137, true, (123411/500000)⟩⟩, ⟨.polynomial 63, [14, 23], ⟨58, true, (183341/250000)⟩⟩, ⟨.polynomial 64, [5, 39, 96], ⟨34, true, (233939/500000)⟩⟩, ⟨.polynomial 106, [40, 4, 87], ⟨48, true, (22019/50000)⟩⟩, ⟨.polynomial 107, [6, 108, 17], ⟨567, false, (335951/1000000)⟩⟩, ⟨.polynomial 96, [80, 19, 87], ⟨78, false, (50643/125000)⟩⟩, ⟨.polynomial 65, [18, 19, 12], ⟨17, true, (94947/250000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (94947/250000)⟩, ⟨78, false, (50643/125000)⟩, ⟨567, false, (335951/1000000)⟩, ⟨48, true, (22019/50000)⟩, ⟨34, true, (233939/500000)⟩, ⟨58, true, (183341/250000)⟩, ⟨137, true, (123411/500000)⟩, ⟨257, false, (116573/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 67, [20, 49, 23], ⟨79, true, (397133/1000000)⟩⟩, ⟨.polynomial 68, [26, 50, 23], ⟨89, true, (133923/250000)⟩⟩, ⟨.polynomial 69, [14, 109, 103], ⟨234, true, (385141/1000000)⟩⟩, ⟨.polynomial 70, [30, 21, 99], ⟨123, true, (19111/50000)⟩⟩, ⟨.polynomial 71, [31, 108, 50], ⟨239, true, (53091/125000)⟩⟩, ⟨.polynomial 72, [50, 109, 36], ⟨249, true, (487603/1000000)⟩⟩, ⟨.polynomial 73, [112, 110, 21], ⟨259, true, (45197/125000)⟩⟩, ⟨.polynomial 98, [25, 35, 48], ⟨128, true, (234027/500000)⟩⟩]
def state36 : List Endpoint := [⟨128, true, (234027/500000)⟩, ⟨259, true, (45197/125000)⟩, ⟨249, true, (487603/1000000)⟩, ⟨239, true, (53091/125000)⟩, ⟨123, true, (19111/50000)⟩, ⟨234, true, (385141/1000000)⟩, ⟨89, true, (133923/250000)⟩, ⟨79, true, (397133/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [34, 112, 31], ⟨279, true, (86437/200000)⟩⟩, ⟨.polynomial 75, [37, 113, 31], ⟨289, true, (279061/500000)⟩⟩, ⟨.polynomial 76, [111, 21, 27], ⟨346, true, (189311/500000)⟩⟩, ⟨.polynomial 77, [28, 102, 40], ⟨468, true, (314943/1000000)⟩⟩, ⟨.polynomial 78, [36, 101, 52], ⟨158, true, (458317/1000000)⟩⟩, ⟨.polynomial 1, [130, 18, 129, 63, 100], ⟨28, true, (117851/1000000)⟩⟩, ⟨.polynomial 108, [130, 17, 0, 52, 96], ⟨24, true, (193649/1000000)⟩⟩, ⟨.polynomial 82, [126, 23, 20, 35, 24], ⟨68, true, (182963/1000000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (182963/1000000)⟩, ⟨24, true, (193649/1000000)⟩, ⟨28, true, (117851/1000000)⟩, ⟨158, true, (458317/1000000)⟩, ⟨468, true, (314943/1000000)⟩, ⟨346, true, (189311/500000)⟩, ⟨289, true, (279061/500000)⟩, ⟨279, true, (86437/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨68, true, (182963/1000000)⟩, ⟨24, true, (193649/1000000)⟩, ⟨28, true, (117851/1000000)⟩, ⟨158, true, (458317/1000000)⟩, ⟨468, true, (314943/1000000)⟩, ⟨346, true, (189311/500000)⟩, ⟨289, true, (279061/500000)⟩, ⟨279, true, (86437/200000)⟩, ⟨128, true, (234027/500000)⟩, ⟨259, true, (45197/125000)⟩, ⟨249, true, (487603/1000000)⟩, ⟨239, true, (53091/125000)⟩, ⟨123, true, (19111/50000)⟩, ⟨234, true, (385141/1000000)⟩, ⟨89, true, (133923/250000)⟩, ⟨79, true, (397133/1000000)⟩, ⟨17, true, (94947/250000)⟩, ⟨78, false, (50643/125000)⟩, ⟨567, false, (335951/1000000)⟩, ⟨34, true, (233939/500000)⟩, ⟨58, true, (183341/250000)⟩, ⟨137, true, (123411/500000)⟩, ⟨257, false, (116573/250000)⟩, ⟨57, false, (267137/500000)⟩, ⟨237, true, (199141/1000000)⟩, ⟨27, true, (149191/1000000)⟩, ⟨569, true, (21947/125000)⟩, ⟨16, true, (33873/250000)⟩, ⟨67, true, (105323/1000000)⟩, ⟨57, true, (188323/500000)⟩, ⟨689, true, (255609/1000000)⟩, ⟨679, true, (95401/500000)⟩, ⟨157, true, (115767/500000)⟩, ⟨236, true, (11207/62500)⟩, ⟨568, true, (96999/250000)⟩, ⟨469, true, (216713/1000000)⟩, ⟨15, true, (88037/500000)⟩, ⟨589, true, (44421/125000)⟩, ⟨258, true, (518361/1000000)⟩, ⟨45, true, (394879/1000000)⟩, ⟨168, true, (148633/1000000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 28, 30, 31, 35, 36, 37, 38, 39, 40, 43, 46, 47, 48, 49, 50, 54, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 4, [13, 82, 12, 86, 44], ⟨235, true, (14429/40000)⟩⟩, ⟨.polynomial 83, [37, 38, 21, 74, 49], ⟨59, true, (79937/500000)⟩⟩, ⟨.polynomial 99, [1, 39, 11, 82, 58], ⟨359, true, (69423/250000)⟩⟩, ⟨.polynomial 11, [15, 76, 91, 85, 60], ⟨139, true, (85333/500000)⟩⟩, ⟨.polynomial 109, [98, 35, 32, 30, 22], ⟨69, true, (107863/1000000)⟩⟩, ⟨.polynomial 100, [34, 76, 20, 77, 22], ⟨579, true, (177619/1000000)⟩⟩, ⟨.polynomial 13, [8, 86, 26, 98, 62], ⟨38, true, (122539/1000000)⟩⟩, ⟨.polynomial 14, [27, 78, 21, 79, 54], ⟨78, true, (1419/6250)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (1419/6250)⟩, ⟨38, true, (122539/1000000)⟩, ⟨579, true, (177619/1000000)⟩, ⟨69, true, (107863/1000000)⟩, ⟨139, true, (85333/500000)⟩, ⟨359, true, (69423/250000)⟩, ⟨59, true, (79937/500000)⟩, ⟨235, true, (14429/40000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 84, [18, 81, 96, 83, 63], ⟨149, true, (114979/1000000)⟩⟩, ⟨.polynomial 16, [97, 46, 15, 82, 64], ⟨189, true, (109747/500000)⟩⟩, ⟨.polynomial 86, [52, 35, 97, 26, 98, 38, 51], ⟨126, true, (111/1000)⟩⟩, ⟨.polynomial 22, [97, 18, 86, 35, 8, 101, 62], ⟨257, true, (125677/500000)⟩⟩, ⟨.polynomial 87, [31, 99, 17, 57, 107, 23, 70], ⟨36, true, (169961/1000000)⟩⟩, ⟨.polynomial 24, [98, 100, 92, 23, 18, 101, 74], ⟨146, true, (113657/500000)⟩⟩, ⟨.polynomial 88, [54, 23, 48, 102, 17, 101, 67], ⟨156, true, (50463/250000)⟩⟩, ⟨.polynomial 110, [86, 28, 21, 99, 22, 98, 66], ⟨278, true, (24369/125000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (24369/125000)⟩, ⟨156, true, (50463/250000)⟩, ⟨146, true, (113657/500000)⟩, ⟨36, true, (169961/1000000)⟩, ⟨257, true, (125677/500000)⟩, ⟨126, true, (111/1000)⟩, ⟨189, true, (109747/500000)⟩, ⟨149, true, (114979/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [55, 95, 110, 101, 111, 98, 85], ⟨456, true, (52279/250000)⟩⟩, ⟨.polynomial 90, [111, 38, 45, 99, 46, 96, 86], ⟨567, true, (87721/500000)⟩⟩, ⟨.polynomial 31, [9, 51, 106, 23, 28, 97, 78], ⟨369, true, (79973/500000)⟩⟩, ⟨.polynomial 32, [118, 23, 57, 114, 21, 2, 84], ⟨246, true, (7349/40000)⟩⟩, ⟨.polynomial 33, [119, 94, 40, 110, 22, 97, 76], ⟨47, true, (6371/50000)⟩⟩, ⟨.polynomial 103, [33, 93, 29, 102, 113, 53, 43], ⟨138, true, (107881/500000)⟩⟩, ⟨.polynomial 104, [114, 16, 28, 103, 33, 94, 44], ⟨389, true, (4629/20000)⟩⟩, ⟨.polynomial 111, [113, 60, 30, 99, 33, 95, 79], ⟨479, true, (143761/1000000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (143761/1000000)⟩, ⟨389, true, (4629/20000)⟩, ⟨138, true, (107881/500000)⟩, ⟨47, true, (6371/50000)⟩, ⟨246, true, (7349/40000)⟩, ⟨369, true, (79973/500000)⟩, ⟨567, true, (87721/500000)⟩, ⟨456, true, (52279/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [104, 51, 44, 103, 17, 9, 94], ⟨168, true, (150829/1000000)⟩⟩, ⟨.polynomial 38, [107, 96, 98, 103, 21, 97, 75], ⟨178, true, (134007/1000000)⟩⟩, ⟨.polynomial 39, [122, 97, 106, 41, 19, 20, 91], ⟨379, true, (52037/250000)⟩⟩, ⟨.polynomial 40, [40, 98, 111, 33, 117, 4, 76], ⟨237, true, (204861/1000000)⟩⟩, ⟨.polynomial 41, [15, 23, 9], ⟨39, true, (43777/100000)⟩⟩, ⟨.polynomial 42, [124, 123, 12], ⟨45, true, (98779/250000)⟩⟩, ⟨.polynomial 43, [125, 57, 16], ⟨14, true, (227903/500000)⟩⟩, ⟨.polynomial 105, [126, 26, 66], ⟨49, true, (52197/125000)⟩⟩]
def state41 : List Endpoint := [⟨49, true, (52197/125000)⟩, ⟨14, true, (227903/500000)⟩, ⟨45, true, (98779/250000)⟩, ⟨39, true, (43777/100000)⟩, ⟨237, true, (204861/1000000)⟩, ⟨379, true, (52037/250000)⟩, ⟨178, true, (134007/1000000)⟩, ⟨168, true, (150829/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [32, 27, 62], ⟨89, true, (109287/200000)⟩⟩, ⟨.polynomial 47, [5, 123, 117], ⟨234, true, (390861/1000000)⟩⟩, ⟨.polynomial 50, [124, 18, 108], ⟨248, true, (47619/125000)⟩⟩, ⟨.polynomial 94, [124, 24, 20], ⟨125, true, (101463/250000)⟩⟩, ⟨.polynomial 52, [24, 20, 108], ⟨258, true, (269653/500000)⟩⟩, ⟨.polynomial 53, [121, 10, 13], ⟨349, true, (444909/1000000)⟩⟩, ⟨.polynomial 55, [110, 32, 109], ⟨589, true, (363619/1000000)⟩⟩, ⟨.polynomial 95, [55, 62], ⟨15, true, (181439/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (181439/1000000)⟩, ⟨589, true, (363619/1000000)⟩, ⟨349, true, (444909/1000000)⟩, ⟨258, true, (269653/500000)⟩, ⟨125, true, (101463/250000)⟩, ⟨248, true, (47619/125000)⟩, ⟨234, true, (390861/1000000)⟩, ⟨89, true, (109287/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [6], ⟨123, true, (390861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [110, 120, 68, 28, 9, 3, 32], ⟨469, true, (227091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [111, 121, 69, 29, 34, 120, 16], ⟨678, true, (3841/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [111, 26, 137, 138, 45, 8, 6], ⟨268, true, (6703/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [111, 30, 71, 139, 144, 10, 3], ⟨236, true, (36759/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [111, 3, 40, 140, 70, 135, 52], ⟨267, true, (152321/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [69, 28, 74, 140, 66, 38], ⟨68, true, (18409/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [112, 119, 39, 76, 140, 120, 37], ⟨179, true, (73731/500000)⟩⟩]
def state43 : List Endpoint := [⟨179, true, (73731/500000)⟩, ⟨68, true, (18409/100000)⟩, ⟨267, true, (152321/1000000)⟩, ⟨236, true, (36759/200000)⟩, ⟨268, true, (6703/31250)⟩, ⟨678, true, (3841/31250)⟩, ⟨469, true, (227091/1000000)⟩, ⟨123, true, (390861/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨179, true, (73731/500000)⟩, ⟨68, true, (18409/100000)⟩, ⟨267, true, (152321/1000000)⟩, ⟨236, true, (36759/200000)⟩, ⟨268, true, (6703/31250)⟩, ⟨678, true, (3841/31250)⟩, ⟨469, true, (227091/1000000)⟩, ⟨123, true, (390861/1000000)⟩, ⟨15, true, (181439/1000000)⟩, ⟨589, true, (363619/1000000)⟩, ⟨349, true, (444909/1000000)⟩, ⟨258, true, (269653/500000)⟩, ⟨125, true, (101463/250000)⟩, ⟨234, true, (390861/1000000)⟩, ⟨89, true, (109287/200000)⟩, ⟨14, true, (227903/500000)⟩, ⟨45, true, (98779/250000)⟩, ⟨39, true, (43777/100000)⟩, ⟨237, true, (204861/1000000)⟩, ⟨379, true, (52037/250000)⟩, ⟨178, true, (134007/1000000)⟩, ⟨168, true, (150829/1000000)⟩, ⟨479, true, (143761/1000000)⟩, ⟨389, true, (4629/20000)⟩, ⟨138, true, (107881/500000)⟩, ⟨47, true, (6371/50000)⟩, ⟨246, true, (7349/40000)⟩, ⟨369, true, (79973/500000)⟩, ⟨567, true, (87721/500000)⟩, ⟨278, true, (24369/125000)⟩, ⟨156, true, (50463/250000)⟩, ⟨146, true, (113657/500000)⟩, ⟨257, true, (125677/500000)⟩, ⟨126, true, (111/1000)⟩, ⟨189, true, (109747/500000)⟩, ⟨149, true, (114979/1000000)⟩, ⟨38, true, (122539/1000000)⟩, ⟨579, true, (177619/1000000)⟩, ⟨69, true, (107863/1000000)⟩, ⟨139, true, (85333/500000)⟩, ⟨59, true, (79937/500000)⟩, ⟨24, true, (193649/1000000)⟩, ⟨346, true, (189311/500000)⟩, ⟨289, true, (279061/500000)⟩, ⟨279, true, (86437/200000)⟩, ⟨259, true, (45197/125000)⟩, ⟨58, true, (183341/250000)⟩, ⟨569, true, (21947/125000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 46, 49, 53, 54, 55, 57, 68, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [69, 89, 95, 18, 12, 87, 53], ⟨157, true, (232573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 85, 34, 4, 45, 20, 1], ⟨679, true, (99291/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 86, 35, 5, 45, 25, 36], ⟨689, true, (54001/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [68, 82, 32, 98, 107, 19, 49], ⟨57, true, (189449/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [69, 83, 33, 99, 106, 104, 5], ⟨67, true, (106041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 11, 97, 31, 108, 20, 103], ⟨16, true, (68281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [70, 12, 98, 32, 102, 99], ⟨126, true, (6961/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [69, 54, 99, 101, 104, 92, 30], ⟨368, true, (73829/500000)⟩⟩]
def state44 : List Endpoint := [⟨368, true, (73829/500000)⟩, ⟨126, true, (6961/62500)⟩, ⟨16, true, (68281/500000)⟩, ⟨67, true, (106041/1000000)⟩, ⟨57, true, (189449/500000)⟩, ⟨689, true, (54001/200000)⟩, ⟨679, true, (99291/500000)⟩, ⟨157, true, (232573/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [70, 55, 100, 102, 103, 90, 30], ⟨467, true, (101551/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [70, 30, 13, 2, 54, 87, 18], ⟨569, true, (35827/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [69, 92, 96, 99, 115, 51, 114], ⟨27, true, (74969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [70, 93, 97, 100, 95, 42, 41], ⟨167, true, (141301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [68, 88, 34, 91, 54, 4, 39], ⟨367, true, (190079/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 89, 50, 90, 114, 49, 30], ⟨37, true, (63069/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [68, 90, 51, 91, 85, 54], ⟨57, false, (533179/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [69, 91, 52, 92, 61, 29], ⟨78, true, (114481/500000)⟩⟩]
def state45 : List Endpoint := [⟨78, true, (114481/500000)⟩, ⟨57, false, (533179/1000000)⟩, ⟨37, true, (63069/250000)⟩, ⟨367, true, (190079/1000000)⟩, ⟨167, true, (141301/1000000)⟩, ⟨27, true, (74969/500000)⟩, ⟨569, true, (35827/200000)⟩, ⟨467, true, (101551/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [70, 92, 53, 93, 79, 61], ⟨257, false, (232529/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [71, 93, 54, 94, 28, 60], ⟨278, true, (39267/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 94, 55, 95, 105, 42, 57], ⟨137, true, (250681/1000000)⟩⟩, ⟨.polynomial 63, [14, 24], ⟨58, true, (735803/1000000)⟩⟩, ⟨.polynomial 64, [6, 45, 109], ⟨34, true, (59087/125000)⟩⟩, ⟨.polynomial 106, [46, 5, 100], ⟨48, true, (224691/500000)⟩⟩, ⟨.polynomial 107, [7, 121, 17], ⟨567, false, (167069/500000)⟩⟩, ⟨.polynomial 96, [94, 19, 100], ⟨78, false, (100723/250000)⟩⟩]
def state46 : List Endpoint := [⟨78, false, (100723/250000)⟩, ⟨567, false, (167069/500000)⟩, ⟨48, true, (224691/500000)⟩, ⟨34, true, (59087/125000)⟩, ⟨58, true, (735803/1000000)⟩, ⟨137, true, (250681/1000000)⟩, ⟨278, true, (39267/200000)⟩, ⟨257, false, (232529/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [18, 19, 12], ⟨17, true, (11997/31250)⟩⟩, ⟨.polynomial 67, [20, 63, 23], ⟨79, true, (206243/500000)⟩⟩, ⟨.polynomial 68, [27, 64, 23], ⟨89, true, (280979/500000)⟩⟩, ⟨.polynomial 71, [30, 119, 54], ⟨239, true, (436741/1000000)⟩⟩, ⟨.polynomial 72, [54, 120, 34], ⟨249, true, (62977/125000)⟩⟩, ⟨.polynomial 112, [61, 11, 106], ⟨258, true, (540689/1000000)⟩⟩, ⟨.polynomial 73, [124, 122, 20], ⟨259, true, (73027/200000)⟩⟩, ⟨.polynomial 98, [24, 35, 52], ⟨128, true, (476701/1000000)⟩⟩]
def state47 : List Endpoint := [⟨128, true, (476701/1000000)⟩, ⟨259, true, (73027/200000)⟩, ⟨258, true, (540689/1000000)⟩, ⟨249, true, (62977/125000)⟩, ⟨239, true, (436741/1000000)⟩, ⟨89, true, (280979/500000)⟩, ⟨79, true, (206243/500000)⟩, ⟨17, true, (11997/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨128, true, (476701/1000000)⟩, ⟨259, true, (73027/200000)⟩, ⟨258, true, (540689/1000000)⟩, ⟨249, true, (62977/125000)⟩, ⟨239, true, (436741/1000000)⟩, ⟨89, true, (280979/500000)⟩, ⟨79, true, (206243/500000)⟩, ⟨17, true, (11997/31250)⟩, ⟨78, false, (100723/250000)⟩, ⟨567, false, (167069/500000)⟩, ⟨48, true, (224691/500000)⟩, ⟨34, true, (59087/125000)⟩, ⟨58, true, (735803/1000000)⟩, ⟨137, true, (250681/1000000)⟩, ⟨257, false, (232529/500000)⟩, ⟨78, true, (114481/500000)⟩, ⟨57, false, (533179/1000000)⟩, ⟨367, true, (190079/1000000)⟩, ⟨27, true, (74969/500000)⟩, ⟨569, true, (35827/200000)⟩, ⟨467, true, (101551/1000000)⟩, ⟨16, true, (68281/500000)⟩, ⟨67, true, (106041/1000000)⟩, ⟨57, true, (189449/500000)⟩, ⟨689, true, (54001/200000)⟩, ⟨679, true, (99291/500000)⟩, ⟨157, true, (232573/1000000)⟩, ⟨267, true, (152321/1000000)⟩, ⟨236, true, (36759/200000)⟩, ⟨268, true, (6703/31250)⟩, ⟨678, true, (3841/31250)⟩, ⟨469, true, (227091/1000000)⟩, ⟨123, true, (390861/1000000)⟩, ⟨15, true, (181439/1000000)⟩, ⟨589, true, (363619/1000000)⟩, ⟨349, true, (444909/1000000)⟩, ⟨234, true, (390861/1000000)⟩, ⟨45, true, (98779/250000)⟩, ⟨237, true, (204861/1000000)⟩, ⟨178, true, (134007/1000000)⟩, ⟨168, true, (150829/1000000)⟩, ⟨567, true, (87721/500000)⟩, ⟨149, true, (114979/1000000)⟩, ⟨38, true, (122539/1000000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48, 50, 52, 53, 60, 67, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 74, [27, 88, 25], ⟨279, true, (443903/1000000)⟩⟩, ⟨.polynomial 75, [30, 89, 25], ⟨289, true, (577501/1000000)⟩⟩, ⟨.polynomial 76, [87, 19, 22], ⟨346, true, (38463/100000)⟩⟩, ⟨.polynomial 77, [23, 78, 33], ⟨468, true, (317463/1000000)⟩⟩, ⟨.polynomial 78, [30, 77, 43], ⟨158, true, (22979/50000)⟩⟩, ⟨.polynomial 113, [46, 78, 35], ⟨568, true, (195677/500000)⟩⟩, ⟨.polynomial 1, [107, 18, 106, 49, 77], ⟨28, true, (59193/500000)⟩⟩, ⟨.polynomial 108, [107, 17, 0, 44, 74], ⟨24, true, (98397/500000)⟩⟩]
def state48 : List Endpoint := [⟨24, true, (98397/500000)⟩, ⟨28, true, (59193/500000)⟩, ⟨568, true, (195677/500000)⟩, ⟨158, true, (22979/50000)⟩, ⟨468, true, (317463/1000000)⟩, ⟨346, true, (38463/100000)⟩, ⟨289, true, (577501/1000000)⟩, ⟨279, true, (443903/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [103, 23, 20, 30, 24], ⟨68, true, (46569/250000)⟩⟩, ⟨.polynomial 114, [96, 89, 6, 92, 56], ⟨356, true, (33369/125000)⟩⟩, ⟨.polynomial 83, [43, 44, 22, 84, 61], ⟨59, true, (164313/1000000)⟩⟩, ⟨.polynomial 109, [106, 36, 33, 30, 20], ⟨69, true, (2803/25000)⟩⟩, ⟨.polynomial 100, [35, 84, 18, 85, 20], ⟨579, true, (45669/250000)⟩⟩, ⟨.polynomial 13, [6, 94, 25, 106, 72], ⟨38, true, (24599/200000)⟩⟩, ⟨.polynomial 14, [26, 86, 19, 87, 64], ⟨78, true, (14511/62500)⟩⟩, ⟨.polynomial 15, [108, 49, 13, 96, 74], ⟨389, true, (236317/1000000)⟩⟩]
def state49 : List Endpoint := [⟨389, true, (236317/1000000)⟩, ⟨78, true, (14511/62500)⟩, ⟨38, true, (24599/200000)⟩, ⟨579, true, (45669/250000)⟩, ⟨69, true, (2803/25000)⟩, ⟨59, true, (164313/1000000)⟩, ⟨356, true, (33369/125000)⟩, ⟨68, true, (46569/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 115, [20, 58, 105, 51, 76], ⟨139, true, (17679/100000)⟩⟩, ⟨.polynomial 116, [21, 51, 18, 1, 73], ⟨359, true, (287651/1000000)⟩⟩, ⟨.polynomial 84, [21, 92, 107, 94, 76], ⟨149, true, (117711/1000000)⟩⟩, ⟨.polynomial 16, [108, 53, 17, 93, 77], ⟨189, true, (225671/1000000)⟩⟩, ⟨.polynomial 86, [65, 38, 108, 27, 109, 42, 64], ⟨126, true, (111931/1000000)⟩⟩, ⟨.polynomial 22, [108, 20, 97, 59, 3, 112, 75], ⟨257, true, (258559/1000000)⟩⟩, ⟨.polynomial 87, [33, 110, 19, 70, 118, 26, 82], ⟨36, true, (86489/500000)⟩⟩, ⟨.polynomial 24, [109, 111, 103, 26, 20, 112, 86], ⟨146, true, (230921/1000000)⟩⟩]
def state50 : List Endpoint := [⟨146, true, (230921/1000000)⟩, ⟨36, true, (86489/500000)⟩, ⟨257, true, (258559/1000000)⟩, ⟨126, true, (111931/1000000)⟩, ⟨189, true, (225671/1000000)⟩, ⟨149, true, (117711/1000000)⟩, ⟨359, true, (287651/1000000)⟩, ⟨139, true, (17679/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 88, [64, 25, 18, 113, 19, 112, 80], ⟨156, true, (1277/6250)⟩⟩, ⟨.polynomial 110, [97, 61, 23, 110, 24, 109, 79], ⟨278, true, (20017/100000)⟩⟩, ⟨.polynomial 28, [63, 106, 121, 112, 122, 109, 96], ⟨456, true, (4183/20000)⟩⟩, ⟨.polynomial 90, [122, 40, 49, 110, 50, 107, 97], ⟨567, true, (22113/125000)⟩⟩, ⟨.polynomial 31, [9, 56, 117, 25, 31, 108, 90], ⟨369, true, (10261/62500)⟩⟩, ⟨.polynomial 32, [129, 25, 31, 125, 22, 2, 96], ⟨246, true, (37407/200000)⟩⟩, ⟨.polynomial 33, [130, 105, 42, 121, 23, 108, 89], ⟨47, true, (31939/250000)⟩⟩, ⟨.polynomial 103, [63, 104, 31, 113, 124, 57, 45], ⟨138, true, (219999/1000000)⟩⟩]
def state51 : List Endpoint := [⟨138, true, (219999/1000000)⟩, ⟨47, true, (31939/250000)⟩, ⟨246, true, (37407/200000)⟩, ⟨369, true, (10261/62500)⟩, ⟨567, true, (22113/125000)⟩, ⟨456, true, (4183/20000)⟩, ⟨278, true, (20017/100000)⟩, ⟨156, true, (1277/6250)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨138, true, (219999/1000000)⟩, ⟨47, true, (31939/250000)⟩, ⟨246, true, (37407/200000)⟩, ⟨369, true, (10261/62500)⟩, ⟨567, true, (22113/125000)⟩, ⟨456, true, (4183/20000)⟩, ⟨278, true, (20017/100000)⟩, ⟨156, true, (1277/6250)⟩, ⟨146, true, (230921/1000000)⟩, ⟨36, true, (86489/500000)⟩, ⟨257, true, (258559/1000000)⟩, ⟨126, true, (111931/1000000)⟩, ⟨189, true, (225671/1000000)⟩, ⟨149, true, (117711/1000000)⟩, ⟨139, true, (17679/100000)⟩, ⟨78, true, (14511/62500)⟩, ⟨38, true, (24599/200000)⟩, ⟨579, true, (45669/250000)⟩, ⟨69, true, (2803/25000)⟩, ⟨59, true, (164313/1000000)⟩, ⟨356, true, (33369/125000)⟩, ⟨68, true, (46569/250000)⟩, ⟨24, true, (98397/500000)⟩, ⟨28, true, (59193/500000)⟩, ⟨346, true, (38463/100000)⟩, ⟨289, true, (577501/1000000)⟩, ⟨279, true, (443903/1000000)⟩, ⟨259, true, (73027/200000)⟩, ⟨249, true, (62977/125000)⟩, ⟨239, true, (436741/1000000)⟩, ⟨79, true, (206243/500000)⟩, ⟨17, true, (11997/31250)⟩, ⟨58, true, (735803/1000000)⟩, ⟨257, false, (232529/500000)⟩, ⟨57, false, (533179/1000000)⟩, ⟨27, true, (74969/500000)⟩, ⟨569, true, (35827/200000)⟩, ⟨16, true, (68281/500000)⟩, ⟨67, true, (106041/1000000)⟩, ⟨57, true, (189449/500000)⟩, ⟨689, true, (54001/200000)⟩, ⟨469, true, (227091/1000000)⟩, ⟨589, true, (363619/1000000)⟩, ⟨234, true, (390861/1000000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨359, false, (1104081/2000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 33, 35, 36, 38, 39, 44, 46, 48, 50, 51, 53, 54, 55, 56, 63, 66, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 104, [92, 17, 25, 82, 29, 73, 33], ⟨389, true, (239353/1000000)⟩⟩, ⟨.polynomial 111, [91, 43, 27, 78, 29, 74, 60], ⟨479, true, (462/3125)⟩⟩, ⟨.polynomial 35, [83, 39, 34, 82, 18, 9, 73], ⟨168, true, (151891/1000000)⟩⟩, ⟨.polynomial 38, [86, 75, 77, 82, 17, 76, 56], ⟨178, true, (135039/1000000)⟩⟩, ⟨.polynomial 39, [100, 76, 85, 34, 20, 21, 71], ⟨379, true, (26731/125000)⟩⟩, ⟨.polynomial 40, [48, 77, 89, 30, 95, 4, 57], ⟨237, true, (26327/125000)⟩⟩, ⟨.polynomial 117, [15, 100, 26], ⟨35, true, (53293/100000)⟩⟩, ⟨.polynomial 41, [16, 25, 10], ⟨39, true, (224637/500000)⟩⟩]
def state52 : List Endpoint := [⟨39, true, (224637/500000)⟩, ⟨35, true, (53293/100000)⟩, ⟨237, true, (26327/125000)⟩, ⟨379, true, (26731/125000)⟩, ⟨178, true, (135039/1000000)⟩, ⟨168, true, (151891/1000000)⟩, ⟨479, true, (462/3125)⟩, ⟨389, true, (239353/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 42, [103, 102, 13], ⟨45, true, (7903/20000)⟩⟩, ⟨.polynomial 43, [104, 46, 17], ⟨14, true, (460483/1000000)⟩⟩, ⟨.polynomial 105, [105, 28, 51], ⟨49, true, (432211/1000000)⟩⟩, ⟨.polynomial 46, [32, 29, 51], ⟨89, true, (568401/1000000)⟩⟩, ⟨.polynomial 47, [6, 102, 96], ⟨234, true, (49577/125000)⟩⟩, ⟨.polynomial 94, [102, 24, 20], ⟨125, true, (409251/1000000)⟩⟩, ⟨.polynomial 52, [24, 20, 87], ⟨258, true, (551729/1000000)⟩⟩, ⟨.polynomial 53, [99, 10, 13], ⟨349, true, (14209/31250)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (14209/31250)⟩, ⟨258, true, (551729/1000000)⟩, ⟨125, true, (409251/1000000)⟩, ⟨234, true, (49577/125000)⟩, ⟨89, true, (568401/1000000)⟩, ⟨49, true, (432211/1000000)⟩, ⟨14, true, (460483/1000000)⟩, ⟨45, true, (7903/20000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 55, [89, 33, 88], ⟨589, true, (92169/250000)⟩⟩, ⟨.polynomial 95, [48, 51], ⟨15, true, (22977/125000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (49577/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [89, 99, 56, 28, 8, 3, 32], ⟨469, true, (233551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 100, 57, 29, 35, 99, 16], ⟨678, true, (7757/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [90, 29, 58, 116, 121, 8, 2], ⟨236, true, (185983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [90, 2, 40, 117, 57, 112, 48], ⟨267, true, (154499/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [57, 27, 61, 117, 55, 38], ⟨68, true, (186837/1000000)⟩⟩]
def state54 : List Endpoint := [⟨68, true, (186837/1000000)⟩, ⟨267, true, (154499/1000000)⟩, ⟨236, true, (185983/1000000)⟩, ⟨678, true, (7757/62500)⟩, ⟨469, true, (233551/1000000)⟩, ⟨123, true, (49577/125000)⟩, ⟨15, true, (22977/125000)⟩, ⟨589, true, (92169/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [58, 28, 62, 118, 47, 9, 30], ⟨268, true, (54709/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 98, 40, 64, 118, 99, 37], ⟨179, true, (150463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [91, 110, 116, 20, 12, 109, 75], ⟨157, true, (29133/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 107, 38, 5, 53, 22, 1], ⟨679, true, (203383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [92, 108, 39, 6, 53, 27, 40], ⟨689, true, (139193/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [90, 104, 35, 119, 128, 20, 61], ⟨57, true, (38019/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [91, 105, 36, 120, 127, 125, 6], ⟨67, true, (53217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [91, 11, 118, 33, 129, 21, 124], ⟨16, true, (137123/1000000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (137123/1000000)⟩, ⟨67, true, (53217/500000)⟩, ⟨57, true, (38019/100000)⟩, ⟨689, true, (139193/500000)⟩, ⟨679, true, (203383/1000000)⟩, ⟨157, true, (29133/125000)⟩, ⟨179, true, (150463/1000000)⟩, ⟨268, true, (54709/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨16, true, (137123/1000000)⟩, ⟨67, true, (53217/500000)⟩, ⟨57, true, (38019/100000)⟩, ⟨689, true, (139193/500000)⟩, ⟨679, true, (203383/1000000)⟩, ⟨157, true, (29133/125000)⟩, ⟨268, true, (54709/250000)⟩, ⟨68, true, (186837/1000000)⟩, ⟨267, true, (154499/1000000)⟩, ⟨236, true, (185983/1000000)⟩, ⟨678, true, (7757/62500)⟩, ⟨469, true, (233551/1000000)⟩, ⟨123, true, (49577/125000)⟩, ⟨15, true, (22977/125000)⟩, ⟨589, true, (92169/250000)⟩, ⟨349, true, (14209/31250)⟩, ⟨258, true, (551729/1000000)⟩, ⟨234, true, (49577/125000)⟩, ⟨89, true, (568401/1000000)⟩, ⟨45, true, (7903/20000)⟩, ⟨39, true, (224637/500000)⟩, ⟨35, true, (53293/100000)⟩, ⟨237, true, (26327/125000)⟩, ⟨178, true, (135039/1000000)⟩, ⟨168, true, (151891/1000000)⟩, ⟨479, true, (462/3125)⟩, ⟨389, true, (239353/1000000)⟩, ⟨138, true, (219999/1000000)⟩, ⟨47, true, (31939/250000)⟩, ⟨246, true, (37407/200000)⟩, ⟨369, true, (10261/62500)⟩, ⟨567, true, (22113/125000)⟩, ⟨156, true, (1277/6250)⟩, ⟨146, true, (230921/1000000)⟩, ⟨257, true, (258559/1000000)⟩, ⟨149, true, (117711/1000000)⟩, ⟨139, true, (17679/100000)⟩, ⟨38, true, (24599/200000)⟩, ⟨579, true, (45669/250000)⟩, ⟨69, true, (2803/25000)⟩, ⟨59, true, (164313/1000000)⟩, ⟨24, true, (98397/500000)⟩, ⟨346, true, (38463/100000)⟩, ⟨289, true, (577501/1000000)⟩, ⟨259, true, (73027/200000)⟩, ⟨58, true, (735803/1000000)⟩, ⟨569, true, (35827/200000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 46, 48, 49, 50, 51, 54, 56, 57, 59, 64, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [62, 11, 88, 29, 92, 89], ⟨126, true, (112209/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [61, 47, 89, 91, 94, 83, 27], ⟨368, true, (14899/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [62, 48, 90, 92, 93, 82, 27], ⟨467, true, (51119/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [62, 27, 9, 2, 47, 79, 17], ⟨569, true, (45277/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [61, 84, 87, 89, 104, 45, 103], ⟨27, true, (150563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [62, 85, 88, 90, 86, 38, 37], ⟨167, true, (142507/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [61, 80, 31, 83, 48, 4, 36], ⟨367, true, (48183/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [60, 81, 45, 82, 28, 44, 27], ⟨37, true, (254707/1000000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (254707/1000000)⟩, ⟨367, true, (48183/250000)⟩, ⟨167, true, (142507/1000000)⟩, ⟨27, true, (150563/1000000)⟩, ⟨569, true, (45277/250000)⟩, ⟨467, true, (51119/500000)⟩, ⟨368, true, (14899/100000)⟩, ⟨126, true, (112209/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [61, 82, 46, 83, 77, 48], ⟨57, false, (106477/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [62, 83, 47, 84, 54, 27], ⟨78, true, (14583/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [63, 84, 48, 85, 71, 54], ⟨257, false, (464421/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [64, 85, 49, 86, 27, 54], ⟨278, true, (8081/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 86, 50, 87, 96, 39, 48], ⟨137, true, (51097/200000)⟩⟩, ⟨.polynomial 63, [14, 23], ⟨58, true, (184349/250000)⟩⟩, ⟨.polynomial 64, [6, 42, 99], ⟨34, true, (475463/1000000)⟩⟩, ⟨.polynomial 106, [43, 5, 92], ⟨48, true, (113521/250000)⟩⟩]
def state57 : List Endpoint := [⟨48, true, (113521/250000)⟩, ⟨34, true, (475463/1000000)⟩, ⟨58, true, (184349/250000)⟩, ⟨137, true, (51097/200000)⟩, ⟨278, true, (8081/40000)⟩, ⟨257, false, (464421/1000000)⟩, ⟨78, true, (14583/62500)⟩, ⟨57, false, (106477/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 107, [7, 111, 17], ⟨567, false, (332951/1000000)⟩⟩, ⟨.polynomial 96, [86, 19, 92], ⟨78, false, (251/625)⟩⟩, ⟨.polynomial 65, [18, 19, 12], ⟨17, true, (24129/62500)⟩⟩, ⟨.polynomial 67, [20, 58, 23], ⟨79, true, (421937/1000000)⟩⟩, ⟨.polynomial 68, [27, 59, 23], ⟨89, true, (577343/1000000)⟩⟩, ⟨.polynomial 71, [30, 109, 51], ⟨239, true, (443159/1000000)⟩⟩, ⟨.polynomial 72, [51, 110, 33], ⟨249, true, (256793/500000)⟩⟩, ⟨.polynomial 97, [113, 22, 55], ⟨125, true, (409529/1000000)⟩⟩]
def state58 : List Endpoint := [⟨125, true, (409529/1000000)⟩, ⟨249, true, (256793/500000)⟩, ⟨239, true, (443159/1000000)⟩, ⟨89, true, (577343/1000000)⟩, ⟨79, true, (421937/1000000)⟩, ⟨17, true, (24129/62500)⟩, ⟨78, false, (251/625)⟩, ⟨567, false, (332951/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 112, [58, 12, 99], ⟨258, true, (34599/62500)⟩⟩, ⟨.polynomial 73, [115, 113, 21], ⟨259, true, (91777/250000)⟩⟩, ⟨.polynomial 98, [25, 32, 50], ⟨128, true, (60367/125000)⟩⟩, ⟨.polynomial 74, [35, 115, 31], ⟨279, true, (225441/500000)⟩⟩, ⟨.polynomial 75, [34, 116, 31], ⟨289, true, (295111/500000)⟩⟩, ⟨.polynomial 76, [114, 22, 26], ⟨346, true, (38797/100000)⟩⟩, ⟨.polynomial 77, [27, 107, 40], ⟨468, true, (6387/20000)⟩⟩, ⟨.polynomial 78, [36, 106, 54], ⟨158, true, (461103/1000000)⟩⟩]
def state59 : List Endpoint := [⟨158, true, (461103/1000000)⟩, ⟨468, true, (6387/20000)⟩, ⟨346, true, (38797/100000)⟩, ⟨289, true, (295111/500000)⟩, ⟨279, true, (225441/500000)⟩, ⟨128, true, (60367/125000)⟩, ⟨259, true, (91777/250000)⟩, ⟨258, true, (34599/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨158, true, (461103/1000000)⟩, ⟨468, true, (6387/20000)⟩, ⟨346, true, (38797/100000)⟩, ⟨289, true, (295111/500000)⟩, ⟨279, true, (225441/500000)⟩, ⟨128, true, (60367/125000)⟩, ⟨259, true, (91777/250000)⟩, ⟨258, true, (34599/62500)⟩, ⟨125, true, (409529/1000000)⟩, ⟨249, true, (256793/500000)⟩, ⟨239, true, (443159/1000000)⟩, ⟨89, true, (577343/1000000)⟩, ⟨79, true, (421937/1000000)⟩, ⟨17, true, (24129/62500)⟩, ⟨78, false, (251/625)⟩, ⟨567, false, (332951/1000000)⟩, ⟨48, true, (113521/250000)⟩, ⟨34, true, (475463/1000000)⟩, ⟨58, true, (184349/250000)⟩, ⟨137, true, (51097/200000)⟩, ⟨257, false, (464421/1000000)⟩, ⟨78, true, (14583/62500)⟩, ⟨57, false, (106477/200000)⟩, ⟨27, true, (150563/1000000)⟩, ⟨569, true, (45277/250000)⟩, ⟨16, true, (137123/1000000)⟩, ⟨67, true, (53217/500000)⟩, ⟨57, true, (38019/100000)⟩, ⟨689, true, (139193/500000)⟩, ⟨679, true, (203383/1000000)⟩, ⟨157, true, (29133/125000)⟩, ⟨236, true, (185983/1000000)⟩, ⟨678, true, (7757/62500)⟩, ⟨469, true, (233551/1000000)⟩, ⟨123, true, (49577/125000)⟩, ⟨15, true, (22977/125000)⟩, ⟨589, true, (92169/250000)⟩, ⟨349, true, (14209/31250)⟩, ⟨234, true, (49577/125000)⟩, ⟨45, true, (7903/20000)⟩, ⟨35, true, (53293/100000)⟩, ⟨237, true, (26327/125000)⟩, ⟨168, true, (151891/1000000)⟩, ⟨567, true, (22113/125000)⟩, ⟨149, true, (117711/1000000)⟩, ⟨38, true, (24599/200000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (86341/100000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 28, 32, 33, 34, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 56, 63, 67, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 113, [43, 74, 32], ⟨568, true, (12313/31250)⟩⟩, ⟨.polynomial 1, [100, 19, 99, 46, 73], ⟨28, true, (118703/1000000)⟩⟩, ⟨.polynomial 108, [100, 18, 0, 41, 70], ⟨24, true, (198441/1000000)⟩⟩, ⟨.polynomial 82, [97, 24, 21, 29, 25], ⟨68, true, (94089/500000)⟩⟩, ⟨.polynomial 114, [90, 84, 6, 87, 53], ⟨356, true, (26901/100000)⟩⟩, ⟨.polynomial 83, [40, 41, 23, 80, 58], ⟨59, true, (166687/1000000)⟩⟩, ⟨.polynomial 109, [100, 35, 32, 30, 21], ⟨69, true, (114703/1000000)⟩⟩, ⟨.polynomial 100, [34, 80, 19, 81, 21], ⟨579, true, (185751/1000000)⟩⟩]
def state60 : List Endpoint := [⟨579, true, (185751/1000000)⟩, ⟨69, true, (114703/1000000)⟩, ⟨59, true, (166687/1000000)⟩, ⟨356, true, (26901/100000)⟩, ⟨68, true, (94089/500000)⟩, ⟨24, true, (198441/1000000)⟩, ⟨28, true, (118703/1000000)⟩, ⟨568, true, (12313/31250)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 13, [6, 89, 26, 100, 68], ⟨38, true, (61641/500000)⟩⟩, ⟨.polynomial 14, [27, 82, 20, 83, 61], ⟨78, true, (235213/1000000)⟩⟩, ⟨.polynomial 15, [102, 46, 13, 91, 70], ⟨389, true, (24119/100000)⟩⟩, ⟨.polynomial 118, [18, 84, 14, 85, 63], ⟨278, true, (25579/125000)⟩⟩, ⟨.polynomial 119, [93, 85, 1, 86, 64], ⟨378, true, (11633/125000)⟩⟩, ⟨.polynomial 115, [23, 57, 101, 50, 74], ⟨139, true, (90883/500000)⟩⟩, ⟨.polynomial 116, [24, 50, 20, 3, 71], ⟨359, true, (295667/1000000)⟩⟩, ⟨.polynomial 84, [24, 90, 103, 92, 74], ⟨149, true, (119357/1000000)⟩⟩]
def state61 : List Endpoint := [⟨149, true, (119357/1000000)⟩, ⟨359, true, (295667/1000000)⟩, ⟨139, true, (90883/500000)⟩, ⟨378, true, (11633/125000)⟩, ⟨278, true, (25579/125000)⟩, ⟨389, true, (24119/100000)⟩, ⟨78, true, (235213/1000000)⟩, ⟨38, true, (61641/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 16, [104, 52, 19, 91, 75], ⟨189, true, (287/1250)⟩⟩, ⟨.polynomial 86, [64, 40, 104, 30, 105, 43, 63], ⟨126, true, (112463/1000000)⟩⟩, ⟨.polynomial 22, [104, 22, 95, 59, 3, 108, 73], ⟨257, true, (263479/1000000)⟩⟩, ⟨.polynomial 87, [36, 106, 21, 69, 114, 29, 80], ⟨36, true, (34927/200000)⟩⟩, ⟨.polynomial 24, [105, 107, 100, 29, 22, 108, 84], ⟨146, true, (11651/50000)⟩⟩, ⟨.polynomial 88, [63, 27, 20, 109, 21, 108, 78], ⟨156, true, (102951/500000)⟩⟩, ⟨.polynomial 28, [61, 102, 116, 107, 117, 105, 93], ⟨456, true, (41831/200000)⟩⟩, ⟨.polynomial 90, [117, 42, 49, 106, 50, 103, 94], ⟨567, true, (178099/1000000)⟩⟩]
def state62 : List Endpoint := [⟨567, true, (178099/1000000)⟩, ⟨456, true, (41831/200000)⟩, ⟨156, true, (102951/500000)⟩, ⟨146, true, (11651/50000)⟩, ⟨36, true, (34927/200000)⟩, ⟨257, true, (263479/1000000)⟩, ⟨126, true, (112463/1000000)⟩, ⟨189, true, (287/1250)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 31, [8, 55, 112, 26, 33, 104, 87], ⟨369, true, (83303/500000)⟩⟩, ⟨.polynomial 32, [123, 26, 32, 120, 23, 2, 93], ⟨246, true, (47271/250000)⟩⟩, ⟨.polynomial 33, [124, 102, 44, 116, 24, 105, 86], ⟨47, true, (127971/1000000)⟩⟩, ⟨.polynomial 103, [61, 101, 32, 109, 119, 57, 47], ⟨138, true, (557/2500)⟩⟩, ⟨.polynomial 104, [120, 20, 31, 110, 38, 102, 48], ⟨389, true, (24413/100000)⟩⟩, ⟨.polynomial 111, [119, 65, 33, 107, 38, 103, 89], ⟨479, true, (150299/1000000)⟩⟩, ⟨.polynomial 35, [111, 55, 48, 110, 21, 8, 102], ⟨168, true, (30507/200000)⟩⟩, ⟨.polynomial 120, [39, 104, 106, 19, 119, 105, 90], ⟨178, true, (1363/10000)⟩⟩]
def state63 : List Endpoint := [⟨178, true, (1363/10000)⟩, ⟨168, true, (30507/200000)⟩, ⟨479, true, (150299/1000000)⟩, ⟨389, true, (24413/100000)⟩, ⟨138, true, (557/2500)⟩, ⟨47, true, (127971/1000000)⟩, ⟨246, true, (47271/250000)⟩, ⟨369, true, (83303/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨178, true, (1363/10000)⟩, ⟨168, true, (30507/200000)⟩, ⟨479, true, (150299/1000000)⟩, ⟨389, true, (24413/100000)⟩, ⟨138, true, (557/2500)⟩, ⟨47, true, (127971/1000000)⟩, ⟨246, true, (47271/250000)⟩, ⟨369, true, (83303/500000)⟩, ⟨567, true, (178099/1000000)⟩, ⟨456, true, (41831/200000)⟩, ⟨156, true, (102951/500000)⟩, ⟨146, true, (11651/50000)⟩, ⟨36, true, (34927/200000)⟩, ⟨257, true, (263479/1000000)⟩, ⟨126, true, (112463/1000000)⟩, ⟨189, true, (287/1250)⟩, ⟨149, true, (119357/1000000)⟩, ⟨139, true, (90883/500000)⟩, ⟨378, true, (11633/125000)⟩, ⟨278, true, (25579/125000)⟩, ⟨78, true, (235213/1000000)⟩, ⟨38, true, (61641/500000)⟩, ⟨579, true, (185751/1000000)⟩, ⟨69, true, (114703/1000000)⟩, ⟨59, true, (166687/1000000)⟩, ⟨356, true, (26901/100000)⟩, ⟨68, true, (94089/500000)⟩, ⟨24, true, (198441/1000000)⟩, ⟨28, true, (118703/1000000)⟩, ⟨346, true, (38797/100000)⟩, ⟨289, true, (295111/500000)⟩, ⟨279, true, (225441/500000)⟩, ⟨259, true, (91777/250000)⟩, ⟨79, true, (421937/1000000)⟩, ⟨17, true, (24129/62500)⟩, ⟨58, true, (184349/250000)⟩, ⟨57, false, (106477/200000)⟩, ⟨27, true, (150563/1000000)⟩, ⟨569, true, (45277/250000)⟩, ⟨16, true, (137123/1000000)⟩, ⟨67, true, (53217/500000)⟩, ⟨57, true, (38019/100000)⟩, ⟨689, true, (139193/500000)⟩, ⟨469, true, (233551/1000000)⟩, ⟨234, true, (49577/125000)⟩, ⟨35, true, (53293/100000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36, 38, 44, 45, 50, 54, 55, 56, 57, 58, 59, 60, 65, 70, 72, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 39, [45, 72, 80, 33, 21, 22, 67], ⟨379, true, (217403/1000000)⟩⟩, ⟨.polynomial 40, [45, 73, 84, 31, 90, 4, 54], ⟨237, true, (214671/1000000)⟩⟩, ⟨.polynomial 117, [14, 95, 27], ⟨35, true, (107329/200000)⟩⟩, ⟨.polynomial 41, [15, 26, 10], ⟨39, true, (56993/125000)⟩⟩, ⟨.polynomial 42, [98, 97, 13], ⟨45, true, (79031/200000)⟩⟩, ⟨.polynomial 43, [99, 44, 16], ⟨14, true, (463143/1000000)⟩⟩, ⟨.polynomial 105, [100, 29, 49], ⟨49, true, (220627/500000)⟩⟩, ⟨.polynomial 46, [33, 30, 49], ⟨89, true, (581267/1000000)⟩⟩]
def state64 : List Endpoint := [⟨89, true, (581267/1000000)⟩, ⟨49, true, (220627/500000)⟩, ⟨14, true, (463143/1000000)⟩, ⟨45, true, (79031/200000)⟩, ⟨39, true, (56993/125000)⟩, ⟨35, true, (107329/200000)⟩, ⟨237, true, (214671/1000000)⟩, ⟨379, true, (217403/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 47, [6, 97, 91], ⟨234, true, (400671/1000000)⟩⟩, ⟨.polynomial 94, [97, 23, 19], ⟨125, true, (82273/200000)⟩⟩, ⟨.polynomial 52, [23, 29, 83], ⟨258, true, (561111/1000000)⟩⟩, ⟨.polynomial 53, [94, 10, 13], ⟨349, true, (230351/500000)⟩⟩, ⟨.polynomial 121, [93, 30, 85], ⟨358, true, (34883/125000)⟩⟩, ⟨.polynomial 55, [86, 35, 85], ⟨589, true, (371751/1000000)⟩⟩, ⟨.polynomial 95, [48, 50], ⟨15, true, (3703/20000)⟩⟩, ⟨.polynomial 60, [6], ⟨123, true, (400671/1000000)⟩⟩]
def state65 : List Endpoint := [⟨123, true, (400671/1000000)⟩, ⟨15, true, (3703/20000)⟩, ⟨589, true, (371751/1000000)⟩, ⟨358, true, (34883/125000)⟩, ⟨349, true, (230351/500000)⟩, ⟨258, true, (561111/1000000)⟩, ⟨125, true, (82273/200000)⟩, ⟨234, true, (400671/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [86, 95, 55, 28, 9, 4, 32], ⟨469, true, (237469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 96, 56, 29, 37, 35, 17], ⟨678, true, (125031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [87, 29, 57, 112, 116, 9, 2], ⟨236, true, (37491/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [87, 2, 42, 113, 56, 108, 50], ⟨267, true, (77933/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [56, 28, 60, 113, 55, 40], ⟨68, true, (188507/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [57, 29, 61, 114, 49, 10, 40], ⟨268, true, (222159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [89, 95, 42, 63, 114, 96, 37], ⟨179, true, (152367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [88, 106, 112, 21, 13, 105, 73], ⟨157, true, (233369/1000000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (233369/1000000)⟩, ⟨179, true, (152367/1000000)⟩, ⟨268, true, (222159/1000000)⟩, ⟨68, true, (188507/1000000)⟩, ⟨267, true, (77933/500000)⟩, ⟨236, true, (37491/200000)⟩, ⟨678, true, (125031/1000000)⟩, ⟨469, true, (237469/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 103, 38, 5, 55, 23, 1], ⟨679, true, (206351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 104, 39, 6, 55, 28, 40], ⟨689, true, (70933/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [87, 101, 45, 115, 123, 21, 61], ⟨57, true, (190609/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [88, 102, 46, 116, 122, 121, 6], ⟨67, true, (106673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [88, 11, 114, 34, 124, 22, 120], ⟨16, true, (137443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [89, 12, 115, 35, 119, 116], ⟨126, true, (28181/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [88, 68, 116, 118, 121, 17, 33], ⟨368, true, (29961/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [89, 69, 117, 119, 120, 109, 33], ⟨467, true, (25663/250000)⟩⟩]
def state67 : List Endpoint := [⟨467, true, (25663/250000)⟩, ⟨368, true, (29961/200000)⟩, ⟨126, true, (28181/250000)⟩, ⟨16, true, (137443/1000000)⟩, ⟨67, true, (106673/1000000)⟩, ⟨57, true, (190609/500000)⟩, ⟨689, true, (70933/250000)⟩, ⟨679, true, (206351/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [89, 33, 10, 2, 64, 106, 18], ⟨569, true, (36457/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [88, 111, 114, 116, 131, 60, 130], ⟨27, true, (15089/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [89, 112, 115, 117, 113, 45, 44], ⟨167, true, (143239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [88, 107, 37, 110, 64, 4, 42], ⟨367, true, (194269/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [87, 108, 58, 109, 33, 57, 32], ⟨37, true, (256749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [88, 109, 59, 110, 104, 61], ⟨57, false, (13299/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [89, 110, 60, 111, 73, 30], ⟨78, true, (47183/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [90, 111, 61, 112, 98, 71], ⟨257, false, (116017/250000)⟩⟩]
def state68 : List Endpoint := [⟨257, false, (116017/250000)⟩, ⟨78, true, (47183/200000)⟩, ⟨57, false, (13299/25000)⟩, ⟨37, true, (256749/1000000)⟩, ⟨367, true, (194269/1000000)⟩, ⟨167, true, (143239/1000000)⟩, ⟨27, true, (15089/100000)⟩, ⟨569, true, (36457/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨257, false, (116017/250000)⟩, ⟨78, true, (47183/200000)⟩, ⟨57, false, (13299/25000)⟩, ⟨37, true, (256749/1000000)⟩, ⟨367, true, (194269/1000000)⟩, ⟨167, true, (143239/1000000)⟩, ⟨27, true, (15089/100000)⟩, ⟨569, true, (36457/200000)⟩, ⟨467, true, (25663/250000)⟩, ⟨126, true, (28181/250000)⟩, ⟨16, true, (137443/1000000)⟩, ⟨67, true, (106673/1000000)⟩, ⟨57, true, (190609/500000)⟩, ⟨689, true, (70933/250000)⟩, ⟨679, true, (206351/1000000)⟩, ⟨157, true, (233369/1000000)⟩, ⟨268, true, (222159/1000000)⟩, ⟨68, true, (188507/1000000)⟩, ⟨267, true, (77933/500000)⟩, ⟨236, true, (37491/200000)⟩, ⟨678, true, (125031/1000000)⟩, ⟨469, true, (237469/1000000)⟩, ⟨15, true, (3703/20000)⟩, ⟨589, true, (371751/1000000)⟩, ⟨358, true, (34883/125000)⟩, ⟨349, true, (230351/500000)⟩, ⟨258, true, (561111/1000000)⟩, ⟨234, true, (400671/1000000)⟩, ⟨45, true, (79031/200000)⟩, ⟨35, true, (107329/200000)⟩, ⟨237, true, (214671/1000000)⟩, ⟨178, true, (1363/10000)⟩, ⟨168, true, (30507/200000)⟩, ⟨389, true, (24413/100000)⟩, ⟨138, true, (557/2500)⟩, ⟨47, true, (127971/1000000)⟩, ⟨246, true, (47271/250000)⟩, ⟨369, true, (83303/500000)⟩, ⟨567, true, (178099/1000000)⟩, ⟨156, true, (102951/500000)⟩, ⟨257, true, (263479/1000000)⟩, ⟨139, true, (90883/500000)⟩, ⟨38, true, (61641/500000)⟩, ⟨579, true, (185751/1000000)⟩, ⟨69, true, (114703/1000000)⟩, ⟨289, true, (295111/500000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 35, 37, 38, 40, 41, 43, 44, 45, 46, 47, 48, 50, 53, 57, 61, 62, 63, 70, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [51, 72, 43, 73, 26, 45], ⟨278, true, (205979/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 73, 44, 74, 82, 35, 42], ⟨137, true, (5181/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, false⟩, [53, 74, 45, 75, 26, 35], ⟨378, true, (46801/500000)⟩⟩, ⟨.polynomial 63, [14, 23], ⟨58, true, (369277/500000)⟩⟩, ⟨.polynomial 64, [7, 39, 86], ⟨34, true, (11943/25000)⟩⟩, ⟨.polynomial 106, [40, 6, 80], ⟨48, true, (228443/500000)⟩⟩, ⟨.polynomial 107, [8, 98, 17], ⟨567, false, (332287/1000000)⟩⟩, ⟨.polynomial 96, [74, 19, 80], ⟨78, false, (100143/250000)⟩⟩]
def state69 : List Endpoint := [⟨78, false, (100143/250000)⟩, ⟨567, false, (332287/1000000)⟩, ⟨48, true, (228443/500000)⟩, ⟨34, true, (11943/25000)⟩, ⟨58, true, (369277/500000)⟩, ⟨378, true, (46801/500000)⟩, ⟨137, true, (5181/20000)⟩, ⟨278, true, (205979/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 65, [18, 19, 13], ⟨17, true, (77471/200000)⟩⟩, ⟨.polynomial 67, [20, 53, 23], ⟨79, true, (427727/1000000)⟩⟩, ⟨.polynomial 68, [27, 54, 23], ⟨89, true, (293471/500000)⟩⟩, ⟨.polynomial 71, [30, 96, 48], ⟨239, true, (447061/1000000)⟩⟩, ⟨.polynomial 72, [48, 97, 33], ⟨249, true, (519553/1000000)⟩⟩, ⟨.polynomial 97, [100, 22, 52], ⟨125, true, (205813/500000)⟩⟩, ⟨.polynomial 112, [54, 13, 87], ⟨258, true, (281229/500000)⟩⟩, ⟨.polynomial 73, [102, 100, 22], ⟨259, true, (73657/200000)⟩⟩]
def state70 : List Endpoint := [⟨259, true, (73657/200000)⟩, ⟨258, true, (281229/500000)⟩, ⟨125, true, (205813/500000)⟩, ⟨249, true, (519553/1000000)⟩, ⟨239, true, (447061/1000000)⟩, ⟨89, true, (293471/500000)⟩, ⟨79, true, (427727/1000000)⟩, ⟨17, true, (77471/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 74, [34, 101, 30], ⟨279, true, (455217/1000000)⟩⟩, ⟨.polynomial 75, [33, 102, 30], ⟨289, true, (598891/1000000)⟩⟩, ⟨.polynomial 76, [100, 22, 26], ⟨346, true, (389921/1000000)⟩⟩, ⟨.polynomial 122, [99, 16, 92], ⟨358, true, (139801/500000)⟩⟩, ⟨.polynomial 77, [28, 95, 40], ⟨468, true, (320683/1000000)⟩⟩, ⟨.polynomial 78, [36, 94, 52], ⟨158, true, (462669/1000000)⟩⟩, ⟨.polynomial 113, [60, 95, 42], ⟨568, true, (39613/100000)⟩⟩, ⟨.polynomial 1, [120, 19, 119, 65, 94], ⟨28, true, (2973/25000)⟩⟩]
def state71 : List Endpoint := [⟨28, true, (2973/25000)⟩, ⟨568, true, (39613/100000)⟩, ⟨158, true, (462669/1000000)⟩, ⟨468, true, (320683/1000000)⟩, ⟨358, true, (139801/500000)⟩, ⟨346, true, (389921/1000000)⟩, ⟨289, true, (598891/1000000)⟩, ⟨279, true, (455217/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 108, [120, 18, 0, 52, 91], ⟨24, true, (99717/500000)⟩⟩, ⟨.polynomial 82, [117, 26, 21, 36, 27], ⟨68, true, (5917/31250)⟩⟩, ⟨.polynomial 83, [48, 49, 22, 100, 78], ⟨59, true, (42029/250000)⟩⟩, ⟨.polynomial 109, [119, 41, 38, 34, 20], ⟨69, true, (116271/1000000)⟩⟩, ⟨.polynomial 100, [40, 100, 18, 101, 20], ⟨579, true, (187811/1000000)⟩⟩, ⟨.polynomial 13, [5, 9, 25, 119, 88], ⟨38, true, (30893/250000)⟩⟩, ⟨.polynomial 14, [26, 102, 19, 103, 81], ⟨78, true, (118569/500000)⟩⟩, ⟨.polynomial 15, [121, 54, 13, 11, 90], ⟨389, true, (48981/200000)⟩⟩]
def state72 : List Endpoint := [⟨389, true, (48981/200000)⟩, ⟨78, true, (118569/500000)⟩, ⟨38, true, (30893/250000)⟩, ⟨579, true, (187811/1000000)⟩, ⟨69, true, (116271/1000000)⟩, ⟨59, true, (42029/250000)⟩, ⟨68, true, (5917/31250)⟩, ⟨24, true, (99717/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨389, true, (48981/200000)⟩, ⟨78, true, (118569/500000)⟩, ⟨38, true, (30893/250000)⟩, ⟨579, true, (187811/1000000)⟩, ⟨69, true, (116271/1000000)⟩, ⟨59, true, (42029/250000)⟩, ⟨68, true, (5917/31250)⟩, ⟨24, true, (99717/500000)⟩, ⟨28, true, (2973/25000)⟩, ⟨568, true, (39613/100000)⟩, ⟨158, true, (462669/1000000)⟩, ⟨468, true, (320683/1000000)⟩, ⟨358, true, (139801/500000)⟩, ⟨346, true, (389921/1000000)⟩, ⟨289, true, (598891/1000000)⟩, ⟨279, true, (455217/1000000)⟩, ⟨259, true, (73657/200000)⟩, ⟨258, true, (281229/500000)⟩, ⟨125, true, (205813/500000)⟩, ⟨249, true, (519553/1000000)⟩, ⟨239, true, (447061/1000000)⟩, ⟨79, true, (427727/1000000)⟩, ⟨17, true, (77471/200000)⟩, ⟨34, true, (11943/25000)⟩, ⟨58, true, (369277/500000)⟩, ⟨137, true, (5181/20000)⟩, ⟨257, false, (116017/250000)⟩, ⟨57, false, (13299/25000)⟩, ⟨27, true, (15089/100000)⟩, ⟨569, true, (36457/200000)⟩, ⟨16, true, (137443/1000000)⟩, ⟨67, true, (106673/1000000)⟩, ⟨57, true, (190609/500000)⟩, ⟨689, true, (70933/250000)⟩, ⟨236, true, (37491/200000)⟩, ⟨469, true, (237469/1000000)⟩, ⟨589, true, (371751/1000000)⟩, ⟨349, true, (230351/500000)⟩, ⟨234, true, (400671/1000000)⟩, ⟨45, true, (79031/200000)⟩, ⟨35, true, (107329/200000)⟩, ⟨237, true, (214671/1000000)⟩, ⟨168, true, (30507/200000)⟩, ⟨79, false, (324089/500000)⟩, ⟨169, true, (13489/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 30, 32, 34, 38, 39, 42, 43, 44, 45, 51, 53, 55, 57, 59, 60, 61, 62, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 118, [17, 69, 14, 70, 48], ⟨278, true, (207771/1000000)⟩⟩, ⟨.polynomial 119, [13, 70, 1, 71, 49], ⟨378, true, (93837/1000000)⟩⟩, ⟨.polynomial 116, [22, 38, 18, 2, 55], ⟨359, true, (75227/250000)⟩⟩, ⟨.polynomial 84, [22, 74, 86, 76, 58], ⟨149, true, (60181/500000)⟩⟩, ⟨.polynomial 16, [87, 40, 18, 75, 59], ⟨189, true, (116073/500000)⟩⟩, ⟨.polynomial 86, [49, 33, 87, 27, 88, 36, 48], ⟨126, true, (4511/40000)⟩⟩, ⟨.polynomial 22, [87, 21, 79, 47, 3, 91, 57], ⟨257, true, (3333/12500)⟩⟩, ⟨.polynomial 87, [30, 89, 20, 53, 97, 27, 64], ⟨36, true, (87849/500000)⟩⟩]
def state73 : List Endpoint := [⟨36, true, (87849/500000)⟩, ⟨257, true, (3333/12500)⟩, ⟨126, true, (4511/40000)⟩, ⟨189, true, (116073/500000)⟩, ⟨149, true, (60181/500000)⟩, ⟨359, true, (75227/250000)⟩, ⟨378, true, (93837/1000000)⟩, ⟨278, true, (207771/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 24, [88, 90, 84, 27, 21, 91, 68], ⟨146, true, (234279/1000000)⟩⟩, ⟨.polynomial 88, [51, 25, 18, 92, 19, 91, 62], ⟨156, true, (41409/200000)⟩⟩, ⟨.polynomial 28, [49, 86, 99, 90, 100, 88, 77], ⟨456, true, (52289/250000)⟩⟩, ⟨.polynomial 90, [100, 36, 42, 89, 43, 87, 78], ⟨567, true, (22369/125000)⟩⟩, ⟨.polynomial 31, [8, 46, 95, 25, 31, 88, 71], ⟨369, true, (168093/1000000)⟩⟩, ⟨.polynomial 32, [106, 24, 30, 103, 21, 2, 77], ⟨246, true, (38101/200000)⟩⟩, ⟨.polynomial 33, [107, 86, 38, 99, 22, 89, 70], ⟨47, true, (64063/500000)⟩⟩, ⟨.polynomial 123, [53, 44, 52, 99, 35, 4, 72], ⟨356, true, (135167/500000)⟩⟩]
def state74 : List Endpoint := [⟨356, true, (135167/500000)⟩, ⟨47, true, (64063/500000)⟩, ⟨246, true, (38101/200000)⟩, ⟨369, true, (168093/1000000)⟩, ⟨567, true, (22369/125000)⟩, ⟨456, true, (52289/250000)⟩, ⟨156, true, (41409/200000)⟩, ⟨146, true, (234279/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 104, [103, 19, 30, 93, 36, 86, 42], ⟨389, true, (15453/62500)⟩⟩, ⟨.polynomial 111, [102, 53, 32, 91, 36, 87, 73], ⟨479, true, (151807/1000000)⟩⟩, ⟨.polynomial 35, [30, 48, 42, 94, 20, 8, 86], ⟨168, true, (15309/100000)⟩⟩, ⟨.polynomial 120, [37, 88, 90, 18, 102, 89, 74], ⟨178, true, (68591/500000)⟩⟩, ⟨.polynomial 39, [60, 89, 32, 41, 22, 23, 84], ⟨379, true, (55073/250000)⟩⟩, ⟨.polynomial 40, [59, 90, 100, 35, 106, 4, 71], ⟨237, true, (108717/500000)⟩⟩, ⟨.polynomial 117, [14, 111, 6], ⟨35, true, (67379/125000)⟩⟩, ⟨.polynomial 41, [15, 27, 10], ⟨39, true, (230031/500000)⟩⟩]
def state75 : List Endpoint := [⟨39, true, (230031/500000)⟩, ⟨35, true, (67379/125000)⟩, ⟨237, true, (108717/500000)⟩, ⟨379, true, (55073/250000)⟩, ⟨178, true, (68591/500000)⟩, ⟨168, true, (15309/100000)⟩, ⟨479, true, (151807/1000000)⟩, ⟨389, true, (15453/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 42, [114, 113, 13], ⟨45, true, (98789/250000)⟩⟩, ⟨.polynomial 43, [115, 55, 16], ⟨14, true, (232361/500000)⟩⟩, ⟨.polynomial 105, [116, 30, 61], ⟨49, true, (22337/50000)⟩⟩, ⟨.polynomial 46, [33, 31, 60], ⟨89, true, (589347/1000000)⟩⟩, ⟨.polynomial 47, [6, 113, 107], ⟨234, true, (201717/500000)⟩⟩, ⟨.polynomial 94, [113, 23, 19], ⟨125, true, (20641/50000)⟩⟩, ⟨.polynomial 52, [23, 29, 100], ⟨258, true, (567411/1000000)⟩⟩, ⟨.polynomial 53, [110, 10, 13], ⟨349, true, (465099/1000000)⟩⟩]
def state76 : List Endpoint := [⟨349, true, (465099/1000000)⟩, ⟨258, true, (567411/1000000)⟩, ⟨125, true, (20641/50000)⟩, ⟨234, true, (201717/500000)⟩, ⟨89, true, (589347/1000000)⟩, ⟨49, true, (22337/50000)⟩, ⟨14, true, (232361/500000)⟩, ⟨45, true, (98789/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 121, [109, 30, 102], ⟨358, true, (279837/1000000)⟩⟩, ⟨.polynomial 55, [103, 36, 102], ⟨589, true, (373811/1000000)⟩⟩, ⟨.polynomial 95, [56, 61], ⟨15, true, (18593/100000)⟩⟩, ⟨.polynomial 60, [6], ⟨123, true, (201717/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [103, 112, 66, 28, 9, 4, 32], ⟨469, true, (240001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [104, 113, 67, 29, 38, 35, 17], ⟨678, true, (126069/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [104, 29, 68, 128, 132, 9, 2], ⟨236, true, (47109/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [104, 2, 43, 129, 67, 124, 54], ⟨267, true, (78353/500000)⟩⟩]
def state77 : List Endpoint := [⟨267, true, (78353/500000)⟩, ⟨236, true, (47109/250000)⟩, ⟨678, true, (126069/1000000)⟩, ⟨469, true, (240001/1000000)⟩, ⟨123, true, (201717/500000)⟩, ⟨15, true, (18593/100000)⟩, ⟨589, true, (373811/1000000)⟩, ⟨358, true, (279837/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨267, true, (78353/500000)⟩, ⟨236, true, (47109/250000)⟩, ⟨678, true, (126069/1000000)⟩, ⟨469, true, (240001/1000000)⟩, ⟨15, true, (18593/100000)⟩, ⟨589, true, (373811/1000000)⟩, ⟨358, true, (279837/1000000)⟩, ⟨349, true, (465099/1000000)⟩, ⟨258, true, (567411/1000000)⟩, ⟨125, true, (20641/50000)⟩, ⟨234, true, (201717/500000)⟩, ⟨89, true, (589347/1000000)⟩, ⟨14, true, (232361/500000)⟩, ⟨45, true, (98789/250000)⟩, ⟨39, true, (230031/500000)⟩, ⟨35, true, (67379/125000)⟩, ⟨237, true, (108717/500000)⟩, ⟨379, true, (55073/250000)⟩, ⟨178, true, (68591/500000)⟩, ⟨168, true, (15309/100000)⟩, ⟨479, true, (151807/1000000)⟩, ⟨389, true, (15453/62500)⟩, ⟨47, true, (64063/500000)⟩, ⟨246, true, (38101/200000)⟩, ⟨369, true, (168093/1000000)⟩, ⟨567, true, (22369/125000)⟩, ⟨456, true, (52289/250000)⟩, ⟨156, true, (41409/200000)⟩, ⟨146, true, (234279/1000000)⟩, ⟨257, true, (3333/12500)⟩, ⟨126, true, (4511/40000)⟩, ⟨189, true, (116073/500000)⟩, ⟨278, true, (207771/1000000)⟩, ⟨78, true, (118569/500000)⟩, ⟨38, true, (30893/250000)⟩, ⟨579, true, (187811/1000000)⟩, ⟨69, true, (116271/1000000)⟩, ⟨59, true, (42029/250000)⟩, ⟨24, true, (99717/500000)⟩, ⟨28, true, (2973/25000)⟩, ⟨346, true, (389921/1000000)⟩, ⟨289, true, (598891/1000000)⟩, ⟨279, true, (455217/1000000)⟩, ⟨259, true, (73657/200000)⟩, ⟨58, true, (369277/500000)⟩, ⟨57, false, (13299/25000)⟩, ⟨569, true, (36457/200000)⟩, ⟨67, true, (106673/1000000)⟩, ⟨57, true, (190609/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 39, 41, 42, 43, 44, 45, 47, 48, 53, 54, 55, 56, 64, 67, 69, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [45, 25, 47, 93, 44, 33], ⟨68, true, (94779/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [46, 26, 48, 94, 40, 9, 33], ⟨268, true, (56097/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 76, 35, 50, 94, 77, 33], ⟨179, true, (153637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [69, 86, 92, 19, 12, 85, 54], ⟨157, true, (233579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 84, 34, 5, 46, 21, 1], ⟨679, true, (52093/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 85, 35, 6, 46, 26, 36], ⟨689, true, (14363/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [68, 82, 38, 95, 103, 19, 50], ⟨57, true, (76389/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [69, 83, 39, 96, 102, 101, 6], ⟨67, true, (106823/1000000)⟩⟩]
def state78 : List Endpoint := [⟨67, true, (106823/1000000)⟩, ⟨57, true, (76389/200000)⟩, ⟨689, true, (14363/50000)⟩, ⟨679, true, (52093/250000)⟩, ⟨157, true, (233579/1000000)⟩, ⟨179, true, (153637/1000000)⟩, ⟨268, true, (56097/250000)⟩, ⟨68, true, (94779/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 11, 94, 31, 104, 20, 100], ⟨16, true, (4301/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [70, 12, 95, 32, 99, 96], ⟨126, true, (56541/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [69, 56, 96, 98, 101, 16, 31], ⟨368, true, (150461/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [70, 57, 97, 99, 100, 90, 31], ⟨467, true, (51453/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [70, 31, 10, 2, 55, 87, 17], ⟨569, true, (22887/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [69, 92, 94, 96, 111, 51, 110], ⟨27, true, (151087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [70, 93, 95, 97, 94, 42, 41], ⟨167, true, (35929/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [69, 88, 35, 91, 55, 4, 39], ⟨367, true, (39059/200000)⟩⟩]
def state79 : List Endpoint := [⟨367, true, (39059/200000)⟩, ⟨167, true, (35929/250000)⟩, ⟨27, true, (151087/1000000)⟩, ⟨569, true, (22887/125000)⟩, ⟨467, true, (51453/500000)⟩, ⟨368, true, (150461/1000000)⟩, ⟨126, true, (56541/500000)⟩, ⟨16, true, (4301/31250)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 89, 51, 90, 31, 50, 30], ⟨37, true, (258099/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [69, 90, 52, 91, 85, 54], ⟨57, false, (106341/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [70, 91, 53, 92, 62, 29], ⟨78, true, (3712/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [71, 92, 54, 93, 79, 62], ⟨257, false, (231929/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [72, 93, 55, 94, 28, 61], ⟨278, true, (208657/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, false⟩, [73, 94, 56, 95, 27, 42], ⟨378, true, (47149/500000)⟩⟩, ⟨.polynomial 63, [14, 24], ⟨58, true, (369871/500000)⟩⟩, ⟨.polynomial 64, [6, 45, 106], ⟨34, true, (19169/40000)⟩⟩]
def state80 : List Endpoint := [⟨34, true, (19169/40000)⟩, ⟨58, true, (369871/500000)⟩, ⟨378, true, (47149/500000)⟩, ⟨278, true, (208657/1000000)⟩, ⟨257, false, (231929/500000)⟩, ⟨78, true, (3712/15625)⟩, ⟨57, false, (106341/200000)⟩, ⟨37, true, (258099/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 106, [46, 5, 100], ⟨48, true, (229347/500000)⟩⟩, ⟨.polynomial 107, [7, 118, 17], ⟨567, false, (165941/500000)⟩⟩, ⟨.polynomial 96, [94, 19, 100], ⟨78, false, (79969/200000)⟩⟩, ⟨.polynomial 65, [18, 19, 12], ⟨17, true, (388171/1000000)⟩⟩, ⟨.polynomial 67, [20, 64, 23], ⟨79, true, (215733/500000)⟩⟩, ⟨.polynomial 68, [28, 65, 23], ⟨89, true, (593089/1000000)⟩⟩, ⟨.polynomial 71, [31, 116, 54], ⟨239, true, (449529/1000000)⟩⟩, ⟨.polynomial 72, [54, 117, 34], ⟨249, true, (261753/500000)⟩⟩]
def state81 : List Endpoint := [⟨249, true, (261753/500000)⟩, ⟨239, true, (449529/1000000)⟩, ⟨89, true, (593089/1000000)⟩, ⟨79, true, (215733/500000)⟩, ⟨17, true, (388171/1000000)⟩, ⟨78, false, (79969/200000)⟩, ⟨567, false, (165941/500000)⟩, ⟨48, true, (229347/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨249, true, (261753/500000)⟩, ⟨239, true, (449529/1000000)⟩, ⟨89, true, (593089/1000000)⟩, ⟨79, true, (215733/500000)⟩, ⟨17, true, (388171/1000000)⟩, ⟨78, false, (79969/200000)⟩, ⟨567, false, (165941/500000)⟩, ⟨48, true, (229347/500000)⟩, ⟨34, true, (19169/40000)⟩, ⟨58, true, (369871/500000)⟩, ⟨378, true, (47149/500000)⟩, ⟨278, true, (208657/1000000)⟩, ⟨257, false, (231929/500000)⟩, ⟨78, true, (3712/15625)⟩, ⟨57, false, (106341/200000)⟩, ⟨367, true, (39059/200000)⟩, ⟨27, true, (151087/1000000)⟩, ⟨569, true, (22887/125000)⟩, ⟨467, true, (51453/500000)⟩, ⟨126, true, (56541/500000)⟩, ⟨16, true, (4301/31250)⟩, ⟨67, true, (106823/1000000)⟩, ⟨57, true, (76389/200000)⟩, ⟨689, true, (14363/50000)⟩, ⟨679, true, (52093/250000)⟩, ⟨157, true, (233579/1000000)⟩, ⟨268, true, (56097/250000)⟩, ⟨267, true, (78353/500000)⟩, ⟨236, true, (47109/250000)⟩, ⟨678, true, (126069/1000000)⟩, ⟨469, true, (240001/1000000)⟩, ⟨15, true, (18593/100000)⟩, ⟨589, true, (373811/1000000)⟩, ⟨349, true, (465099/1000000)⟩, ⟨234, true, (201717/500000)⟩, ⟨45, true, (98789/250000)⟩, ⟨35, true, (67379/125000)⟩, ⟨237, true, (108717/500000)⟩, ⟨178, true, (68591/500000)⟩, ⟨168, true, (15309/100000)⟩, ⟨567, true, (22369/125000)⟩, ⟨456, true, (52289/250000)⟩, ⟨156, true, (41409/200000)⟩, ⟨257, true, (3333/12500)⟩, ⟨38, true, (30893/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 39, 42, 45, 47, 48, 50, 51, 57, 58, 59, 61, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 97, [84, 19, 42], ⟨125, true, (413127/1000000)⟩⟩, ⟨.polynomial 112, [44, 12, 71], ⟨258, true, (568297/1000000)⟩⟩, ⟨.polynomial 73, [86, 84, 19], ⟨259, true, (46137/125000)⟩⟩, ⟨.polynomial 74, [30, 85, 27], ⟨279, true, (229039/500000)⟩⟩, ⟨.polynomial 75, [30, 86, 27], ⟨289, true, (75581/125000)⟩⟩, ⟨.polynomial 76, [84, 20, 23], ⟨346, true, (391201/1000000)⟩⟩, ⟨.polynomial 122, [83, 16, 76], ⟨358, true, (140149/500000)⟩⟩, ⟨.polynomial 77, [25, 79, 36], ⟨468, true, (12879/40000)⟩⟩]
def state82 : List Endpoint := [⟨468, true, (12879/40000)⟩, ⟨358, true, (140149/500000)⟩, ⟨346, true, (391201/1000000)⟩, ⟨289, true, (75581/125000)⟩, ⟨279, true, (229039/500000)⟩, ⟨259, true, (46137/125000)⟩, ⟨258, true, (568297/1000000)⟩, ⟨125, true, (413127/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 78, [33, 78, 46], ⟨158, true, (463761/1000000)⟩⟩, ⟨.polynomial 113, [49, 79, 38], ⟨568, true, (398021/1000000)⟩⟩, ⟨.polynomial 1, [104, 19, 103, 54, 78], ⟨28, true, (119141/1000000)⟩⟩, ⟨.polynomial 108, [104, 18, 0, 46, 75], ⟨24, true, (20011/100000)⟩⟩, ⟨.polynomial 82, [101, 25, 21, 33, 26], ⟨68, true, (190171/1000000)⟩⟩, ⟨.polynomial 83, [44, 45, 22, 84, 62], ⟨59, true, (84537/500000)⟩⟩, ⟨.polynomial 109, [103, 38, 35, 31, 20], ⟨69, true, (117323/1000000)⟩⟩, ⟨.polynomial 100, [37, 84, 18, 85, 20], ⟨579, true, (189191/1000000)⟩⟩]
def state83 : List Endpoint := [⟨579, true, (189191/1000000)⟩, ⟨69, true, (117323/1000000)⟩, ⟨59, true, (84537/500000)⟩, ⟨68, true, (190171/1000000)⟩, ⟨24, true, (20011/100000)⟩, ⟨28, true, (119141/1000000)⟩, ⟨568, true, (398021/1000000)⟩, ⟨158, true, (463761/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 13, [5, 9, 25, 103, 72], ⟨38, true, (61941/500000)⟩⟩, ⟨.polynomial 14, [26, 86, 19, 87, 65], ⟨78, true, (4769/20000)⟩⟩, ⟨.polynomial 15, [105, 50, 13, 11, 74], ⟨389, true, (247599/1000000)⟩⟩, ⟨.polynomial 118, [17, 88, 14, 89, 67], ⟨278, true, (41969/200000)⟩⟩, ⟨.polynomial 119, [13, 89, 1, 90, 68], ⟨378, true, (94443/1000000)⟩⟩, ⟨.polynomial 116, [22, 53, 18, 2, 74], ⟨359, true, (38059/125000)⟩⟩, ⟨.polynomial 84, [22, 93, 105, 95, 77], ⟨149, true, (30257/250000)⟩⟩, ⟨.polynomial 16, [106, 55, 18, 94, 78], ⟨189, true, (233843/1000000)⟩⟩]
def state84 : List Endpoint := [⟨189, true, (233843/1000000)⟩, ⟨149, true, (30257/250000)⟩, ⟨359, true, (38059/125000)⟩, ⟨378, true, (94443/1000000)⟩, ⟨278, true, (41969/200000)⟩, ⟨389, true, (247599/1000000)⟩, ⟨78, true, (4769/20000)⟩, ⟨38, true, (61941/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 22, [105, 20, 97, 61, 2, 109, 75], ⟨257, true, (268753/1000000)⟩⟩, ⟨.polynomial 87, [33, 107, 19, 71, 115, 26, 82], ⟨36, true, (44097/250000)⟩⟩, ⟨.polynomial 24, [106, 108, 102, 26, 20, 109, 86], ⟨146, true, (23511/100000)⟩⟩, ⟨.polynomial 88, [66, 24, 17, 110, 18, 109, 80], ⟨156, true, (103991/500000)⟩⟩, ⟨.polynomial 31, [5, 56, 111, 22, 28, 104, 87], ⟨369, true, (84539/500000)⟩⟩, ⟨.polynomial 32, [122, 21, 27, 119, 18, 70, 93], ⟨246, true, (19159/100000)⟩⟩, ⟨.polynomial 33, [123, 102, 39, 115, 19, 105, 86], ⟨47, true, (25657/200000)⟩⟩, ⟨.polynomial 123, [65, 48, 64, 115, 32, 72, 88], ⟨356, true, (272601/1000000)⟩⟩]
def state85 : List Endpoint := [⟨356, true, (272601/1000000)⟩, ⟨47, true, (25657/200000)⟩, ⟨246, true, (19159/100000)⟩, ⟨369, true, (84539/500000)⟩, ⟨156, true, (103991/500000)⟩, ⟨146, true, (23511/100000)⟩, ⟨36, true, (44097/250000)⟩, ⟨257, true, (268753/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 104, [119, 16, 27, 109, 33, 102, 44], ⟨389, true, (49857/200000)⟩⟩, ⟨.polynomial 111, [118, 65, 29, 107, 33, 103, 89], ⟨479, true, (152807/1000000)⟩⟩, ⟨.polynomial 35, [27, 54, 43, 110, 17, 6, 102], ⟨168, true, (153597/1000000)⟩⟩, ⟨.polynomial 120, [34, 104, 106, 15, 118, 105, 90], ⟨178, true, (17223/125000)⟩⟩, ⟨.polynomial 39, [72, 105, 29, 39, 19, 20, 100], ⟨379, true, (111173/500000)⟩⟩, ⟨.polynomial 124, [126, 106, 58, 69, 59, 60, 100], ⟨567, true, (36191/200000)⟩⟩, ⟨.polynomial 40, [72, 107, 117, 33, 123, 5, 88], ⟨237, true, (8771/40000)⟩⟩, ⟨.polynomial 117, [13, 128, 7], ⟨35, true, (541989/1000000)⟩⟩]
def state86 : List Endpoint := [⟨35, true, (541989/1000000)⟩, ⟨237, true, (8771/40000)⟩, ⟨567, true, (36191/200000)⟩, ⟨379, true, (111173/500000)⟩, ⟨178, true, (17223/125000)⟩, ⟨168, true, (153597/1000000)⟩, ⟨479, true, (152807/1000000)⟩, ⟨389, true, (49857/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨35, true, (541989/1000000)⟩, ⟨237, true, (8771/40000)⟩, ⟨567, true, (36191/200000)⟩, ⟨379, true, (111173/500000)⟩, ⟨178, true, (17223/125000)⟩, ⟨168, true, (153597/1000000)⟩, ⟨479, true, (152807/1000000)⟩, ⟨389, true, (49857/200000)⟩, ⟨47, true, (25657/200000)⟩, ⟨246, true, (19159/100000)⟩, ⟨369, true, (84539/500000)⟩, ⟨156, true, (103991/500000)⟩, ⟨146, true, (23511/100000)⟩, ⟨36, true, (44097/250000)⟩, ⟨257, true, (268753/1000000)⟩, ⟨189, true, (233843/1000000)⟩, ⟨149, true, (30257/250000)⟩, ⟨378, true, (94443/1000000)⟩, ⟨278, true, (41969/200000)⟩, ⟨78, true, (4769/20000)⟩, ⟨38, true, (61941/500000)⟩, ⟨579, true, (189191/1000000)⟩, ⟨69, true, (117323/1000000)⟩, ⟨59, true, (84537/500000)⟩, ⟨68, true, (190171/1000000)⟩, ⟨24, true, (20011/100000)⟩, ⟨28, true, (119141/1000000)⟩, ⟨346, true, (391201/1000000)⟩, ⟨289, true, (75581/125000)⟩, ⟨279, true, (229039/500000)⟩, ⟨259, true, (46137/125000)⟩, ⟨17, true, (388171/1000000)⟩, ⟨58, true, (369871/500000)⟩, ⟨57, false, (106341/200000)⟩, ⟨27, true, (151087/1000000)⟩, ⟨569, true, (22887/125000)⟩, ⟨126, true, (56541/500000)⟩, ⟨16, true, (4301/31250)⟩, ⟨67, true, (106823/1000000)⟩, ⟨57, true, (76389/200000)⟩, ⟨689, true, (14363/50000)⟩, ⟨469, true, (240001/1000000)⟩, ⟨45, true, (98789/250000)⟩, ⟨456, true, (52289/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 44, 49, 54, 56, 57, 59, 60, 61, 62, 63, 70, 75, 81, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 41, [13, 22, 10], ⟨39, true, (462789/1000000)⟩⟩, ⟨.polynomial 43, [90, 38, 13], ⟨14, true, (232871/500000)⟩⟩, ⟨.polynomial 105, [91, 24, 43], ⟨49, true, (112581/250000)⟩⟩, ⟨.polynomial 46, [27, 25, 43], ⟨89, true, (297377/500000)⟩⟩, ⟨.polynomial 47, [5, 88, 82], ⟨234, true, (16211/40000)⟩⟩, ⟨.polynomial 94, [88, 41, 16], ⟨125, true, (25879/62500)⟩⟩, ⟨.polynomial 52, [20, 24, 75], ⟨258, true, (285799/500000)⟩⟩, ⟨.polynomial 53, [85, 10, 13], ⟨349, true, (468153/1000000)⟩⟩]
def state87 : List Endpoint := [⟨349, true, (468153/1000000)⟩, ⟨258, true, (285799/500000)⟩, ⟨125, true, (25879/62500)⟩, ⟨234, true, (16211/40000)⟩, ⟨89, true, (297377/500000)⟩, ⟨49, true, (112581/250000)⟩, ⟨14, true, (232871/500000)⟩, ⟨39, true, (462789/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 121, [84, 25, 77], ⟨358, true, (280443/1000000)⟩⟩, ⟨.polynomial 55, [78, 30, 77], ⟨589, true, (375191/1000000)⟩⟩, ⟨.polynomial 95, [41, 43], ⟨15, true, (93209/500000)⟩⟩, ⟨.polynomial 60, [6], ⟨123, true, (16211/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [78, 87, 49, 25, 9, 4, 28], ⟨469, true, (241691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 88, 50, 26, 32, 30, 17], ⟨678, true, (126821/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [79, 26, 51, 103, 107, 9, 2], ⟨236, true, (189081/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [79, 2, 37, 104, 49, 99, 44], ⟨267, true, (157257/1000000)⟩⟩]
def state88 : List Endpoint := [⟨267, true, (157257/1000000)⟩, ⟨236, true, (189081/1000000)⟩, ⟨678, true, (126821/1000000)⟩, ⟨469, true, (241691/1000000)⟩, ⟨123, true, (16211/40000)⟩, ⟨15, true, (93209/500000)⟩, ⟨589, true, (375191/1000000)⟩, ⟨358, true, (280443/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [49, 18, 54, 104, 48, 35], ⟨68, true, (95163/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [50, 19, 55, 105, 43, 10, 35], ⟨268, true, (225907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 87, 37, 57, 105, 88, 33], ⟨179, true, (154493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [80, 97, 103, 20, 13, 96, 65], ⟨157, true, (233759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 95, 56, 5, 49, 23, 1], ⟨679, true, (41951/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 96, 57, 6, 49, 28, 36], ⟨689, true, (57921/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [79, 93, 40, 106, 114, 64, 54], ⟨57, true, (191243/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [80, 94, 41, 107, 113, 112, 6], ⟨67, true, (106933/1000000)⟩⟩]
def state89 : List Endpoint := [⟨67, true, (106933/1000000)⟩, ⟨57, true, (191243/500000)⟩, ⟨689, true, (57921/200000)⟩, ⟨679, true, (41951/200000)⟩, ⟨157, true, (233759/1000000)⟩, ⟨179, true, (154493/1000000)⟩, ⟨268, true, (225907/1000000)⟩, ⟨68, true, (95163/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 11, 105, 33, 115, 22, 111], ⟨16, true, (27551/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [81, 12, 106, 34, 110, 107], ⟨126, true, (22671/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [80, 61, 107, 109, 112, 17, 33], ⟨368, true, (75453/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [81, 62, 108, 110, 111, 101, 33], ⟨467, true, (4123/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [81, 33, 10, 2, 58, 98, 18], ⟨569, true, (91851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [80, 103, 105, 107, 122, 54, 121], ⟨27, true, (151221/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [79, 98, 36, 101, 57, 3, 40], ⟨367, true, (9799/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 99, 52, 100, 31, 51, 30], ⟨37, true, (51863/200000)⟩⟩]
def state90 : List Endpoint := [⟨37, true, (51863/200000)⟩, ⟨367, true, (9799/50000)⟩, ⟨27, true, (151221/1000000)⟩, ⟨569, true, (91851/500000)⟩, ⟨467, true, (4123/40000)⟩, ⟨368, true, (75453/500000)⟩, ⟨126, true, (22671/200000)⟩, ⟨16, true, (27551/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨37, true, (51863/200000)⟩, ⟨367, true, (9799/50000)⟩, ⟨27, true, (151221/1000000)⟩, ⟨569, true, (91851/500000)⟩, ⟨467, true, (4123/40000)⟩, ⟨126, true, (22671/200000)⟩, ⟨16, true, (27551/200000)⟩, ⟨67, true, (106933/1000000)⟩, ⟨57, true, (191243/500000)⟩, ⟨689, true, (57921/200000)⟩, ⟨679, true, (41951/200000)⟩, ⟨157, true, (233759/1000000)⟩, ⟨268, true, (225907/1000000)⟩, ⟨68, true, (95163/500000)⟩, ⟨267, true, (157257/1000000)⟩, ⟨236, true, (189081/1000000)⟩, ⟨678, true, (126821/1000000)⟩, ⟨469, true, (241691/1000000)⟩, ⟨15, true, (93209/500000)⟩, ⟨589, true, (375191/1000000)⟩, ⟨358, true, (280443/1000000)⟩, ⟨349, true, (468153/1000000)⟩, ⟨258, true, (285799/500000)⟩, ⟨234, true, (16211/40000)⟩, ⟨89, true, (297377/500000)⟩, ⟨35, true, (541989/1000000)⟩, ⟨237, true, (8771/40000)⟩, ⟨567, true, (36191/200000)⟩, ⟨178, true, (17223/125000)⟩, ⟨168, true, (153597/1000000)⟩, ⟨389, true, (49857/200000)⟩, ⟨47, true, (25657/200000)⟩, ⟨246, true, (19159/100000)⟩, ⟨369, true, (84539/500000)⟩, ⟨156, true, (103991/500000)⟩, ⟨257, true, (268753/1000000)⟩, ⟨38, true, (61941/500000)⟩, ⟨579, true, (189191/1000000)⟩, ⟨69, true, (117323/1000000)⟩, ⟨59, true, (84537/500000)⟩, ⟨289, true, (75581/125000)⟩, ⟨259, true, (46137/125000)⟩, ⟨58, true, (369871/500000)⟩, ⟨45, true, (98789/250000)⟩, ⟨456, true, (52289/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 46, 52, 53, 54, 55, 60, 62, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [48, 68, 37, 69, 63, 39], ⟨57, false, (531533/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [49, 69, 38, 70, 43, 25], ⟨78, true, (59687/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [50, 70, 39, 71, 57, 43], ⟨257, false, (14491/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [51, 71, 40, 72, 25, 43], ⟨278, true, (52609/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, false⟩, [52, 72, 41, 73, 24, 34], ⟨378, true, (94771/1000000)⟩⟩, ⟨.polynomial 63, [12, 21], ⟨58, true, (185151/250000)⟩⟩, ⟨.polynomial 64, [6, 37, 84], ⟨34, true, (2403/5000)⟩⟩, ⟨.polynomial 107, [6, 95, 14], ⟨567, false, (829/2500)⟩⟩]
def state91 : List Endpoint := [⟨567, false, (829/2500)⟩, ⟨34, true, (2403/5000)⟩, ⟨58, true, (185151/250000)⟩, ⟨378, true, (94771/1000000)⟩, ⟨278, true, (52609/250000)⟩, ⟨257, false, (14491/31250)⟩, ⟨78, true, (59687/250000)⟩, ⟨57, false, (531533/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 96, [71, 16, 77], ⟨78, false, (49913/125000)⟩⟩, ⟨.polynomial 67, [16, 47, 19], ⟨79, true, (434011/1000000)⟩⟩, ⟨.polynomial 68, [23, 48, 19], ⟨89, true, (298627/500000)⟩⟩, ⟨.polynomial 71, [26, 92, 44], ⟨239, true, (451159/1000000)⟩⟩, ⟨.polynomial 72, [44, 93, 29], ⟨249, true, (526281/1000000)⟩⟩, ⟨.polynomial 97, [96, 18, 47], ⟨125, true, (414337/1000000)⟩⟩, ⟨.polynomial 112, [49, 10, 83], ⟨258, true, (572189/1000000)⟩⟩, ⟨.polynomial 73, [98, 96, 18], ⟨259, true, (184851/500000)⟩⟩]
def state92 : List Endpoint := [⟨259, true, (184851/500000)⟩, ⟨258, true, (572189/1000000)⟩, ⟨125, true, (414337/1000000)⟩, ⟨249, true, (526281/1000000)⟩, ⟨239, true, (451159/1000000)⟩, ⟨89, true, (298627/500000)⟩, ⟨79, true, (434011/1000000)⟩, ⟨78, false, (49913/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 74, [30, 97, 26], ⟨279, true, (115003/250000)⟩⟩, ⟨.polynomial 75, [29, 98, 26], ⟨289, true, (9508/15625)⟩⟩, ⟨.polynomial 76, [96, 19, 22], ⟨346, true, (78411/200000)⟩⟩, ⟨.polynomial 122, [95, 14, 88], ⟨358, true, (280771/1000000)⟩⟩, ⟨.polynomial 77, [24, 91, 36], ⟨468, true, (20181/62500)⟩⟩, ⟨.polynomial 78, [32, 90, 49], ⟨158, true, (464543/1000000)⟩⟩, ⟨.polynomial 113, [49, 91, 38], ⟨568, true, (50097/125000)⟩⟩, ⟨.polynomial 1, [116, 17, 115, 59, 90], ⟨28, true, (119333/1000000)⟩⟩]
def state93 : List Endpoint := [⟨28, true, (119333/1000000)⟩, ⟨568, true, (50097/125000)⟩, ⟨158, true, (464543/1000000)⟩, ⟨468, true, (20181/62500)⟩, ⟨358, true, (280771/1000000)⟩, ⟨346, true, (78411/200000)⟩, ⟨289, true, (9508/15625)⟩, ⟨279, true, (115003/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 82, [112, 22, 18, 31, 23], ⟨68, true, (95383/500000)⟩⟩, ⟨.polynomial 83, [43, 44, 19, 95, 74], ⟨59, true, (169709/1000000)⟩⟩, ⟨.polynomial 109, [114, 36, 33, 29, 18], ⟨69, true, (118067/1000000)⟩⟩, ⟨.polynomial 100, [35, 95, 17, 96, 18], ⟨579, true, (95083/500000)⟩⟩, ⟨.polynomial 13, [4, 8, 22, 114, 83], ⟨38, true, (124113/1000000)⟩⟩, ⟨.polynomial 14, [23, 97, 18, 98, 77], ⟨78, true, (239349/1000000)⟩⟩, ⟨.polynomial 15, [116, 49, 12, 10, 85], ⟨389, true, (249417/1000000)⟩⟩, ⟨.polynomial 118, [16, 99, 13, 100, 79], ⟨278, true, (211233/1000000)⟩⟩]
def state94 : List Endpoint := [⟨278, true, (211233/1000000)⟩, ⟨389, true, (249417/1000000)⟩, ⟨78, true, (239349/1000000)⟩, ⟨38, true, (124113/1000000)⟩, ⟨579, true, (95083/500000)⟩, ⟨69, true, (118067/1000000)⟩, ⟨59, true, (169709/1000000)⟩, ⟨68, true, (95383/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨278, true, (211233/1000000)⟩, ⟨389, true, (249417/1000000)⟩, ⟨78, true, (239349/1000000)⟩, ⟨38, true, (124113/1000000)⟩, ⟨579, true, (95083/500000)⟩, ⟨69, true, (118067/1000000)⟩, ⟨59, true, (169709/1000000)⟩, ⟨68, true, (95383/500000)⟩, ⟨28, true, (119333/1000000)⟩, ⟨568, true, (50097/125000)⟩, ⟨158, true, (464543/1000000)⟩, ⟨468, true, (20181/62500)⟩, ⟨358, true, (280771/1000000)⟩, ⟨346, true, (78411/200000)⟩, ⟨289, true, (9508/15625)⟩, ⟨279, true, (115003/250000)⟩, ⟨259, true, (184851/500000)⟩, ⟨258, true, (572189/1000000)⟩, ⟨125, true, (414337/1000000)⟩, ⟨249, true, (526281/1000000)⟩, ⟨239, true, (451159/1000000)⟩, ⟨79, true, (434011/1000000)⟩, ⟨34, true, (2403/5000)⟩, ⟨58, true, (185151/250000)⟩, ⟨257, false, (14491/31250)⟩, ⟨57, false, (531533/1000000)⟩, ⟨27, true, (151221/1000000)⟩, ⟨569, true, (91851/500000)⟩, ⟨126, true, (22671/200000)⟩, ⟨16, true, (27551/200000)⟩, ⟨67, true, (106933/1000000)⟩, ⟨57, true, (191243/500000)⟩, ⟨689, true, (57921/200000)⟩, ⟨236, true, (189081/1000000)⟩, ⟨469, true, (241691/1000000)⟩, ⟨589, true, (375191/1000000)⟩, ⟨349, true, (468153/1000000)⟩, ⟨234, true, (16211/40000)⟩, ⟨35, true, (541989/1000000)⟩, ⟨237, true, (8771/40000)⟩, ⟨168, true, (153597/1000000)⟩, ⟨45, true, (98789/250000)⟩, ⟨456, true, (52289/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨145, true, (13659/100000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨349, false, (32807218307/50000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨49, false, (149372060809/200000000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 29, 31, 34, 35, 37, 38, 39, 40, 41, 47, 49, 51, 53, 55, 57, 58, 61, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 119, [12, 65, 1, 66, 46], ⟨378, true, (94853/1000000)⟩⟩, ⟨.polynomial 116, [21, 36, 17, 2, 50], ⟨359, true, (153441/500000)⟩⟩, ⟨.polynomial 84, [21, 69, 81, 71, 53], ⟨149, true, (24299/200000)⟩⟩, ⟨.polynomial 16, [82, 38, 17, 70, 54], ⟨189, true, (234981/1000000)⟩⟩, ⟨.polynomial 22, [81, 19, 73, 43, 2, 85, 52], ⟨257, true, (135089/500000)⟩⟩, ⟨.polynomial 87, [27, 83, 18, 49, 91, 25, 58], ⟨36, true, (17689/100000)⟩⟩, ⟨.polynomial 24, [82, 84, 78, 25, 19, 85, 62], ⟨146, true, (117841/500000)⟩⟩, ⟨.polynomial 88, [47, 23, 16, 86, 17, 85, 56], ⟨156, true, (209027/1000000)⟩⟩]
def state95 : List Endpoint := [⟨156, true, (209027/1000000)⟩, ⟨146, true, (117841/500000)⟩, ⟨36, true, (17689/100000)⟩, ⟨257, true, (135089/500000)⟩, ⟨189, true, (234981/1000000)⟩, ⟨149, true, (24299/200000)⟩, ⟨359, true, (153441/500000)⟩, ⟨378, true, (94853/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 31, [5, 41, 87, 21, 27, 80, 63], ⟨369, true, (84877/500000)⟩⟩, ⟨.polynomial 32, [98, 20, 26, 95, 17, 51, 69], ⟨246, true, (24043/125000)⟩⟩, ⟨.polynomial 33, [99, 78, 33, 91, 18, 81, 62], ⟨47, true, (32101/250000)⟩⟩, ⟨.polynomial 123, [48, 38, 47, 91, 31, 53, 64], ⟨356, true, (3427/12500)⟩⟩, ⟨.polynomial 104, [95, 16, 26, 85, 32, 78, 36], ⟨389, true, (250661/1000000)⟩⟩, ⟨.polynomial 111, [94, 48, 28, 83, 32, 79, 65], ⟨479, true, (76747/500000)⟩⟩, ⟨.polynomial 35, [26, 43, 37, 86, 17, 6, 78], ⟨168, true, (154009/1000000)⟩⟩, ⟨.polynomial 120, [33, 80, 82, 15, 94, 81, 66], ⟨178, true, (69111/500000)⟩⟩]
def state96 : List Endpoint := [⟨178, true, (69111/500000)⟩, ⟨168, true, (154009/1000000)⟩, ⟨479, true, (76747/500000)⟩, ⟨389, true, (250661/1000000)⟩, ⟨356, true, (3427/12500)⟩, ⟨47, true, (32101/250000)⟩, ⟨246, true, (24043/125000)⟩, ⟨369, true, (84877/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 39, [54, 81, 28, 37, 19, 20, 76], ⟨379, true, (223899/1000000)⟩⟩, ⟨.polynomial 124, [102, 82, 47, 52, 48, 49, 76], ⟨567, true, (91187/500000)⟩⟩, ⟨.polynomial 40, [55, 83, 93, 32, 99, 5, 65], ⟨237, true, (22051/100000)⟩⟩, ⟨.polynomial 117, [13, 104, 7], ⟨35, true, (10881/20000)⟩⟩, ⟨.polynomial 41, [14, 25, 11], ⟨39, true, (464711/1000000)⟩⟩, ⟨.polynomial 43, [107, 50, 14], ⟨14, true, (466437/1000000)⟩⟩, ⟨.polynomial 105, [108, 27, 56], ⟨49, true, (226379/500000)⟩⟩, ⟨.polynomial 46, [30, 28, 55], ⟨89, true, (299219/500000)⟩⟩]
def state97 : List Endpoint := [⟨89, true, (299219/500000)⟩, ⟨49, true, (226379/500000)⟩, ⟨14, true, (466437/1000000)⟩, ⟨39, true, (464711/1000000)⟩, ⟨35, true, (10881/20000)⟩, ⟨237, true, (22051/100000)⟩, ⟨567, true, (91187/500000)⟩, ⟨379, true, (223899/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 47, [5, 105, 99], ⟨234, true, (40651/100000)⟩⟩, ⟨.polynomial 94, [105, 53, 17], ⟨125, true, (207691/500000)⟩⟩, ⟨.polynomial 52, [21, 26, 92], ⟨258, true, (574411/1000000)⟩⟩, ⟨.polynomial 53, [102, 10, 13], ⟨349, true, (470393/1000000)⟩⟩, ⟨.polynomial 121, [101, 27, 94], ⟨358, true, (280853/1000000)⟩⟩, ⟨.polynomial 55, [95, 33, 94], ⟨589, true, (188083/500000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (40651/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [94, 103, 60, 25, 8, 3, 28], ⟨469, true, (242881/1000000)⟩⟩]
def state98 : List Endpoint := [⟨469, true, (242881/1000000)⟩, ⟨123, true, (40651/100000)⟩, ⟨589, true, (188083/500000)⟩, ⟨358, true, (280853/1000000)⟩, ⟨349, true, (470393/1000000)⟩, ⟨258, true, (574411/1000000)⟩, ⟨125, true, (207691/500000)⟩, ⟨234, true, (40651/100000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [95, 104, 61, 26, 34, 31, 16], ⟨678, true, (63671/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [95, 26, 62, 119, 123, 8, 2], ⟨236, true, (23689/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [95, 2, 39, 120, 60, 115, 49], ⟨267, true, (78817/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [60, 17, 65, 120, 58, 37], ⟨68, true, (190871/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [61, 18, 66, 121, 44, 9, 36], ⟨268, true, (56741/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [97, 103, 39, 68, 121, 104, 33], ⟨179, true, (77539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [96, 113, 119, 19, 12, 112, 83], ⟨157, true, (233949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [96, 111, 67, 5, 54, 22, 1], ⟨679, true, (210731/1000000)⟩⟩]
def state99 : List Endpoint := [⟨679, true, (210731/1000000)⟩, ⟨157, true, (233949/1000000)⟩, ⟨179, true, (77539/500000)⟩, ⟨268, true, (56741/250000)⟩, ⟨68, true, (190871/1000000)⟩, ⟨267, true, (78817/500000)⟩, ⟨236, true, (23689/125000)⟩, ⟨678, true, (63671/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨679, true, (210731/1000000)⟩, ⟨157, true, (233949/1000000)⟩, ⟨268, true, (56741/250000)⟩, ⟨68, true, (190871/1000000)⟩, ⟨267, true, (78817/500000)⟩, ⟨236, true, (23689/125000)⟩, ⟨678, true, (63671/500000)⟩, ⟨469, true, (242881/1000000)⟩, ⟨589, true, (188083/500000)⟩, ⟨358, true, (280853/1000000)⟩, ⟨258, true, (574411/1000000)⟩, ⟨234, true, (40651/100000)⟩, ⟨89, true, (299219/500000)⟩, ⟨14, true, (466437/1000000)⟩, ⟨39, true, (464711/1000000)⟩, ⟨35, true, (10881/20000)⟩, ⟨567, true, (91187/500000)⟩, ⟨178, true, (69111/500000)⟩, ⟨168, true, (154009/1000000)⟩, ⟨479, true, (76747/500000)⟩, ⟨389, true, (250661/1000000)⟩, ⟨47, true, (32101/250000)⟩, ⟨246, true, (24043/125000)⟩, ⟨369, true, (84877/500000)⟩, ⟨257, true, (135089/500000)⟩, ⟨189, true, (234981/1000000)⟩, ⟨278, true, (211233/1000000)⟩, ⟨38, true, (124113/1000000)⟩, ⟨579, true, (95083/500000)⟩, ⟨69, true, (118067/1000000)⟩, ⟨59, true, (169709/1000000)⟩, ⟨346, true, (78411/200000)⟩, ⟨289, true, (9508/15625)⟩, ⟨259, true, (184851/500000)⟩, ⟨58, true, (185151/250000)⟩, ⟨569, true, (91851/500000)⟩, ⟨126, true, (22671/200000)⟩, ⟨45, true, (98789/250000)⟩, ⟨456, true, (52289/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨259, false, (1104081/2000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨14, false, (37479/50000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 35, 36, 40, 43, 44, 45, 46, 53, 54, 56, 63, 67, 68, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [50, 61, 36, 5, 32, 20, 25], ⟨689, true, (291181/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [49, 59, 27, 70, 78, 38, 35], ⟨57, true, (191429/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [50, 60, 28, 71, 77, 76, 5], ⟨67, true, (107011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 10, 69, 25, 79, 16, 75], ⟨16, true, (68919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 11, 70, 26, 74, 71], ⟨126, true, (22709/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [50, 40, 71, 73, 76, 14, 25], ⟨368, true, (151207/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [51, 41, 72, 74, 75, 66, 25], ⟨467, true, (103191/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [51, 25, 9, 2, 40, 64, 15], ⟨569, true, (36831/200000)⟩⟩]
def state100 : List Endpoint := [⟨569, true, (36831/200000)⟩, ⟨467, true, (103191/1000000)⟩, ⟨368, true, (151207/1000000)⟩, ⟨126, true, (22709/200000)⟩, ⟨16, true, (68919/500000)⟩, ⟨67, true, (107011/1000000)⟩, ⟨57, true, (191429/500000)⟩, ⟨689, true, (291181/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 63, 27, 66, 39, 2, 31], ⟨367, true, (196443/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 64, 37, 65, 24, 36, 23], ⟨37, true, (16261/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [51, 65, 38, 66, 62, 40], ⟨57, false, (26571/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [52, 66, 39, 67, 45, 23], ⟨78, true, (239561/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [53, 67, 40, 68, 58, 45], ⟨257, false, (115901/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [54, 68, 41, 69, 23, 45], ⟨278, true, (211631/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, false⟩, [55, 69, 42, 70, 23, 34], ⟨378, true, (9509/100000)⟩⟩, ⟨.polynomial 63, [12, 21], ⟨58, true, (741203/1000000)⟩⟩]
def state101 : List Endpoint := [⟨58, true, (741203/1000000)⟩, ⟨378, true, (9509/100000)⟩, ⟨278, true, (211631/1000000)⟩, ⟨257, false, (115901/250000)⟩, ⟨78, true, (239561/1000000)⟩, ⟨57, false, (26571/50000)⟩, ⟨37, true, (16261/62500)⟩, ⟨367, true, (196443/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 64, [6, 37, 79], ⟨34, true, (24079/50000)⟩⟩, ⟨.polynomial 107, [6, 90, 14], ⟨567, false, (331409/1000000)⟩⟩, ⟨.polynomial 96, [70, 16, 74], ⟨78, false, (99733/250000)⟩⟩, ⟨.polynomial 67, [16, 48, 19], ⟨79, true, (435809/1000000)⟩⟩, ⟨.polynomial 68, [23, 49, 19], ⟨89, true, (600119/1000000)⟩⟩, ⟨.polynomial 71, [26, 87, 44], ⟨239, true, (226133/500000)⟩⟩, ⟨.polynomial 72, [44, 88, 29], ⟨249, true, (21129/40000)⟩⟩, ⟨.polynomial 112, [47, 9, 79], ⟨258, true, (574809/1000000)⟩⟩]
def state102 : List Endpoint := [⟨258, true, (574809/1000000)⟩, ⟨249, true, (21129/40000)⟩, ⟨239, true, (226133/500000)⟩, ⟨89, true, (600119/1000000)⟩, ⟨79, true, (435809/1000000)⟩, ⟨78, false, (99733/250000)⟩, ⟨567, false, (331409/1000000)⟩, ⟨34, true, (24079/50000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨258, true, (574809/1000000)⟩, ⟨249, true, (21129/40000)⟩, ⟨239, true, (226133/500000)⟩, ⟨89, true, (600119/1000000)⟩, ⟨79, true, (435809/1000000)⟩, ⟨78, false, (99733/250000)⟩, ⟨567, false, (331409/1000000)⟩, ⟨34, true, (24079/50000)⟩, ⟨58, true, (741203/1000000)⟩, ⟨378, true, (9509/100000)⟩, ⟨257, false, (115901/250000)⟩, ⟨78, true, (239561/1000000)⟩, ⟨57, false, (26571/50000)⟩, ⟨367, true, (196443/1000000)⟩, ⟨569, true, (36831/200000)⟩, ⟨467, true, (103191/1000000)⟩, ⟨16, true, (68919/500000)⟩, ⟨67, true, (107011/1000000)⟩, ⟨57, true, (191429/500000)⟩, ⟨689, true, (291181/1000000)⟩, ⟨679, true, (210731/1000000)⟩, ⟨157, true, (233949/1000000)⟩, ⟨268, true, (56741/250000)⟩, ⟨267, true, (78817/500000)⟩, ⟨678, true, (63671/500000)⟩, ⟨469, true, (242881/1000000)⟩, ⟨589, true, (188083/500000)⟩, ⟨234, true, (40651/100000)⟩, ⟨567, true, (91187/500000)⟩, ⟨178, true, (69111/500000)⟩, ⟨168, true, (154009/1000000)⟩, ⟨389, true, (250661/1000000)⟩, ⟨38, true, (124113/1000000)⟩, ⟨456, true, (52289/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (128443/1000000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨289, false, (170410728163/200000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨249, false, (387274406127/500000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨58, false, (87479/100000)⟩, ⟨14, false, (37479/50000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (389817231731/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 40, 41, 42, 44, 51, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 73, [60, 58, 14], ⟨259, true, (74031/200000)⟩⟩, ⟨.polynomial 74, [24, 59, 21], ⟨279, true, (92273/200000)⟩⟩, ⟨.polynomial 75, [24, 60, 21], ⟨289, true, (122229/200000)⟩⟩, ⟨.polynomial 76, [58, 16, 18], ⟨346, true, (196317/500000)⟩⟩, ⟨.polynomial 122, [58, 13, 52], ⟨358, true, (28109/100000)⟩⟩, ⟨.polynomial 77, [20, 55, 29], ⟨468, true, (323533/1000000)⟩⟩, ⟨.polynomial 78, [27, 54, 35], ⟨158, true, (465171/1000000)⟩⟩, ⟨.polynomial 113, [35, 55, 31], ⟨568, true, (100679/250000)⟩⟩]
def state103 : List Endpoint := [⟨568, true, (100679/250000)⟩, ⟨158, true, (465171/1000000)⟩, ⟨468, true, (323533/1000000)⟩, ⟨358, true, (28109/100000)⟩, ⟨346, true, (196317/500000)⟩, ⟨289, true, (122229/200000)⟩, ⟨279, true, (92273/200000)⟩, ⟨259, true, (74031/200000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 1, [76, 16, 75, 40, 54], ⟨28, true, (7467/62500)⟩⟩, ⟨.polynomial 82, [72, 20, 17, 26, 21], ⟨68, true, (95589/500000)⟩⟩, ⟨.polynomial 109, [73, 30, 27, 24, 16], ⟨69, true, (59299/500000)⟩⟩, ⟨.polynomial 100, [29, 58, 15, 59, 16], ⟨579, true, (190849/1000000)⟩⟩, ⟨.polynomial 13, [3, 7, 20, 74, 51], ⟨38, true, (62137/500000)⟩⟩, ⟨.polynomial 14, [21, 60, 16, 61, 49], ⟨78, true, (239969/1000000)⟩⟩, ⟨.polynomial 118, [14, 61, 11, 62, 50], ⟨278, true, (212173/1000000)⟩⟩, ⟨.polynomial 119, [10, 62, 46, 63, 51], ⟨378, true, (95133/1000000)⟩⟩]
def state104 : List Endpoint := [⟨378, true, (95133/1000000)⟩, ⟨278, true, (212173/1000000)⟩, ⟨78, true, (239969/1000000)⟩, ⟨38, true, (62137/500000)⟩, ⟨579, true, (190849/1000000)⟩, ⟨69, true, (59299/500000)⟩, ⟨68, true, (95589/500000)⟩, ⟨28, true, (7467/62500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 87, [23, 74, 12, 51, 80, 18, 56], ⟨36, true, (177237/1000000)⟩⟩, ⟨.polynomial 24, [73, 75, 70, 18, 13, 76, 59], ⟨146, true, (236077/1000000)⟩⟩, ⟨.polynomial 88, [48, 17, 10, 77, 11, 76, 56], ⟨156, true, (1049/5000)⟩⟩, ⟨.polynomial 32, [86, 13, 19, 83, 10, 52, 63], ⟨246, true, (192859/1000000)⟩⟩, ⟨.polynomial 33, [87, 70, 28, 81, 11, 72, 59], ⟨47, true, (128487/1000000)⟩⟩, ⟨.polynomial 104, [83, 9, 18, 75, 23, 69, 31], ⟨389, true, (251607/1000000)⟩⟩, ⟨.polynomial 111, [83, 48, 20, 73, 23, 70, 61], ⟨479, true, (6159/40000)⟩⟩, ⟨.polynomial 35, [18, 39, 31, 76, 10, 4, 69], ⟨168, true, (154301/1000000)⟩⟩]
def state105 : List Endpoint := [⟨168, true, (154301/1000000)⟩, ⟨479, true, (6159/40000)⟩, ⟨389, true, (251607/1000000)⟩, ⟨47, true, (128487/1000000)⟩, ⟨246, true, (192859/1000000)⟩, ⟨156, true, (1049/5000)⟩, ⟨146, true, (236077/1000000)⟩, ⟨36, true, (177237/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨168, true, (154301/1000000)⟩, ⟨479, true, (6159/40000)⟩, ⟨389, true, (251607/1000000)⟩, ⟨47, true, (128487/1000000)⟩, ⟨246, true, (192859/1000000)⟩, ⟨146, true, (236077/1000000)⟩, ⟨36, true, (177237/1000000)⟩, ⟨378, true, (95133/1000000)⟩, ⟨278, true, (212173/1000000)⟩, ⟨78, true, (239969/1000000)⟩, ⟨579, true, (190849/1000000)⟩, ⟨69, true, (59299/500000)⟩, ⟨68, true, (95589/500000)⟩, ⟨289, true, (122229/200000)⟩, ⟨259, true, (74031/200000)⟩, ⟨58, true, (741203/1000000)⟩, ⟨57, false, (26571/50000)⟩, ⟨16, true, (68919/500000)⟩, ⟨67, true, (107011/1000000)⟩, ⟨57, true, (191429/500000)⟩, ⟨689, true, (291181/1000000)⟩, ⟨469, true, (242881/1000000)⟩, ⟨589, true, (188083/500000)⟩, ⟨234, true, (40651/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (103965668823/200000000000)⟩, ⟨489, false, (533279470791/1000000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨14, false, (37479/50000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 21, 23, 32, 36, 40, 41, 42, 43, 49, 50, 51, 58, 60, 61, 65, 67, 69, 71, 72, 73, 74, 77, 78, 79, 81, 82, 85, 86, 87, 88, 89, 90, 92] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 124, [41, 30, 18, 22, 19, 20, 28], ⟨567, true, (183339/1000000)⟩⟩, ⟨.polynomial 40, [24, 31, 37, 14, 40, 3, 27], ⟨237, true, (221349/1000000)⟩⟩, ⟨.polynomial 125, [8, 19, 36], ⟨13, true, (16323/40000)⟩⟩, ⟨.polynomial 44, [6, 12, 36], ⟨48, true, (28841/62500)⟩⟩, ⟨.polynomial 126, [21, 16, 4], ⟨18, true, (483317/1000000)⟩⟩, ⟨.polynomial 46, [17, 16, 25], ⟨89, true, (600957/1000000)⟩⟩, ⟨.polynomial 47, [4, 45, 42], ⟨234, true, (407349/1000000)⟩⟩, ⟨.polynomial 49, [11, 45, 28], ⟨249, true, (26437/50000)⟩⟩]
def state106 : List Endpoint := [⟨249, true, (26437/50000)⟩, ⟨234, true, (407349/1000000)⟩, ⟨89, true, (600957/1000000)⟩, ⟨18, true, (483317/1000000)⟩, ⟨48, true, (28841/62500)⟩, ⟨13, true, (16323/40000)⟩, ⟨237, true, (221349/1000000)⟩, ⟨567, true, (183339/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 50, [47, 16, 41], ⟨248, true, (398173/1000000)⟩⟩, ⟨.polynomial 121, [44, 16, 40], ⟨358, true, (281133/1000000)⟩⟩, ⟨.polynomial 127, [43, 11, 40], ⟨489, true, (13599/40000)⟩⟩, ⟨.polynomial 55, [42, 21, 41], ⟨589, true, (376849/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨123, true, (407349/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [42, 18, 30, 55, 58, 6, 0], ⟨236, true, (37961/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [30, 13, 32, 55, 29, 23], ⟨68, true, (191249/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [42, 48, 23, 54, 58, 57, 0], ⟨67, true, (53533/500000)⟩⟩]
def state107 : List Endpoint := [⟨67, true, (53533/500000)⟩, ⟨68, true, (191249/1000000)⟩, ⟨236, true, (37961/200000)⟩, ⟨123, true, (407349/1000000)⟩, ⟨589, true, (376849/1000000)⟩, ⟨489, true, (13599/40000)⟩, ⟨358, true, (281133/1000000)⟩, ⟨248, true, (398173/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [41, 46, 26, 47, 31, 10], ⟨78, true, (240119/1000000)⟩⟩]
def state108 : List Endpoint := [⟨78, true, (240119/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-16323/40000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-28841/62500),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-741203/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-600957/1000000),[])]
def factor4 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-483317/1000000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-407349/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-26437/50000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-74031/200000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-281133/1000000),[])]
def factor9 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor11 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-376849/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-37961/200000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-191249/1000000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-221349/1000000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-190849/1000000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-240119/1000000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-53533/500000),[])]
def factor22 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation35
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,3,4)]), (1,[(0,4,5)]), (1,[(3,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), ((2303/5000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[2, 9]), (1,[2, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-398173/1000000),[])]
def factor41 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-13599/40000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (16323/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((16323/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (28841/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((28841/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (741203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((741203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (600957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((600957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (483317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((483317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (407349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((407349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (26437/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((26437/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (74031/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((74031/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (281133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((281133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (376849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((376849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (37961/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((37961/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (191249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((191249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (221349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((221349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (190849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((190849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (240119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((240119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (53533/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((53533/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation35.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 2) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 3)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 3) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 3) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (3,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (3,5,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 5) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (398173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((398173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (13599/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((13599/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((39293/250000),(45809/200000)), ((74543/500000),(188423/1000000)), ((700029/1000000),(365757/500000)), ((345047/500000),(369683/500000)), ((342461/500000),(728637/1000000)), ((146613/200000),(78097/100000)), ((138891/500000),(8567/25000)), ((79593/250000),(445999/1000000)), ((360111/500000),(419849/500000)), ((365329/1000000),(626851/1000000)), ((977061/1000000),1), ((9847/62500),(125973/500000)), ((125907/400000),(369211/1000000)), ((901181/1000000),1)]

def box0 : Box := [((12521/100000),(101003/250000)), ((124069/1000000),(457903/1000000)), ((136101/250000),(108351/125000)), ((293333/500000),(108351/125000)), ((106319/200000),(108351/125000)), ((148997/250000),(87479/100000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((838163/1000000),1), ((12521/100000),(75301/200000)), ((125907/400000),(252733/500000)), ((726167/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(101003/250000)⟩, ⟨0,2,true,(136101/250000)⟩, ⟨0,5,true,(148997/250000)⟩, ⟨1,3,true,(293333/500000)⟩, ⟨1,11,false,(50669/125000)⟩, ⟨2,10,true,(838163/1000000)⟩, ⟨2,11,false,(75301/200000)⟩, ⟨3,13,true,(726167/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12521/100000),(391473/1000000)), ((124069/1000000),(396867/1000000)), ((59401/100000),(369683/500000)), ((293333/500000),(108351/125000)), ((342461/500000),(108351/125000)), ((608527/1000000),(87479/100000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((838163/1000000),1), ((12521/100000),(75301/200000)), ((125907/400000),(496653/1000000)), ((365677/500000),1)]
def cutGroup1 : List Cut := [⟨4,0,false,(391473/1000000)⟩, ⟨4,5,true,(608527/1000000)⟩, ⟨5,1,false,(396867/1000000)⟩, ⟨5,2,true,(59401/100000)⟩, ⟨6,13,true,(365677/500000)⟩, ⟨7,4,true,(342461/500000)⟩, ⟨7,12,false,(496653/1000000)⟩, ⟨8,2,false,(369683/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12521/100000),(391473/1000000)), ((124069/1000000),(78663/200000)), ((59401/100000),(369683/500000)), ((293333/500000),(108351/125000)), ((342461/500000),(160539/200000)), ((608527/1000000),(404699/500000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((443263/500000),1), ((12521/100000),(10509/31250)), ((125907/400000),(432499/1000000)), ((438949/500000),1)]
def cutGroup2 : List Cut := [⟨8,10,true,(443263/500000)⟩, ⟨9,4,false,(810471/1000000)⟩, ⟨10,4,false,(160539/200000)⟩, ⟨11,11,false,(10509/31250)⟩, ⟨11,12,false,(432499/1000000)⟩, ⟨12,5,false,(404699/500000)⟩, ⟨12,13,true,(438949/500000)⟩, ⟨13,1,false,(78663/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12521/100000),(322283/1000000)), ((124069/1000000),(391743/1000000)), ((59401/100000),(369683/500000)), ((293333/500000),(108351/125000)), ((342461/500000),(160539/200000)), ((307363/500000),(404699/500000)), ((217057/1000000),(8567/25000)), ((316459/1000000),(445999/1000000)), ((625131/1000000),(174927/200000)), ((359743/1000000),(636749/1000000)), ((443263/500000),1), ((12521/100000),(10509/31250)), ((125907/400000),(432499/1000000)), ((438949/500000),1)]
def cutGroup3 : List Cut := [⟨13,7,true,(308477/1000000)⟩, ⟨14,5,true,(307363/500000)⟩, ⟨14,6,false,(8567/25000)⟩, ⟨14,7,false,(445999/1000000)⟩, ⟨15,0,false,(322283/1000000)⟩, ⟨15,7,true,(316459/1000000)⟩, ⟨16,1,false,(391743/1000000)⟩, ⟨16,9,true,(359743/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12521/100000),(288219/1000000)), ((124069/1000000),(2741/12500)), ((59401/100000),(369683/500000)), ((293333/500000),(108351/125000)), ((342461/500000),(160539/200000)), ((307363/500000),(404699/500000)), ((217057/1000000),(8567/25000)), ((79593/250000),(445999/1000000)), ((625131/1000000),(869287/1000000)), ((365329/1000000),(626851/1000000)), ((443263/500000),1), ((12521/100000),(10509/31250)), ((125907/400000),(432499/1000000)), ((438949/500000),1)]
def cutGroup4 : List Cut := [⟨17,8,false,(218649/250000)⟩, ⟨18,9,false,(626851/1000000)⟩, ⟨19,8,false,(869287/1000000)⟩, ⟨20,9,true,(365329/1000000)⟩, ⟨21,0,false,(77173/250000)⟩, ⟨22,0,false,(288219/1000000)⟩, ⟨22,7,true,(79593/250000)⟩, ⟨23,1,false,(2741/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((75573/500000),(288219/1000000)), ((124069/1000000),(2741/12500)), ((342461/500000),(369683/500000)), ((293333/500000),(404699/500000)), ((342461/500000),(369683/500000)), ((307363/500000),(404699/500000)), ((138891/500000),(8567/25000)), ((79593/250000),(445999/1000000)), ((360111/500000),(425623/500000)), ((365329/1000000),(626851/1000000)), ((443263/500000),1), ((75573/500000),(10509/31250)), ((125907/400000),(432499/1000000)), ((438949/500000),1)]
def cutGroup5 : List Cut := [⟨23,6,true,(138891/500000)⟩, ⟨24,8,true,(360111/500000)⟩, ⟨25,8,false,(425623/500000)⟩, ⟨26,3,false,(404699/500000)⟩, ⟨27,2,true,(342461/500000)⟩, ⟨27,4,false,(369683/500000)⟩, ⟨28,0,true,(75573/500000)⟩, ⟨29,11,true,(75573/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((75573/500000),(288219/1000000)), ((7383/50000),(2741/12500)), ((694013/1000000),(369683/500000)), ((300341/500000),(369683/500000)), ((342461/500000),(369683/500000)), ((146613/200000),(78097/100000)), ((138891/500000),(8567/25000)), ((79593/250000),(445999/1000000)), ((360111/500000),(419849/500000)), ((365329/1000000),(626851/1000000)), ((443263/500000),1), ((75573/500000),(10509/31250)), ((125907/400000),(432499/1000000)), ((438949/500000),1)]
def cutGroup6 : List Cut := [⟨30,3,false,(78097/100000)⟩, ⟨31,5,false,(78097/100000)⟩, ⟨32,1,true,(7383/50000)⟩, ⟨33,2,true,(694013/1000000)⟩, ⟨33,5,true,(146613/200000)⟩, ⟨34,3,false,(369683/500000)⟩, ⟨35,8,false,(419849/500000)⟩, ⟨36,3,true,(300341/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((39293/250000),(45809/200000)), ((74543/500000),(2741/12500)), ((694013/1000000),(369683/500000)), ((306301/500000),(369683/500000)), ((342461/500000),(369683/500000)), ((146613/200000),(78097/100000)), ((138891/500000),(8567/25000)), ((79593/250000),(445999/1000000)), ((360111/500000),(419849/500000)), ((365329/1000000),(626851/1000000)), ((9409/10000),1), ((9847/62500),(27791/100000)), ((125907/400000),(432499/1000000)), ((438949/500000),1)]
def cutGroup7 : List Cut := [⟨36,10,true,(9409/10000)⟩, ⟨36,11,false,(293951/1000000)⟩, ⟨37,0,true,(39293/250000)⟩, ⟨38,1,true,(74543/500000)⟩, ⟨0,0,false,(45809/200000)⟩, ⟨1,3,true,(306301/500000)⟩, ⟨1,11,false,(27791/100000)⟩, ⟨39,11,true,(9847/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((39293/250000),(45809/200000)), ((74543/500000),(188423/1000000)), ((700029/1000000),(365757/500000)), ((345047/500000),(369683/500000)), ((342461/500000),(369683/500000)), ((146613/200000),(78097/100000)), ((138891/500000),(8567/25000)), ((79593/250000),(445999/1000000)), ((360111/500000),(419849/500000)), ((365329/1000000),(626851/1000000)), ((977061/1000000),1), ((9847/62500),(271431/1000000)), ((125907/400000),(369211/1000000)), ((901181/1000000),1)]
def cutGroup8 : List Cut := [⟨5,1,false,(188423/1000000)⟩, ⟨5,2,true,(700029/1000000)⟩, ⟨5,3,true,(345047/500000)⟩, ⟨40,11,false,(271431/1000000)⟩, ⟨7,12,false,(369211/1000000)⟩, ⟨7,13,true,(901181/1000000)⟩, ⟨8,2,false,(365757/500000)⟩, ⟨8,10,true,(977061/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨9,4,false,(365209/500000)⟩, ⟨10,4,false,(728637/1000000)⟩, ⟨41,11,false,(125973/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor11.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor11 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  exact coordinate_false p hbox hs hstate108


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(125907/400000),false⟩)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpmpmpmpmm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmpmmh
