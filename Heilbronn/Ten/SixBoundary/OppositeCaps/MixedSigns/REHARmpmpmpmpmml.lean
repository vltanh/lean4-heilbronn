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

/-! The scalar contradiction of the HA/RE route Rmpmpmpmpmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmpmml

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

def splitBox : Box := [((12521/100000),(434391/1000000)), ((124069/1000000),(457903/1000000)), ((13329/25000),(108351/125000)), ((132909/250000),(108351/125000)), ((106319/200000),(108351/125000)), ((551763/1000000),(87479/100000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((811457/1000000),1), ((12521/100000),(54363/125000)), ((124069/1000000),(125907/400000)), ((72289/100000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((700706021/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-29163486651/250000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-5022940061/31250000000))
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
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((10999719681/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4454563141/50000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((68095177493/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((9887447083/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨18, false, (37479/50000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨48, false, (370799/500000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨34, false, (101151689367/125000000000)⟩, ⟨25, false, (127105530371/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (40962811581/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (896265617/7812500000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (86731/400000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨349, true, (194883884069/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨34, true, (4273751077/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87817433697/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (68664948493/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((68664948493/100000000000))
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
    cap_seed hs (4,8,9) false (337350548497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((337350548497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1124424955197/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1124424955197/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (742739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((742739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (11688015619/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((11688015619/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (102680418941/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((102680418941/125000000000))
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
    cap_seed hs (2,8,9) true (875931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875931/1000000))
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
    cap_seed hs (0,1,9) false (4718868453/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((4718868453/20000000000))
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
    cap_seed hs (0,5,8) false (87479/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87479/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (4060887129/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((4060887129/6250000000))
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
    cap_seed hs (0,3,9) true (159537401799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((159537401799/200000000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,9) true (86731/400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-86731/400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (10635819073/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-10635819073/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (194883884069/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-194883884069/500000000000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,9) true (233951387601/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-233951387601/500000000000))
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
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 3 4 5 7
def clause : Clause := [[(1,[345, 27]), (-1,[457, 23]), (-1,[357, 24]), (-1,[347, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (1,[479, 258]), (-1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (0,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 3 4 2 7 8 9
def clause : Clause := [[(1,[278, 349]), (-1,[789, 234]), (-1,[289, 347]), (-1,[279, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 79, 43], ⟨45, true, (300721/1000000)⟩⟩, ⟨.polynomial 1, [38, 36, 34], ⟨158, true, (195407/500000)⟩⟩, ⟨.polynomial 2, [92, 80, 90, 84, 31], ⟨28, true, (104393/1000000)⟩⟩, ⟨.polynomial 3, [88, 82, 87, 84, 29], ⟨36, true, (30861/250000)⟩⟩, ⟨.polynomial 4, [85, 82, 84, 83, 30], ⟨68, true, (137367/1000000)⟩⟩, ⟨.polynomial 5, [90, 55, 89, 59, 13], ⟨37, true, (86841/500000)⟩⟩, ⟨.polynomial 6, [77, 57, 76, 63, 13], ⟨235, true, (64963/250000)⟩⟩, ⟨.polynomial 7, [78, 57, 0, 61, 15], ⟨237, true, (53517/500000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (53517/500000)⟩, ⟨235, true, (64963/250000)⟩, ⟨37, true, (86841/500000)⟩, ⟨68, true, (137367/1000000)⟩, ⟨36, true, (30861/250000)⟩, ⟨28, true, (104393/1000000)⟩, ⟨158, true, (195407/500000)⟩, ⟨45, true, (300721/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 56, 76, 57, 25], ⟨389, true, (8247/62500)⟩⟩, ⟨.polynomial 9, [65, 59, 63, 60, 17], ⟨137, true, (42353/200000)⟩⟩, ⟨.polynomial 10, [81, 54, 77, 67, 17], ⟨245, true, (215371/1000000)⟩⟩, ⟨.polynomial 11, [78, 65, 77, 67, 29], ⟨147, true, (31111/200000)⟩⟩, ⟨.polynomial 12, [78, 64, 77, 66, 30], ⟨479, true, (30973/250000)⟩⟩, ⟨.polynomial 13, [96, 49, 88, 64, 16], ⟨15, true, (134119/1000000)⟩⟩, ⟨.polynomial 13, [97, 50, 89, 65, 37], ⟨139, true, (116051/1000000)⟩⟩, ⟨.polynomial 14, [91, 51, 90, 13, 38], ⟨189, true, (1498/15625)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (1498/15625)⟩, ⟨139, true, (116051/1000000)⟩, ⟨15, true, (134119/1000000)⟩, ⟨479, true, (30973/250000)⟩, ⟨147, true, (31111/200000)⟩, ⟨245, true, (215371/1000000)⟩, ⟨137, true, (42353/200000)⟩, ⟨389, true, (8247/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [80, 63, 77, 67, 32], ⟨156, true, (6303/50000)⟩⟩, ⟨.polynomial 16, [14, 66, 95, 86, 28], ⟨38, true, (113549/1000000)⟩⟩, ⟨.polynomial 17, [96, 50, 90, 53, 18], ⟨78, true, (131783/1000000)⟩⟩, ⟨.polynomial 18, [61, 109, 69, 108, 73, 107, 27], ⟨27, true, (108779/1000000)⟩⟩, ⟨.polynomial 19, [90, 101, 67, 109, 81, 105, 45], ⟨236, true, (3953/40000)⟩⟩, ⟨.polynomial 20, [72, 16, 4, 3, 68, 99, 42], ⟨356, true, (40531/200000)⟩⟩, ⟨.polynomial 21, [57, 87, 54, 11, 56, 88, 35], ⟨579, true, (68883/500000)⟩⟩, ⟨.polynomial 22, [80, 83, 67, 15, 74, 89, 30], ⟨257, true, (32429/200000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (32429/200000)⟩, ⟨579, true, (68883/500000)⟩, ⟨356, true, (40531/200000)⟩, ⟨236, true, (3953/40000)⟩, ⟨27, true, (108779/1000000)⟩, ⟨78, true, (131783/1000000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨156, true, (6303/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [80, 82, 71, 89, 79, 83, 39], ⟨146, true, (20053/125000)⟩⟩, ⟨.polynomial 24, [76, 83, 72, 87, 3, 84, 40], ⟨156, true, (25379/200000)⟩⟩, ⟨.polynomial 25, [25, 73, 105, 82, 107, 77, 54], ⟨456, true, (195639/1000000)⟩⟩, ⟨.polynomial 26, [90, 12, 85, 78, 89, 74, 43], ⟨569, true, (66331/500000)⟩⟩, ⟨.polynomial 27, [116, 66, 106, 94, 25, 70, 39], ⟨47, true, (24293/200000)⟩⟩, ⟨.polynomial 28, [78, 106, 107, 76, 11, 3, 58], ⟨168, true, (15127/125000)⟩⟩, ⟨.polynomial 29, [79, 104, 108, 76, 12, 2, 59], ⟨689, true, (121771/1000000)⟩⟩, ⟨.polynomial 30, [102, 64, 98, 76, 101, 69, 38], ⟨278, true, (29393/250000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (29393/250000)⟩, ⟨689, true, (121771/1000000)⟩, ⟨168, true, (15127/125000)⟩, ⟨47, true, (24293/200000)⟩, ⟨569, true, (66331/500000)⟩, ⟨456, true, (195639/1000000)⟩, ⟨156, true, (25379/200000)⟩, ⟨146, true, (20053/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [116, 64, 81, 105, 14, 9, 54], ⟨379, true, (163473/1000000)⟩⟩, ⟨.polynomial 32, [27, 4, 87], ⟨34, true, (388147/1000000)⟩⟩, ⟨.polynomial 33, [30, 108, 80], ⟨39, true, (77361/250000)⟩⟩, ⟨.polynomial 34, [116, 114, 8], ⟨45, true, (381639/1000000)⟩⟩, ⟨.polynomial 35, [7, 17, 74], ⟨48, true, (43281/125000)⟩⟩, ⟨.polynomial 36, [114, 32, 7], ⟨18, true, (351383/1000000)⟩⟩, ⟨.polynomial 37, [33, 112, 7], ⟨89, true, (176069/500000)⟩⟩, ⟨.polynomial 38, [31, 105, 93], ⟨234, true, (146517/500000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (146517/500000)⟩, ⟨89, true, (176069/500000)⟩, ⟨18, true, (351383/1000000)⟩, ⟨48, true, (43281/125000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨39, true, (77361/250000)⟩, ⟨34, true, (388147/1000000)⟩, ⟨379, true, (163473/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [19, 98, 86], ⟨239, true, (11393/40000)⟩⟩, ⟨.polynomial 40, [107, 9, 79], ⟨248, true, (75893/250000)⟩⟩, ⟨.polynomial 41, [105, 100, 14], ⟨259, true, (159331/500000)⟩⟩, ⟨.polynomial 42, [19, 11, 78], ⟨258, true, (372717/1000000)⟩⟩, ⟨.polynomial 43, [79, 21, 76], ⟨589, true, (161883/500000)⟩⟩, ⟨.polynomial 44, [2, 76], ⟨59, true, (15087/125000)⟩⟩, ⟨.polynomial 45, [6], ⟨123, true, (146517/500000)⟩⟩, ⟨.polynomial 46, [104], ⟨135, false, (721/1000)⟩⟩]
def state5 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨123, true, (146517/500000)⟩, ⟨59, true, (15087/125000)⟩, ⟨589, true, (161883/500000)⟩, ⟨258, true, (372717/1000000)⟩, ⟨259, true, (159331/500000)⟩, ⟨248, true, (75893/250000)⟩, ⟨239, true, (11393/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [78, 102, 19, 42, 123, 33, 87], ⟨179, true, (4823/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 27, 128, 45, 124, 34, 85], ⟨169, true, (95473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 97, 127, 46, 128, 99, 48], ⟨568, true, (359643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 98, 128, 47, 32, 96, 84], ⟨678, true, (98551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 99, 129, 48, 125, 19, 3], ⟨679, true, (132179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 100, 130, 49, 14, 44, 37], ⟨689, true, (34429/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [80, 27, 133, 135, 20, 138], ⟨36, true, (129973/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 28, 134, 136, 18, 133], ⟨68, true, (146861/1000000)⟩⟩]
def state6 : List Endpoint := [⟨68, true, (146861/1000000)⟩, ⟨36, true, (129973/1000000)⟩, ⟨689, true, (34429/250000)⟩, ⟨679, true, (132179/1000000)⟩, ⟨678, true, (98551/1000000)⟩, ⟨568, true, (359643/1000000)⟩, ⟨169, true, (95473/1000000)⟩, ⟨179, true, (4823/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨68, true, (146861/1000000)⟩, ⟨36, true, (129973/1000000)⟩, ⟨689, true, (34429/250000)⟩, ⟨679, true, (132179/1000000)⟩, ⟨678, true, (98551/1000000)⟩, ⟨568, true, (359643/1000000)⟩, ⟨169, true, (95473/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146517/500000)⟩, ⟨59, true, (15087/125000)⟩, ⟨589, true, (161883/500000)⟩, ⟨258, true, (372717/1000000)⟩, ⟨259, true, (159331/500000)⟩, ⟨248, true, (75893/250000)⟩, ⟨239, true, (11393/40000)⟩, ⟨234, true, (146517/500000)⟩, ⟨89, true, (176069/500000)⟩, ⟨18, true, (351383/1000000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨39, true, (77361/250000)⟩, ⟨278, true, (29393/250000)⟩, ⟨168, true, (15127/125000)⟩, ⟨47, true, (24293/200000)⟩, ⟨456, true, (195639/1000000)⟩, ⟨156, true, (25379/200000)⟩, ⟨146, true, (20053/125000)⟩, ⟨27, true, (108779/1000000)⟩, ⟨78, true, (131783/1000000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨15, true, (134119/1000000)⟩, ⟨479, true, (30973/250000)⟩, ⟨147, true, (31111/200000)⟩, ⟨137, true, (42353/200000)⟩, ⟨235, true, (64963/250000)⟩, ⟨28, true, (104393/1000000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨125, false, (16312180099/20000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨234, false, (80476513389/125000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨48, false, (370799/500000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨349, true, (194883884069/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87817433697/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 26, 27, 29, 30, 31, 36, 37, 38, 42, 43, 44, 46, 49, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 130, 131, 133, 134, 135, 137, 140, 142, 143, 144, 145, 146] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 23, 99, 100, 106, 15, 33], ⟨236, true, (36199/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [61, 24, 100, 101, 35, 14, 12], ⟨268, true, (85197/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [62, 25, 101, 102, 30, 83, 79], ⟨368, true, (62681/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [62, 28, 100, 103, 29, 95, 90], ⟨267, true, (119453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [62, 72, 31, 26, 110, 19, 98], ⟨237, true, (64273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [58, 87, 97, 0, 95, 84, 78], ⟨157, true, (8771/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 82, 94, 5, 97, 86, 75], ⟨469, true, (94569/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [55, 75, 27, 99, 111, 25, 105], ⟨57, true, (356991/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (356991/1000000)⟩, ⟨469, true, (94569/500000)⟩, ⟨157, true, (8771/40000)⟩, ⟨237, true, (64273/500000)⟩, ⟨267, true, (119453/1000000)⟩, ⟨368, true, (62681/500000)⟩, ⟨268, true, (85197/500000)⟩, ⟨236, true, (36199/250000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 76, 28, 100, 110, 108, 8], ⟨67, true, (100711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [57, 77, 29, 101, 21, 79, 19], ⟨579, true, (31669/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [57, 34, 98, 99, 25, 94, 93], ⟨346, true, (38787/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 35, 99, 100, 103, 83, 42], ⟨467, true, (25033/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [57, 33, 10, 100, 24, 79, 22], ⟨569, true, (7623/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 15, 98, 11, 116, 30, 109], ⟨16, true, (120433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [57, 86, 92, 96, 120, 119, 118], ⟨27, true, (3659/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [58, 87, 93, 97, 23, 108, 105], ⟨127, true, (176849/500000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (176849/500000)⟩, ⟨27, true, (3659/25000)⟩, ⟨16, true, (120433/1000000)⟩, ⟨569, true, (7623/50000)⟩, ⟨467, true, (25033/250000)⟩, ⟨346, true, (38787/125000)⟩, ⟨579, true, (31669/200000)⟩, ⟨67, true, (100711/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [53, 80, 46, 84, 31, 110, 30], ⟨237, true, (147013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 81, 47, 85, 6, 14, 92], ⟨367, true, (64447/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 82, 8, 84, 119, 46, 37], ⟨37, true, (196821/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [54, 83, 9, 85, 75, 28], ⟨57, false, (15537/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [55, 84, 10, 86, 118, 36], ⟨78, true, (141689/1000000)⟩⟩, ⟨.polynomial 47, [125, 81], ⟨24, true, (89817/500000)⟩⟩, ⟨.polynomial 48, [13, 26], ⟨58, true, (11033/15625)⟩⟩, ⟨.polynomial 49, [4, 45, 105], ⟨34, true, (205643/500000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (205643/500000)⟩, ⟨58, true, (11033/15625)⟩, ⟨24, true, (89817/500000)⟩, ⟨78, true, (141689/1000000)⟩, ⟨57, false, (15537/25000)⟩, ⟨37, true, (196821/1000000)⟩, ⟨367, true, (64447/500000)⟩, ⟨237, true, (147013/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨34, true, (205643/500000)⟩, ⟨58, true, (11033/15625)⟩, ⟨24, true, (89817/500000)⟩, ⟨78, true, (141689/1000000)⟩, ⟨57, false, (15537/25000)⟩, ⟨367, true, (64447/500000)⟩, ⟨237, true, (147013/1000000)⟩, ⟨127, true, (176849/500000)⟩, ⟨27, true, (3659/25000)⟩, ⟨16, true, (120433/1000000)⟩, ⟨569, true, (7623/50000)⟩, ⟨467, true, (25033/250000)⟩, ⟨579, true, (31669/200000)⟩, ⟨67, true, (100711/1000000)⟩, ⟨57, true, (356991/1000000)⟩, ⟨469, true, (94569/500000)⟩, ⟨157, true, (8771/40000)⟩, ⟨267, true, (119453/1000000)⟩, ⟨268, true, (85197/500000)⟩, ⟨236, true, (36199/250000)⟩, ⟨68, true, (146861/1000000)⟩, ⟨36, true, (129973/1000000)⟩, ⟨689, true, (34429/250000)⟩, ⟨679, true, (132179/1000000)⟩, ⟨568, true, (359643/1000000)⟩, ⟨169, true, (95473/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨45, true, (381639/1000000)⟩, ⟨168, true, (15127/125000)⟩, ⟨47, true, (24293/200000)⟩, ⟨38, true, (113549/1000000)⟩, ⟨15, true, (134119/1000000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨235, false, (742739/1000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 42, 45, 46, 52, 53, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126, 127, 128, 130] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [21, 9, 70], ⟨13, true, (171703/500000)⟩⟩, ⟨.polynomial 51, [30, 4, 64], ⟨48, true, (178077/500000)⟩⟩, ⟨.polynomial 52, [92, 89, 17], ⟨49, true, (187569/500000)⟩⟩, ⟨.polynomial 53, [12, 23, 31], ⟨18, true, (38831/100000)⟩⟩, ⟨.polynomial 54, [17, 91, 27], ⟨79, true, (32589/100000)⟩⟩, ⟨.polynomial 55, [25, 92, 27], ⟨89, true, (377577/1000000)⟩⟩, ⟨.polynomial 56, [12, 90, 81], ⟨234, true, (333013/1000000)⟩⟩, ⟨.polynomial 57, [26, 87, 77], ⟨123, true, (82699/250000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (82699/250000)⟩, ⟨234, true, (333013/1000000)⟩, ⟨89, true, (377577/1000000)⟩, ⟨79, true, (32589/100000)⟩, ⟨18, true, (38831/100000)⟩, ⟨49, true, (187569/500000)⟩, ⟨48, true, (178077/500000)⟩, ⟨13, true, (171703/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [89, 86, 18], ⟨259, true, (16923/50000)⟩⟩, ⟨.polynomial 59, [26, 87, 32], ⟨279, true, (43079/125000)⟩⟩, ⟨.polynomial 60, [28, 88, 32], ⟨289, true, (40111/100000)⟩⟩, ⟨.polynomial 61, [86, 16, 22], ⟨346, true, (161013/500000)⟩⟩, ⟨.polynomial 1, [28, 73, 72], ⟨158, true, (16211/40000)⟩⟩, ⟨.polynomial 62, [74, 25, 72], ⟨589, true, (68869/200000)⟩⟩, ⟨.polynomial 2, [109, 15, 108, 44, 72], ⟨28, true, (56153/500000)⟩⟩, ⟨.polynomial 4, [105, 16, 13, 104, 70], ⟨68, true, (14997/100000)⟩⟩]
def state11 : List Endpoint := [⟨68, true, (14997/100000)⟩, ⟨28, true, (56153/500000)⟩, ⟨589, true, (68869/200000)⟩, ⟨158, true, (16211/40000)⟩, ⟨346, true, (161013/500000)⟩, ⟨289, true, (40111/100000)⟩, ⟨279, true, (43079/125000)⟩, ⟨259, true, (16923/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [8, 87, 102, 89, 65], ⟨138, true, (38169/200000)⟩⟩, ⟨.polynomial 64, [94, 87, 5, 90, 57], ⟨356, true, (56631/250000)⟩⟩, ⟨.polynomial 65, [49, 4, 19, 80, 52], ⟨59, true, (136741/1000000)⟩⟩, ⟨.polynomial 13, [18, 81, 107, 92, 55], ⟨15, true, (144773/1000000)⟩⟩, ⟨.polynomial 13, [19, 82, 108, 93, 73], ⟨139, true, (12527/100000)⟩⟩, ⟨.polynomial 14, [17, 83, 109, 8, 74], ⟨189, true, (28397/250000)⟩⟩, ⟨.polynomial 16, [7, 93, 23, 108, 66], ⟨38, true, (117591/1000000)⟩⟩, ⟨.polynomial 17, [24, 82, 17, 84, 56], ⟨78, true, (5871/40000)⟩⟩]
def state12 : List Endpoint := [⟨78, true, (5871/40000)⟩, ⟨38, true, (117591/1000000)⟩, ⟨189, true, (28397/250000)⟩, ⟨139, true, (12527/100000)⟩, ⟨15, true, (144773/1000000)⟩, ⟨59, true, (136741/1000000)⟩, ⟨356, true, (56631/250000)⟩, ⟨138, true, (38169/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [110, 10, 13, 95, 68], ⟨389, true, (34897/200000)⟩⟩, ⟨.polynomial 67, [95, 22, 50, 25, 4, 115, 79], ⟨369, true, (11447/100000)⟩⟩, ⟨.polynomial 68, [19, 35, 102, 118, 18, 116, 72], ⟨36, true, (137973/1000000)⟩⟩, ⟨.polynomial 22, [104, 34, 95, 33, 100, 111, 67], ⟨257, true, (192031/1000000)⟩⟩, ⟨.polynomial 23, [104, 106, 98, 111, 16, 107, 75], ⟨146, true, (165811/1000000)⟩⟩, ⟨.polynomial 24, [102, 107, 99, 20, 11, 108, 76], ⟨156, true, (137329/1000000)⟩⟩, ⟨.polynomial 25, [57, 100, 119, 106, 120, 103, 87], ⟨456, true, (207221/1000000)⟩⟩, ⟨.polynomial 69, [120, 63, 44, 104, 45, 101, 88], ⟨567, true, (40959/250000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (40959/250000)⟩, ⟨456, true, (207221/1000000)⟩, ⟨156, true, (137329/1000000)⟩, ⟨146, true, (165811/1000000)⟩, ⟨257, true, (192031/1000000)⟩, ⟨36, true, (137973/1000000)⟩, ⟨369, true, (11447/100000)⟩, ⟨389, true, (34897/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [56, 11, 18, 102, 42, 15, 58], ⟨689, true, (147257/1000000)⟩⟩, ⟨.polynomial 27, [127, 96, 34, 117, 18, 100, 77], ⟨47, true, (123723/1000000)⟩⟩, ⟨.polynomial 71, [118, 20, 24, 100, 117, 95, 78], ⟨479, true, (65213/500000)⟩⟩, ⟨.polynomial 28, [106, 44, 36, 105, 12, 5, 93], ⟨168, true, (4161/31250)⟩⟩, ⟨.polynomial 72, [37, 61, 22, 45, 17, 0, 86], ⟨156, true, (145283/1000000)⟩⟩, ⟨.polynomial 30, [30, 97, 122, 106, 29, 100, 77], ⟨278, true, (32219/250000)⟩⟩, ⟨.polynomial 73, [111, 97, 100, 107, 17, 99, 75], ⟨178, true, (23479/250000)⟩⟩, ⟨.polynomial 31, [130, 98, 110, 34, 16, 51, 91], ⟨379, true, (18183/100000)⟩⟩]
def state14 : List Endpoint := [⟨379, true, (18183/100000)⟩, ⟨178, true, (23479/250000)⟩, ⟨278, true, (32219/250000)⟩, ⟨156, true, (145283/1000000)⟩, ⟨168, true, (4161/31250)⟩, ⟨479, true, (65213/500000)⟩, ⟨47, true, (123723/1000000)⟩, ⟨689, true, (147257/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨379, true, (18183/100000)⟩, ⟨178, true, (23479/250000)⟩, ⟨278, true, (32219/250000)⟩, ⟨156, true, (145283/1000000)⟩, ⟨168, true, (4161/31250)⟩, ⟨479, true, (65213/500000)⟩, ⟨47, true, (123723/1000000)⟩, ⟨689, true, (147257/1000000)⟩, ⟨567, true, (40959/250000)⟩, ⟨456, true, (207221/1000000)⟩, ⟨146, true, (165811/1000000)⟩, ⟨257, true, (192031/1000000)⟩, ⟨36, true, (137973/1000000)⟩, ⟨369, true, (11447/100000)⟩, ⟨389, true, (34897/200000)⟩, ⟨78, true, (5871/40000)⟩, ⟨38, true, (117591/1000000)⟩, ⟨189, true, (28397/250000)⟩, ⟨139, true, (12527/100000)⟩, ⟨15, true, (144773/1000000)⟩, ⟨59, true, (136741/1000000)⟩, ⟨356, true, (56631/250000)⟩, ⟨68, true, (14997/100000)⟩, ⟨28, true, (56153/500000)⟩, ⟨589, true, (68869/200000)⟩, ⟨346, true, (161013/500000)⟩, ⟨279, true, (43079/125000)⟩, ⟨259, true, (16923/50000)⟩, ⟨234, true, (333013/1000000)⟩, ⟨58, true, (11033/15625)⟩, ⟨24, true, (89817/500000)⟩, ⟨57, false, (15537/25000)⟩, ⟨127, true, (176849/500000)⟩, ⟨27, true, (3659/25000)⟩, ⟨16, true, (120433/1000000)⟩, ⟨467, true, (25033/250000)⟩, ⟨67, true, (100711/1000000)⟩, ⟨157, true, (8771/40000)⟩, ⟨268, true, (85197/500000)⟩, ⟨236, true, (36199/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 33, 41, 42, 44, 47, 48, 49, 51, 53, 56, 58, 59, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [12, 94, 13], ⟨39, true, (345443/1000000)⟩⟩, ⟨.polynomial 34, [98, 97, 10], ⟨45, true, (393221/1000000)⟩⟩, ⟨.polynomial 35, [8, 17, 72], ⟨48, true, (181749/500000)⟩⟩, ⟨.polynomial 74, [99, 39, 11], ⟨57, true, (357547/1000000)⟩⟩, ⟨.polynomial 36, [38, 26, 8], ⟨18, true, (80711/200000)⟩⟩, ⟨.polynomial 37, [27, 99, 12], ⟨89, true, (390227/1000000)⟩⟩, ⟨.polynomial 39, [45, 91, 19], ⟨239, true, (176133/500000)⟩⟩, ⟨.polynomial 40, [98, 9, 77], ⟨248, true, (78719/250000)⟩⟩]
def state15 : List Endpoint := [⟨248, true, (78719/250000)⟩, ⟨239, true, (176133/500000)⟩, ⟨89, true, (390227/1000000)⟩, ⟨18, true, (80711/200000)⟩, ⟨57, true, (357547/1000000)⟩, ⟨48, true, (181749/500000)⟩, ⟨45, true, (393221/1000000)⟩, ⟨39, true, (345443/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [19, 10, 76], ⟨258, true, (413907/1000000)⟩⟩, ⟨.polynomial 75, [47, 94, 16], ⟨289, true, (410651/1000000)⟩⟩, ⟨.polynomial 76, [92, 10, 15], ⟨349, true, (50657/125000)⟩⟩, ⟨.polynomial 77, [48, 79, 12], ⟨158, true, (406191/1000000)⟩⟩, ⟨.polynomial 45, [40], ⟨123, true, (333013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 34, 109, 25, 108, 31, 82], ⟨169, true, (48231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 91, 48, 26, 29, 90, 15], ⟨678, true, (100891/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 24, 111, 112, 12, 44], ⟨68, true, (75503/500000)⟩⟩]
def state16 : List Endpoint := [⟨68, true, (75503/500000)⟩, ⟨678, true, (100891/1000000)⟩, ⟨169, true, (48231/500000)⟩, ⟨123, true, (333013/1000000)⟩, ⟨158, true, (406191/1000000)⟩, ⟨349, true, (50657/125000)⟩, ⟨289, true, (410651/1000000)⟩, ⟨258, true, (413907/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [79, 25, 112, 113, 39, 8, 7], ⟨268, true, (45871/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [79, 27, 51, 114, 119, 45, 4], ⟨236, true, (8067/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [80, 28, 52, 115, 51, 109, 50], ⟨267, true, (34287/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [50, 27, 55, 115, 35, 97, 95], ⟨368, true, (16203/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 88, 35, 16, 115, 89, 37], ⟨179, true, (50707/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [78, 98, 108, 3, 111, 10, 92], ⟨469, true, (38271/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 99, 109, 4, 48, 22, 1], ⟨679, true, (147737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 100, 110, 5, 13, 37, 40], ⟨689, true, (20603/125000)⟩⟩]
def state17 : List Endpoint := [⟨689, true, (20603/125000)⟩, ⟨679, true, (147737/1000000)⟩, ⟨469, true, (38271/200000)⟩, ⟨179, true, (50707/500000)⟩, ⟨368, true, (16203/125000)⟩, ⟨267, true, (34287/250000)⟩, ⟨236, true, (8067/50000)⟩, ⟨268, true, (45871/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [78, 94, 26, 115, 125, 22, 53], ⟨57, true, (362809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [79, 95, 27, 116, 124, 122, 9], ⟨67, true, (12663/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [80, 96, 28, 117, 53, 98, 50], ⟨579, true, (82063/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [79, 31, 10, 114, 54, 96, 51], ⟨569, true, (80673/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [79, 4, 113, 11, 128, 23, 123], ⟨16, true, (31493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [79, 103, 108, 111, 131, 59, 130], ⟨27, true, (73577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [80, 104, 109, 112, 17, 122, 119], ⟨127, true, (188897/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [78, 99, 107, 110, 49, 100, 48], ⟨179, true, (51757/500000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (51757/500000)⟩, ⟨127, true, (188897/500000)⟩, ⟨27, true, (73577/500000)⟩, ⟨16, true, (31493/250000)⟩, ⟨569, true, (80673/500000)⟩, ⟨579, true, (82063/500000)⟩, ⟨67, true, (12663/125000)⟩, ⟨57, true, (362809/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨179, true, (51757/500000)⟩, ⟨127, true, (188897/500000)⟩, ⟨27, true, (73577/500000)⟩, ⟨16, true, (31493/250000)⟩, ⟨569, true, (80673/500000)⟩, ⟨579, true, (82063/500000)⟩, ⟨67, true, (12663/125000)⟩, ⟨57, true, (362809/1000000)⟩, ⟨689, true, (20603/125000)⟩, ⟨679, true, (147737/1000000)⟩, ⟨469, true, (38271/200000)⟩, ⟨368, true, (16203/125000)⟩, ⟨267, true, (34287/250000)⟩, ⟨236, true, (8067/50000)⟩, ⟨268, true, (45871/250000)⟩, ⟨68, true, (75503/500000)⟩, ⟨678, true, (100891/1000000)⟩, ⟨169, true, (48231/500000)⟩, ⟨158, true, (406191/1000000)⟩, ⟨239, true, (176133/500000)⟩, ⟨89, true, (390227/1000000)⟩, ⟨45, true, (393221/1000000)⟩, ⟨39, true, (345443/1000000)⟩, ⟨156, true, (145283/1000000)⟩, ⟨168, true, (4161/31250)⟩, ⟨479, true, (65213/500000)⟩, ⟨47, true, (123723/1000000)⟩, ⟨36, true, (137973/1000000)⟩, ⟨369, true, (11447/100000)⟩, ⟨38, true, (117591/1000000)⟩, ⟨15, true, (144773/1000000)⟩, ⟨59, true, (136741/1000000)⟩, ⟨346, true, (161013/500000)⟩, ⟨234, true, (333013/1000000)⟩, ⟨58, true, (11033/15625)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 25, 26, 30, 31, 35, 36, 37, 38, 44, 45, 48, 51, 52, 57, 60, 61, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [41, 64, 25, 67, 33, 90, 19], ⟨237, true, (8091/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [42, 65, 26, 68, 33, 12, 29], ⟨367, true, (18251/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 66, 7, 67, 97, 31, 24], ⟨37, true, (51161/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [42, 67, 8, 68, 60, 34], ⟨57, false, (619307/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [43, 68, 9, 69, 38, 24], ⟨78, true, (18561/125000)⟩⟩, ⟨.polynomial 48, [11, 21], ⟨58, true, (141809/200000)⟩⟩, ⟨.polynomial 49, [3, 32, 85], ⟨34, true, (421367/1000000)⟩⟩, ⟨.polynomial 50, [34, 10, 81], ⟨13, true, (71389/200000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (71389/200000)⟩, ⟨34, true, (421367/1000000)⟩, ⟨58, true, (141809/200000)⟩, ⟨78, true, (18561/125000)⟩, ⟨57, false, (619307/1000000)⟩, ⟨37, true, (51161/250000)⟩, ⟨367, true, (18251/125000)⟩, ⟨237, true, (8091/50000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [34, 3, 75], ⟨48, true, (365211/1000000)⟩⟩, ⟨.polynomial 52, [103, 100, 19], ⟨49, true, (75471/200000)⟩⟩, ⟨.polynomial 53, [13, 25, 34], ⟨18, true, (41013/100000)⟩⟩, ⟨.polynomial 54, [17, 102, 20], ⟨79, true, (342041/1000000)⟩⟩, ⟨.polynomial 55, [27, 103, 20], ⟨89, true, (40883/100000)⟩⟩, ⟨.polynomial 56, [12, 101, 92], ⟨234, true, (17391/50000)⟩⟩, ⟨.polynomial 57, [27, 98, 88], ⟨123, true, (17367/50000)⟩⟩, ⟨.polynomial 78, [28, 97, 43], ⟨239, true, (36881/100000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (36881/100000)⟩, ⟨123, true, (17367/50000)⟩, ⟨234, true, (17391/50000)⟩, ⟨89, true, (40883/100000)⟩, ⟨79, true, (342041/1000000)⟩, ⟨18, true, (41013/100000)⟩, ⟨49, true, (75471/200000)⟩, ⟨48, true, (365211/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [101, 98, 20], ⟨259, true, (173673/500000)⟩⟩, ⟨.polynomial 59, [29, 99, 26], ⟨279, true, (75577/200000)⟩⟩, ⟨.polynomial 60, [32, 100, 26], ⟨289, true, (110327/250000)⟩⟩, ⟨.polynomial 61, [98, 17, 54], ⟨346, true, (16957/50000)⟩⟩, ⟨.polynomial 62, [85, 25, 84], ⟨589, true, (175063/500000)⟩⟩, ⟨.polynomial 2, [120, 15, 119, 50, 84], ⟨28, true, (56961/500000)⟩⟩, ⟨.polynomial 4, [116, 16, 13, 115, 82], ⟨68, true, (75831/500000)⟩⟩, ⟨.polynomial 64, [104, 97, 3, 100, 69], ⟨356, true, (236979/1000000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (236979/1000000)⟩, ⟨68, true, (75831/500000)⟩, ⟨28, true, (56961/500000)⟩, ⟨589, true, (175063/500000)⟩, ⟨346, true, (16957/50000)⟩, ⟨289, true, (110327/250000)⟩, ⟨279, true, (75577/200000)⟩, ⟨259, true, (173673/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [54, 3, 18, 90, 64], ⟨59, true, (142583/1000000)⟩⟩, ⟨.polynomial 13, [17, 91, 117, 102, 67], ⟨15, true, (36753/250000)⟩⟩, ⟨.polynomial 13, [18, 92, 118, 103, 84], ⟨139, true, (15901/125000)⟩⟩, ⟨.polynomial 14, [16, 93, 119, 45, 85], ⟨189, true, (116843/1000000)⟩⟩, ⟨.polynomial 16, [6, 103, 22, 118, 78], ⟨38, true, (29617/250000)⟩⟩, ⟨.polynomial 17, [23, 93, 16, 94, 68], ⟨78, true, (30281/200000)⟩⟩, ⟨.polynomial 66, [120, 9, 11, 105, 80], ⟨389, true, (47183/250000)⟩⟩, ⟨.polynomial 67, [105, 21, 48, 24, 4, 125, 90], ⟨369, true, (4673/40000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (4673/40000)⟩, ⟨389, true, (47183/250000)⟩, ⟨78, true, (30281/200000)⟩, ⟨38, true, (29617/250000)⟩, ⟨189, true, (116843/1000000)⟩, ⟨139, true, (15901/125000)⟩, ⟨15, true, (36753/250000)⟩, ⟨59, true, (142583/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [18, 35, 112, 128, 17, 126, 84], ⟨36, true, (143979/1000000)⟩⟩, ⟨.polynomial 22, [114, 34, 105, 32, 110, 121, 79], ⟨257, true, (40391/200000)⟩⟩, ⟨.polynomial 23, [114, 116, 108, 121, 14, 117, 87], ⟨146, true, (83977/500000)⟩⟩, ⟨.polynomial 25, [56, 109, 128, 115, 129, 112, 97], ⟨456, true, (208879/1000000)⟩⟩, ⟨.polynomial 69, [129, 74, 42, 113, 43, 110, 98], ⟨567, true, (82577/500000)⟩⟩, ⟨.polynomial 27, [135, 104, 31, 125, 15, 108, 87], ⟨47, true, (31059/250000)⟩⟩, ⟨.polynomial 71, [126, 17, 20, 108, 125, 103, 88], ⟨479, true, (134827/1000000)⟩⟩, ⟨.polynomial 28, [114, 42, 33, 113, 10, 62, 102], ⟨168, true, (34119/250000)⟩⟩]
def state23 : List Endpoint := [⟨168, true, (34119/250000)⟩, ⟨479, true, (134827/1000000)⟩, ⟨47, true, (31059/250000)⟩, ⟨567, true, (82577/500000)⟩, ⟨456, true, (208879/1000000)⟩, ⟨146, true, (83977/500000)⟩, ⟨257, true, (40391/200000)⟩, ⟨36, true, (143979/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨168, true, (34119/250000)⟩, ⟨479, true, (134827/1000000)⟩, ⟨47, true, (31059/250000)⟩, ⟨567, true, (82577/500000)⟩, ⟨456, true, (208879/1000000)⟩, ⟨146, true, (83977/500000)⟩, ⟨257, true, (40391/200000)⟩, ⟨36, true, (143979/1000000)⟩, ⟨369, true, (4673/40000)⟩, ⟨389, true, (47183/250000)⟩, ⟨78, true, (30281/200000)⟩, ⟨38, true, (29617/250000)⟩, ⟨189, true, (116843/1000000)⟩, ⟨139, true, (15901/125000)⟩, ⟨15, true, (36753/250000)⟩, ⟨59, true, (142583/1000000)⟩, ⟨356, true, (236979/1000000)⟩, ⟨68, true, (75831/500000)⟩, ⟨28, true, (56961/500000)⟩, ⟨589, true, (175063/500000)⟩, ⟨346, true, (16957/50000)⟩, ⟨289, true, (110327/250000)⟩, ⟨279, true, (75577/200000)⟩, ⟨259, true, (173673/500000)⟩, ⟨239, true, (36881/100000)⟩, ⟨234, true, (17391/50000)⟩, ⟨79, true, (342041/1000000)⟩, ⟨49, true, (75471/200000)⟩, ⟨58, true, (141809/200000)⟩, ⟨57, false, (619307/1000000)⟩, ⟨179, true, (51757/500000)⟩, ⟨127, true, (188897/500000)⟩, ⟨27, true, (73577/500000)⟩, ⟨16, true, (31493/250000)⟩, ⟨579, true, (82063/500000)⟩, ⟨67, true, (12663/125000)⟩, ⟨689, true, (20603/125000)⟩, ⟨236, true, (8067/50000)⟩, ⟨169, true, (48231/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 34, 36, 40, 41, 42, 43, 45, 46, 48, 53, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [28, 38, 19, 33, 15, 0, 59], ⟨156, true, (2357/15625)⟩⟩, ⟨.polynomial 79, [26, 69, 92, 78, 25, 72, 50], ⟨278, true, (134107/1000000)⟩⟩, ⟨.polynomial 73, [83, 70, 72, 79, 15, 71, 49], ⟨178, true, (94159/1000000)⟩⟩, ⟨.polynomial 31, [102, 71, 82, 29, 14, 37, 64], ⟨379, true, (187923/1000000)⟩⟩, ⟨.polynomial 33, [11, 99, 12], ⟨39, true, (88451/250000)⟩⟩, ⟨.polynomial 34, [103, 102, 9], ⟨45, true, (394879/1000000)⟩⟩, ⟨.polynomial 35, [8, 16, 77], ⟨48, true, (368641/1000000)⟩⟩, ⟨.polynomial 36, [40, 24, 7], ⟨18, true, (41411/100000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (41411/100000)⟩, ⟨48, true, (368641/1000000)⟩, ⟨45, true, (394879/1000000)⟩, ⟨39, true, (88451/250000)⟩, ⟨379, true, (187923/1000000)⟩, ⟨178, true, (94159/1000000)⟩, ⟨278, true, (134107/1000000)⟩, ⟨156, true, (2357/15625)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [25, 103, 44], ⟨89, true, (204743/500000)⟩⟩, ⟨.polynomial 39, [46, 95, 17], ⟨239, true, (74233/200000)⟩⟩, ⟨.polynomial 40, [102, 8, 81], ⟨248, true, (320107/1000000)⟩⟩, ⟨.polynomial 42, [17, 9, 80], ⟨258, true, (214531/500000)⟩⟩, ⟨.polynomial 76, [95, 8, 13], ⟨349, true, (1663/4000)⟩⟩, ⟨.polynomial 77, [53, 82, 10], ⟨158, true, (203217/500000)⟩⟩, ⟨.polynomial 80, [47, 74], ⟨69, true, (96917/1000000)⟩⟩, ⟨.polynomial 45, [40], ⟨123, true, (17391/50000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (17391/50000)⟩, ⟨69, true, (96917/1000000)⟩, ⟨158, true, (203217/500000)⟩, ⟨349, true, (1663/4000)⟩, ⟨258, true, (214531/500000)⟩, ⟨248, true, (320107/1000000)⟩, ⟨239, true, (74233/200000)⟩, ⟨89, true, (204743/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 32, 113, 23, 112, 29, 86], ⟨169, true, (9667/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [83, 95, 50, 24, 44, 4, 89], ⟨469, true, (7851/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 96, 51, 25, 28, 95, 15], ⟨678, true, (6351/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 23, 116, 117, 12, 47], ⟨68, true, (152147/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [84, 24, 117, 118, 38, 9, 8], ⟨268, true, (93761/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [84, 26, 54, 119, 124, 46, 5], ⟨236, true, (167439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [85, 27, 55, 120, 54, 114, 53], ⟨267, true, (35117/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [52, 26, 58, 120, 34, 102, 100], ⟨368, true, (16277/125000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (16277/125000)⟩, ⟨267, true, (35117/250000)⟩, ⟨236, true, (167439/1000000)⟩, ⟨268, true, (93761/500000)⟩, ⟨68, true, (152147/1000000)⟩, ⟨678, true, (6351/62500)⟩, ⟨469, true, (7851/40000)⟩, ⟨169, true, (9667/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 102, 112, 2, 46, 20, 54], ⟨679, true, (154867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 103, 113, 3, 46, 34, 37], ⟨689, true, (86787/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [81, 97, 24, 118, 128, 20, 54], ⟨57, true, (364491/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [82, 98, 25, 119, 127, 125, 7], ⟨67, true, (101467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [83, 99, 26, 120, 51, 101, 47], ⟨579, true, (83113/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [82, 29, 8, 117, 52, 99, 48], ⟨569, true, (6579/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [82, 4, 116, 9, 131, 22, 126], ⟨16, true, (127093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [82, 106, 111, 114, 15, 124, 121], ⟨127, true, (386719/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (386719/1000000)⟩, ⟨16, true, (127093/1000000)⟩, ⟨569, true, (6579/40000)⟩, ⟨579, true, (83113/500000)⟩, ⟨67, true, (101467/1000000)⟩, ⟨57, true, (364491/1000000)⟩, ⟨689, true, (86787/500000)⟩, ⟨679, true, (154867/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨127, true, (386719/1000000)⟩, ⟨16, true, (127093/1000000)⟩, ⟨569, true, (6579/40000)⟩, ⟨579, true, (83113/500000)⟩, ⟨67, true, (101467/1000000)⟩, ⟨57, true, (364491/1000000)⟩, ⟨689, true, (86787/500000)⟩, ⟨679, true, (154867/1000000)⟩, ⟨368, true, (16277/125000)⟩, ⟨267, true, (35117/250000)⟩, ⟨236, true, (167439/1000000)⟩, ⟨268, true, (93761/500000)⟩, ⟨68, true, (152147/1000000)⟩, ⟨678, true, (6351/62500)⟩, ⟨469, true, (7851/40000)⟩, ⟨169, true, (9667/100000)⟩, ⟨69, true, (96917/1000000)⟩, ⟨158, true, (203217/500000)⟩, ⟨239, true, (74233/200000)⟩, ⟨89, true, (204743/500000)⟩, ⟨45, true, (394879/1000000)⟩, ⟨39, true, (88451/250000)⟩, ⟨156, true, (2357/15625)⟩, ⟨168, true, (34119/250000)⟩, ⟨479, true, (134827/1000000)⟩, ⟨47, true, (31059/250000)⟩, ⟨36, true, (143979/1000000)⟩, ⟨369, true, (4673/40000)⟩, ⟨38, true, (29617/250000)⟩, ⟨189, true, (116843/1000000)⟩, ⟨139, true, (15901/125000)⟩, ⟨15, true, (36753/250000)⟩, ⟨59, true, (142583/1000000)⟩, ⟨346, true, (16957/50000)⟩, ⟨234, true, (17391/50000)⟩, ⟨58, true, (141809/200000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 23, 26, 27, 31, 32, 33, 34, 39, 40, 43, 44, 45, 46, 47, 52, 57, 60, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [46, 67, 75, 78, 30, 68, 29], ⟨179, true, (104547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [44, 67, 25, 70, 35, 93, 19], ⟨237, true, (83233/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 68, 26, 71, 35, 10, 29], ⟨367, true, (2346/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [44, 69, 6, 70, 99, 31, 24], ⟨37, true, (41283/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [45, 70, 7, 71, 63, 36], ⟨57, false, (123703/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [46, 71, 8, 72, 40, 24], ⟨78, true, (75747/500000)⟩⟩, ⟨.polynomial 48, [10, 19], ⟨58, true, (709933/1000000)⟩⟩, ⟨.polynomial 49, [3, 32, 88], ⟨34, true, (423651/1000000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (423651/1000000)⟩, ⟨58, true, (709933/1000000)⟩, ⟨78, true, (75747/500000)⟩, ⟨57, false, (123703/200000)⟩, ⟨37, true, (41283/200000)⟩, ⟨367, true, (2346/15625)⟩, ⟨237, true, (83233/500000)⟩, ⟨179, true, (104547/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [34, 9, 84], ⟨13, true, (45509/125000)⟩⟩, ⟨.polynomial 51, [34, 3, 78], ⟨48, true, (36873/100000)⟩⟩, ⟨.polynomial 52, [105, 26, 24], ⟨49, true, (24137/62500)⟩⟩, ⟨.polynomial 53, [12, 23, 34], ⟨18, true, (103929/250000)⟩⟩, ⟨.polynomial 54, [16, 28, 19], ⟨79, true, (353251/1000000)⟩⟩, ⟨.polynomial 55, [25, 29, 19], ⟨89, true, (211319/500000)⟩⟩, ⟨.polynomial 56, [12, 104, 95], ⟨234, true, (176233/500000)⟩⟩, ⟨.polynomial 57, [25, 101, 91], ⟨123, true, (353439/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (353439/1000000)⟩, ⟨234, true, (176233/500000)⟩, ⟨89, true, (211319/500000)⟩, ⟨79, true, (353251/1000000)⟩, ⟨18, true, (103929/250000)⟩, ⟨49, true, (24137/62500)⟩, ⟨48, true, (36873/100000)⟩, ⟨13, true, (45509/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [26, 100, 43], ⟨239, true, (23579/62500)⟩⟩, ⟨.polynomial 58, [104, 101, 19], ⟨259, true, (14019/40000)⟩⟩, ⟨.polynomial 59, [27, 102, 25], ⟨279, true, (77667/200000)⟩⟩, ⟨.polynomial 60, [30, 103, 25], ⟨289, true, (28381/62500)⟩⟩, ⟨.polynomial 61, [101, 17, 57], ⟨346, true, (85819/250000)⟩⟩, ⟨.polynomial 62, [88, 24, 87], ⟨589, true, (176113/500000)⟩⟩, ⟨.polynomial 2, [122, 15, 121, 50, 87], ⟨28, true, (1143/10000)⟩⟩, ⟨.polynomial 4, [118, 16, 13, 117, 85], ⟨68, true, (30457/200000)⟩⟩]
def state30 : List Endpoint := [⟨68, true, (30457/200000)⟩, ⟨28, true, (1143/10000)⟩, ⟨589, true, (176113/500000)⟩, ⟨346, true, (85819/250000)⟩, ⟨289, true, (28381/62500)⟩, ⟨279, true, (77667/200000)⟩, ⟨259, true, (14019/40000)⟩, ⟨239, true, (23579/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [107, 100, 3, 103, 72], ⟨356, true, (47901/200000)⟩⟩, ⟨.polynomial 65, [56, 3, 18, 93, 67], ⟨59, true, (7201/50000)⟩⟩, ⟨.polynomial 13, [17, 94, 119, 105, 70], ⟨15, true, (148191/1000000)⟩⟩, ⟨.polynomial 13, [18, 95, 120, 106, 87], ⟨139, true, (32057/250000)⟩⟩, ⟨.polynomial 14, [16, 96, 121, 45, 88], ⟨189, true, (117677/1000000)⟩⟩, ⟨.polynomial 16, [6, 106, 22, 121, 81], ⟨38, true, (14837/125000)⟩⟩, ⟨.polynomial 17, [23, 96, 16, 97, 71], ⟨78, true, (30679/200000)⟩⟩, ⟨.polynomial 66, [123, 9, 11, 108, 83], ⟨389, true, (96647/500000)⟩⟩]
def state31 : List Endpoint := [⟨389, true, (96647/500000)⟩, ⟨78, true, (30679/200000)⟩, ⟨38, true, (14837/125000)⟩, ⟨189, true, (117677/1000000)⟩, ⟨139, true, (32057/250000)⟩, ⟨15, true, (148191/1000000)⟩, ⟨59, true, (7201/50000)⟩, ⟨356, true, (47901/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨389, true, (96647/500000)⟩, ⟨78, true, (30679/200000)⟩, ⟨38, true, (14837/125000)⟩, ⟨189, true, (117677/1000000)⟩, ⟨139, true, (32057/250000)⟩, ⟨15, true, (148191/1000000)⟩, ⟨59, true, (7201/50000)⟩, ⟨356, true, (47901/200000)⟩, ⟨68, true, (30457/200000)⟩, ⟨28, true, (1143/10000)⟩, ⟨589, true, (176113/500000)⟩, ⟨346, true, (85819/250000)⟩, ⟨289, true, (28381/62500)⟩, ⟨279, true, (77667/200000)⟩, ⟨259, true, (14019/40000)⟩, ⟨239, true, (23579/62500)⟩, ⟨123, true, (353439/1000000)⟩, ⟨234, true, (176233/500000)⟩, ⟨79, true, (353251/1000000)⟩, ⟨49, true, (24137/62500)⟩, ⟨34, true, (423651/1000000)⟩, ⟨58, true, (709933/1000000)⟩, ⟨57, false, (123703/200000)⟩, ⟨237, true, (83233/500000)⟩, ⟨179, true, (104547/1000000)⟩, ⟨127, true, (386719/1000000)⟩, ⟨16, true, (127093/1000000)⟩, ⟨579, true, (83113/500000)⟩, ⟨67, true, (101467/1000000)⟩, ⟨57, true, (364491/1000000)⟩, ⟨689, true, (86787/500000)⟩, ⟨236, true, (167439/1000000)⟩, ⟨169, true, (9667/100000)⟩, ⟨69, true, (96917/1000000)⟩, ⟨45, true, (394879/1000000)⟩, ⟨156, true, (2357/15625)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 25, 27, 30, 31, 32, 33, 35, 36, 37, 38, 42, 47, 48, 52, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [76, 19, 32, 20, 4, 95, 61], ⟨369, true, (5923/50000)⟩⟩, ⟨.polynomial 68, [18, 27, 83, 98, 17, 96, 55], ⟨36, true, (145751/1000000)⟩⟩, ⟨.polynomial 22, [85, 27, 76, 25, 81, 92, 50], ⟨257, true, (102753/500000)⟩⟩, ⟨.polynomial 23, [85, 87, 79, 92, 14, 88, 58], ⟨146, true, (21059/125000)⟩⟩, ⟨.polynomial 25, [38, 80, 98, 86, 99, 83, 68], ⟨456, true, (52279/250000)⟩⟩, ⟨.polynomial 69, [99, 45, 33, 84, 34, 81, 69], ⟨567, true, (20691/125000)⟩⟩, ⟨.polynomial 27, [105, 75, 27, 96, 15, 79, 58], ⟨47, true, (62189/500000)⟩⟩, ⟨.polynomial 71, [97, 17, 20, 79, 96, 74, 59], ⟨479, true, (68121/500000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (68121/500000)⟩, ⟨47, true, (62189/500000)⟩, ⟨567, true, (20691/125000)⟩, ⟨456, true, (52279/250000)⟩, ⟨146, true, (21059/125000)⟩, ⟨257, true, (102753/500000)⟩, ⟨36, true, (145751/1000000)⟩, ⟨369, true, (5923/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 28, [85, 34, 29, 84, 10, 43, 73], ⟨168, true, (34433/250000)⟩⟩, ⟨.polynomial 72, [30, 41, 19, 35, 15, 0, 66], ⟨156, true, (1523/10000)⟩⟩, ⟨.polynomial 79, [27, 76, 99, 85, 25, 79, 57], ⟨278, true, (13559/100000)⟩⟩, ⟨.polynomial 73, [90, 77, 79, 86, 15, 78, 56], ⟨178, true, (94287/1000000)⟩⟩, ⟨.polynomial 31, [108, 78, 89, 30, 14, 39, 71], ⟨379, true, (95913/500000)⟩⟩, ⟨.polynomial 33, [11, 46, 12], ⟨39, true, (45141/125000)⟩⟩, ⟨.polynomial 34, [109, 108, 9], ⟨45, true, (98779/250000)⟩⟩, ⟨.polynomial 35, [8, 16, 84], ⟨48, true, (370773/1000000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (370773/1000000)⟩, ⟨45, true, (98779/250000)⟩, ⟨39, true, (45141/125000)⟩, ⟨379, true, (95913/500000)⟩, ⟨178, true, (94287/1000000)⟩, ⟨278, true, (13559/100000)⟩, ⟨156, true, (1523/10000)⟩, ⟨168, true, (34433/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [42, 24, 7], ⟨18, true, (41711/100000)⟩⟩, ⟨.polynomial 37, [25, 50, 47], ⟨89, true, (52847/125000)⟩⟩, ⟨.polynomial 39, [49, 102, 17], ⟨239, true, (378899/1000000)⟩⟩, ⟨.polynomial 40, [109, 8, 88], ⟨248, true, (32159/100000)⟩⟩, ⟨.polynomial 42, [17, 9, 87], ⟨258, true, (27131/62500)⟩⟩, ⟨.polynomial 76, [102, 8, 13], ⟨349, true, (105267/250000)⟩⟩, ⟨.polynomial 77, [60, 89, 10], ⟨158, true, (203281/500000)⟩⟩, ⟨.polynomial 80, [49, 81], ⟨69, true, (4889/50000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (4889/50000)⟩, ⟨158, true, (203281/500000)⟩, ⟨349, true, (105267/250000)⟩, ⟨258, true, (27131/62500)⟩, ⟨248, true, (32159/100000)⟩, ⟨239, true, (378899/1000000)⟩, ⟨89, true, (52847/125000)⟩, ⟨18, true, (41711/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 31, 118, 22, 117, 28, 92], ⟨169, true, (96779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [89, 101, 51, 23, 44, 3, 95], ⟨469, true, (199137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 25, 2, 24, 27, 101, 92], ⟨678, true, (6373/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [89, 22, 121, 122, 11, 48], ⟨68, true, (152573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [90, 23, 122, 123, 37, 8, 7], ⟨268, true, (188713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [90, 25, 55, 124, 129, 46, 45], ⟨236, true, (33861/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [91, 26, 56, 125, 66, 120, 55], ⟨267, true, (35403/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [53, 25, 59, 125, 33, 108, 106], ⟨368, true, (130389/1000000)⟩⟩]
def state35 : List Endpoint := [⟨368, true, (130389/1000000)⟩, ⟨267, true, (35403/250000)⟩, ⟨236, true, (33861/200000)⟩, ⟨268, true, (188713/1000000)⟩, ⟨68, true, (152573/1000000)⟩, ⟨678, true, (6373/62500)⟩, ⟨469, true, (199137/1000000)⟩, ⟨169, true, (96779/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 108, 118, 2, 45, 19, 56], ⟨679, true, (157659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 109, 119, 3, 45, 33, 36], ⟨689, true, (176653/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [87, 103, 23, 124, 133, 19, 55], ⟨57, true, (91233/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [88, 104, 24, 125, 132, 130, 7], ⟨67, true, (12691/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [89, 105, 25, 126, 50, 107, 46], ⟨579, true, (83487/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [88, 28, 8, 123, 51, 105, 47], ⟨569, true, (41407/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [88, 4, 122, 9, 136, 21, 131], ⟨16, true, (127411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [88, 112, 117, 120, 55, 130, 127], ⟨127, true, (194141/500000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (194141/500000)⟩, ⟨16, true, (127411/1000000)⟩, ⟨569, true, (41407/250000)⟩, ⟨579, true, (83487/500000)⟩, ⟨67, true, (12691/125000)⟩, ⟨57, true, (91233/250000)⟩, ⟨689, true, (176653/1000000)⟩, ⟨679, true, (157659/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨127, true, (194141/500000)⟩, ⟨16, true, (127411/1000000)⟩, ⟨569, true, (41407/250000)⟩, ⟨579, true, (83487/500000)⟩, ⟨67, true, (12691/125000)⟩, ⟨57, true, (91233/250000)⟩, ⟨689, true, (176653/1000000)⟩, ⟨679, true, (157659/1000000)⟩, ⟨368, true, (130389/1000000)⟩, ⟨267, true, (35403/250000)⟩, ⟨236, true, (33861/200000)⟩, ⟨268, true, (188713/1000000)⟩, ⟨68, true, (152573/1000000)⟩, ⟨678, true, (6373/62500)⟩, ⟨469, true, (199137/1000000)⟩, ⟨169, true, (96779/1000000)⟩, ⟨69, true, (4889/50000)⟩, ⟨158, true, (203281/500000)⟩, ⟨239, true, (378899/1000000)⟩, ⟨89, true, (52847/125000)⟩, ⟨45, true, (98779/250000)⟩, ⟨39, true, (45141/125000)⟩, ⟨156, true, (1523/10000)⟩, ⟨168, true, (34433/250000)⟩, ⟨479, true, (68121/500000)⟩, ⟨47, true, (62189/500000)⟩, ⟨36, true, (145751/1000000)⟩, ⟨369, true, (5923/50000)⟩, ⟨38, true, (14837/125000)⟩, ⟨189, true, (117677/1000000)⟩, ⟨139, true, (32057/250000)⟩, ⟨15, true, (148191/1000000)⟩, ⟨59, true, (7201/50000)⟩, ⟨346, true, (85819/250000)⟩, ⟨234, true, (176233/500000)⟩, ⟨58, true, (709933/1000000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 25, 26, 30, 31, 32, 33, 38, 39, 42, 43, 44, 45, 46, 51, 57, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [46, 67, 75, 78, 30, 68, 29], ⟨179, true, (26229/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [44, 67, 25, 70, 35, 93, 19], ⟨237, true, (42043/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 68, 26, 71, 35, 10, 29], ⟨367, true, (151857/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [44, 69, 6, 70, 99, 31, 24], ⟨37, true, (103787/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [45, 70, 7, 71, 63, 36], ⟨57, false, (618321/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [46, 71, 8, 72, 40, 24], ⟨78, true, (76707/500000)⟩⟩, ⟨.polynomial 48, [10, 19], ⟨58, true, (355173/500000)⟩⟩, ⟨.polynomial 49, [3, 32, 88], ⟨34, true, (53119/125000)⟩⟩]
def state37 : List Endpoint := [⟨34, true, (53119/125000)⟩, ⟨58, true, (355173/500000)⟩, ⟨78, true, (76707/500000)⟩, ⟨57, false, (618321/1000000)⟩, ⟨37, true, (103787/500000)⟩, ⟨367, true, (151857/1000000)⟩, ⟨237, true, (42043/250000)⟩, ⟨179, true, (26229/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [34, 9, 84], ⟨13, true, (183081/500000)⟩⟩, ⟨.polynomial 51, [34, 3, 78], ⟨48, true, (46349/125000)⟩⟩, ⟨.polynomial 52, [105, 26, 24], ⟨49, true, (389917/1000000)⟩⟩, ⟨.polynomial 53, [12, 23, 34], ⟨18, true, (104429/250000)⟩⟩, ⟨.polynomial 54, [16, 28, 19], ⟨79, true, (356967/1000000)⟩⟩, ⟨.polynomial 55, [25, 29, 19], ⟨89, true, (213503/500000)⟩⟩, ⟨.polynomial 56, [12, 104, 95], ⟨234, true, (88543/250000)⟩⟩, ⟨.polynomial 57, [25, 101, 91], ⟨123, true, (71061/200000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (71061/200000)⟩, ⟨234, true, (88543/250000)⟩, ⟨89, true, (213503/500000)⟩, ⟨79, true, (356967/1000000)⟩, ⟨18, true, (104429/250000)⟩, ⟨49, true, (389917/1000000)⟩, ⟨48, true, (46349/125000)⟩, ⟨13, true, (183081/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 58, [103, 100, 18], ⟨259, true, (87907/250000)⟩⟩, ⟨.polynomial 59, [26, 101, 24], ⟨279, true, (392271/1000000)⟩⟩, ⟨.polynomial 60, [29, 102, 24], ⟨289, true, (229183/500000)⟩⟩, ⟨.polynomial 61, [100, 16, 56], ⟨346, true, (344989/1000000)⟩⟩, ⟨.polynomial 62, [87, 23, 86], ⟨589, true, (176487/500000)⟩⟩, ⟨.polynomial 2, [121, 14, 120, 49, 86], ⟨28, true, (114417/1000000)⟩⟩, ⟨.polynomial 4, [117, 15, 12, 116, 84], ⟨68, true, (76317/500000)⟩⟩, ⟨.polynomial 64, [106, 99, 3, 102, 71], ⟨356, true, (30069/125000)⟩⟩]
def state39 : List Endpoint := [⟨356, true, (30069/125000)⟩, ⟨68, true, (76317/500000)⟩, ⟨28, true, (114417/1000000)⟩, ⟨589, true, (176487/500000)⟩, ⟨346, true, (344989/1000000)⟩, ⟨289, true, (229183/500000)⟩, ⟨279, true, (392271/1000000)⟩, ⟨259, true, (87907/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [55, 3, 17, 92, 66], ⟨59, true, (14471/100000)⟩⟩, ⟨.polynomial 13, [16, 93, 118, 104, 69], ⟨15, true, (148537/1000000)⟩⟩, ⟨.polynomial 13, [17, 94, 119, 105, 86], ⟨139, true, (128527/1000000)⟩⟩, ⟨.polynomial 14, [15, 95, 120, 44, 87], ⟨189, true, (58991/500000)⟩⟩, ⟨.polynomial 16, [6, 105, 21, 120, 80], ⟨38, true, (59391/500000)⟩⟩, ⟨.polynomial 17, [22, 95, 15, 96, 70], ⟨78, true, (154043/1000000)⟩⟩, ⟨.polynomial 66, [122, 9, 11, 107, 82], ⟨389, true, (194823/1000000)⟩⟩, ⟨.polynomial 67, [107, 20, 46, 23, 4, 126, 92], ⟨369, true, (119189/1000000)⟩⟩]
def state40 : List Endpoint := [⟨369, true, (119189/1000000)⟩, ⟨389, true, (194823/1000000)⟩, ⟨78, true, (154043/1000000)⟩, ⟨38, true, (59391/500000)⟩, ⟨189, true, (58991/500000)⟩, ⟨139, true, (128527/1000000)⟩, ⟨15, true, (148537/1000000)⟩, ⟨59, true, (14471/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨369, true, (119189/1000000)⟩, ⟨389, true, (194823/1000000)⟩, ⟨78, true, (154043/1000000)⟩, ⟨38, true, (59391/500000)⟩, ⟨189, true, (58991/500000)⟩, ⟨139, true, (128527/1000000)⟩, ⟨15, true, (148537/1000000)⟩, ⟨59, true, (14471/100000)⟩, ⟨356, true, (30069/125000)⟩, ⟨68, true, (76317/500000)⟩, ⟨28, true, (114417/1000000)⟩, ⟨589, true, (176487/500000)⟩, ⟨346, true, (344989/1000000)⟩, ⟨289, true, (229183/500000)⟩, ⟨279, true, (392271/1000000)⟩, ⟨259, true, (87907/250000)⟩, ⟨123, true, (71061/200000)⟩, ⟨234, true, (88543/250000)⟩, ⟨79, true, (356967/1000000)⟩, ⟨49, true, (389917/1000000)⟩, ⟨58, true, (355173/500000)⟩, ⟨57, false, (618321/1000000)⟩, ⟨237, true, (42043/250000)⟩, ⟨179, true, (26229/250000)⟩, ⟨127, true, (194141/500000)⟩, ⟨16, true, (127411/1000000)⟩, ⟨579, true, (83487/500000)⟩, ⟨67, true, (12691/125000)⟩, ⟨57, true, (91233/250000)⟩, ⟨689, true, (176653/1000000)⟩, ⟨236, true, (33861/200000)⟩, ⟨169, true, (96779/1000000)⟩, ⟨69, true, (4889/50000)⟩, ⟨45, true, (98779/250000)⟩, ⟨156, true, (1523/10000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 25, 27, 30, 31, 32, 33, 35, 36, 37, 38, 42, 47, 48, 52, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [17, 25, 81, 96, 16, 94, 53], ⟨36, true, (73163/500000)⟩⟩, ⟨.polynomial 22, [83, 25, 74, 23, 79, 90, 48], ⟨257, true, (206261/1000000)⟩⟩, ⟨.polynomial 23, [83, 85, 77, 90, 14, 86, 56], ⟨146, true, (84343/500000)⟩⟩, ⟨.polynomial 81, [68, 20, 16, 83, 17, 82, 49], ⟨278, true, (68201/500000)⟩⟩, ⟨.polynomial 25, [37, 79, 97, 85, 98, 82, 67], ⟨456, true, (4183/20000)⟩⟩, ⟨.polynomial 69, [98, 44, 32, 83, 33, 80, 68], ⟨567, true, (165641/1000000)⟩⟩, ⟨.polynomial 27, [104, 74, 26, 95, 16, 78, 57], ⟨47, true, (62219/500000)⟩⟩, ⟨.polynomial 71, [96, 18, 21, 78, 95, 73, 58], ⟨479, true, (13677/100000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (13677/100000)⟩, ⟨47, true, (62219/500000)⟩, ⟨567, true, (165641/1000000)⟩, ⟨456, true, (4183/20000)⟩, ⟨278, true, (68201/500000)⟩, ⟨146, true, (84343/500000)⟩, ⟨257, true, (206261/1000000)⟩, ⟨36, true, (73163/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [84, 33, 28, 83, 11, 42, 72], ⟨168, true, (138093/1000000)⟩⟩, ⟨.polynomial 72, [29, 40, 20, 34, 16, 0, 65], ⟨156, true, (152839/1000000)⟩⟩, ⟨.polynomial 73, [88, 75, 77, 84, 15, 76, 54], ⟨178, true, (23581/250000)⟩⟩, ⟨.polynomial 31, [106, 76, 87, 29, 14, 37, 69], ⟨379, true, (193129/1000000)⟩⟩, ⟨.polynomial 33, [11, 44, 12], ⟨39, true, (72659/200000)⟩⟩, ⟨.polynomial 34, [107, 106, 8], ⟨45, true, (7903/20000)⟩⟩, ⟨.polynomial 35, [7, 16, 82], ⟨48, true, (371481/1000000)⟩⟩, ⟨.polynomial 36, [40, 24, 6], ⟨18, true, (209069/500000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (209069/500000)⟩, ⟨48, true, (371481/1000000)⟩, ⟨45, true, (7903/20000)⟩, ⟨39, true, (72659/200000)⟩, ⟨379, true, (193129/1000000)⟩, ⟨178, true, (23581/250000)⟩, ⟨156, true, (152839/1000000)⟩, ⟨168, true, (138093/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [25, 48, 45], ⟨89, true, (427067/1000000)⟩⟩, ⟨.polynomial 39, [47, 100, 17], ⟨239, true, (190747/500000)⟩⟩, ⟨.polynomial 40, [107, 14, 86], ⟨248, true, (161201/500000)⟩⟩, ⟨.polynomial 42, [17, 15, 85], ⟨258, true, (435663/1000000)⟩⟩, ⟨.polynomial 76, [100, 8, 12], ⟨349, true, (422899/1000000)⟩⟩, ⟨.polynomial 77, [58, 87, 10], ⟨158, true, (406599/1000000)⟩⟩, ⟨.polynomial 80, [47, 79], ⟨69, true, (3921/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 31, 116, 22, 115, 28, 90], ⟨169, true, (96811/1000000)⟩⟩]
def state43 : List Endpoint := [⟨169, true, (96811/1000000)⟩, ⟨69, true, (3921/40000)⟩, ⟨158, true, (406599/1000000)⟩, ⟨349, true, (422899/1000000)⟩, ⟨258, true, (435663/1000000)⟩, ⟨248, true, (161201/500000)⟩, ⟨239, true, (190747/500000)⟩, ⟨89, true, (427067/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [87, 99, 49, 23, 43, 3, 93], ⟨469, true, (20019/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [87, 25, 2, 24, 27, 99, 90], ⟨678, true, (2553/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [87, 21, 119, 120, 11, 46], ⟨68, true, (152731/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [88, 22, 120, 121, 37, 8, 7], ⟨268, true, (189133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [88, 25, 53, 122, 127, 45, 44], ⟨236, true, (169937/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [89, 26, 54, 123, 64, 118, 53], ⟨267, true, (70911/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [51, 24, 57, 123, 33, 106, 104], ⟨368, true, (130447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 106, 116, 2, 45, 19, 54], ⟨679, true, (9917/62500)⟩⟩]
def state44 : List Endpoint := [⟨679, true, (9917/62500)⟩, ⟨368, true, (130447/1000000)⟩, ⟨267, true, (70911/500000)⟩, ⟨236, true, (169937/1000000)⟩, ⟨268, true, (189133/1000000)⟩, ⟨68, true, (152731/1000000)⟩, ⟨678, true, (2553/25000)⟩, ⟨469, true, (20019/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 107, 117, 3, 45, 33, 36], ⟨689, true, (177701/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [85, 101, 29, 122, 131, 19, 53], ⟨57, true, (45643/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [86, 102, 30, 123, 130, 128, 7], ⟨67, true, (101551/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [87, 103, 31, 124, 50, 105, 46], ⟨579, true, (83623/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [86, 27, 8, 121, 51, 103, 47], ⟨569, true, (8301/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [86, 4, 120, 9, 134, 21, 129], ⟨16, true, (797/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [86, 110, 115, 118, 54, 128, 125], ⟨127, true, (388653/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [84, 105, 113, 116, 44, 106, 43], ⟨179, true, (26259/250000)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (26259/250000)⟩, ⟨127, true, (388653/1000000)⟩, ⟨16, true, (797/6250)⟩, ⟨569, true, (8301/50000)⟩, ⟨579, true, (83623/500000)⟩, ⟨67, true, (101551/1000000)⟩, ⟨57, true, (45643/125000)⟩, ⟨689, true, (177701/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨179, true, (26259/250000)⟩, ⟨127, true, (388653/1000000)⟩, ⟨16, true, (797/6250)⟩, ⟨569, true, (8301/50000)⟩, ⟨579, true, (83623/500000)⟩, ⟨67, true, (101551/1000000)⟩, ⟨57, true, (45643/125000)⟩, ⟨689, true, (177701/1000000)⟩, ⟨679, true, (9917/62500)⟩, ⟨368, true, (130447/1000000)⟩, ⟨267, true, (70911/500000)⟩, ⟨236, true, (169937/1000000)⟩, ⟨268, true, (189133/1000000)⟩, ⟨68, true, (152731/1000000)⟩, ⟨678, true, (2553/25000)⟩, ⟨469, true, (20019/100000)⟩, ⟨169, true, (96811/1000000)⟩, ⟨69, true, (3921/40000)⟩, ⟨158, true, (406599/1000000)⟩, ⟨239, true, (190747/500000)⟩, ⟨89, true, (427067/1000000)⟩, ⟨45, true, (7903/20000)⟩, ⟨39, true, (72659/200000)⟩, ⟨156, true, (152839/1000000)⟩, ⟨168, true, (138093/1000000)⟩, ⟨479, true, (13677/100000)⟩, ⟨47, true, (62219/500000)⟩, ⟨36, true, (73163/500000)⟩, ⟨369, true, (119189/1000000)⟩, ⟨38, true, (59391/500000)⟩, ⟨15, true, (148537/1000000)⟩, ⟨59, true, (14471/100000)⟩, ⟨346, true, (344989/1000000)⟩, ⟨234, true, (88543/250000)⟩, ⟨58, true, (355173/500000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 39, 40, 43, 46, 47, 52, 57, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [42, 65, 25, 68, 33, 91, 19], ⟨237, true, (33753/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 66, 26, 69, 33, 10, 29], ⟨367, true, (30519/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [42, 67, 6, 68, 97, 31, 24], ⟨37, true, (20793/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [43, 68, 7, 69, 61, 34], ⟨57, false, (618227/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [44, 69, 8, 70, 38, 24], ⟨78, true, (154051/1000000)⟩⟩, ⟨.polynomial 48, [10, 19], ⟨58, true, (710521/1000000)⟩⟩, ⟨.polynomial 49, [3, 32, 86], ⟨34, true, (53171/125000)⟩⟩, ⟨.polynomial 50, [34, 9, 82], ⟨13, true, (183423/500000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (183423/500000)⟩, ⟨34, true, (53171/125000)⟩, ⟨58, true, (710521/1000000)⟩, ⟨78, true, (154051/1000000)⟩, ⟨57, false, (618227/1000000)⟩, ⟨37, true, (20793/100000)⟩, ⟨367, true, (30519/200000)⟩, ⟨237, true, (33753/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [34, 3, 76], ⟨48, true, (371489/1000000)⟩⟩, ⟨.polynomial 52, [103, 26, 24], ⟨49, true, (78243/200000)⟩⟩, ⟨.polynomial 53, [12, 23, 34], ⟨18, true, (52293/125000)⟩⟩, ⟨.polynomial 54, [16, 28, 19], ⟨79, true, (44781/125000)⟩⟩, ⟨.polynomial 55, [25, 29, 19], ⟨89, true, (428457/1000000)⟩⟩, ⟨.polynomial 56, [12, 102, 93], ⟨234, true, (70953/200000)⟩⟩, ⟨.polynomial 57, [25, 99, 89], ⟨123, true, (355937/1000000)⟩⟩, ⟨.polynomial 58, [101, 98, 18], ⟨259, true, (17601/50000)⟩⟩]
def state47 : List Endpoint := [⟨259, true, (17601/50000)⟩, ⟨123, true, (355937/1000000)⟩, ⟨234, true, (70953/200000)⟩, ⟨89, true, (428457/1000000)⟩, ⟨79, true, (44781/125000)⟩, ⟨18, true, (52293/125000)⟩, ⟨49, true, (78243/200000)⟩, ⟨48, true, (371489/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [26, 99, 24], ⟨279, true, (196747/500000)⟩⟩, ⟨.polynomial 60, [29, 100, 24], ⟨289, true, (229917/500000)⟩⟩, ⟨.polynomial 61, [98, 16, 54], ⟨346, true, (345727/1000000)⟩⟩, ⟨.polynomial 62, [85, 23, 84], ⟨589, true, (176623/500000)⟩⟩, ⟨.polynomial 2, [119, 14, 118, 49, 84], ⟨28, true, (3577/31250)⟩⟩, ⟨.polynomial 4, [115, 15, 12, 114, 82], ⟨68, true, (152757/1000000)⟩⟩, ⟨.polynomial 64, [104, 97, 3, 100, 69], ⟨356, true, (241003/1000000)⟩⟩, ⟨.polynomial 65, [53, 3, 17, 90, 64], ⟨59, true, (144929/1000000)⟩⟩]
def state48 : List Endpoint := [⟨59, true, (144929/1000000)⟩, ⟨356, true, (241003/1000000)⟩, ⟨68, true, (152757/1000000)⟩, ⟨28, true, (3577/31250)⟩, ⟨589, true, (176623/500000)⟩, ⟨346, true, (345727/1000000)⟩, ⟨289, true, (229917/500000)⟩, ⟨279, true, (196747/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [16, 91, 116, 102, 67], ⟨15, true, (2973/20000)⟩⟩, ⟨.polynomial 13, [17, 92, 117, 103, 84], ⟨139, true, (1029/8000)⟩⟩, ⟨.polynomial 14, [15, 93, 118, 44, 85], ⟨189, true, (118077/1000000)⟩⟩, ⟨.polynomial 16, [6, 103, 21, 118, 78], ⟨38, true, (59409/500000)⟩⟩, ⟨.polynomial 17, [22, 93, 15, 94, 68], ⟨78, true, (154263/1000000)⟩⟩, ⟨.polynomial 66, [120, 9, 11, 105, 80], ⟨389, true, (3907/20000)⟩⟩, ⟨.polynomial 67, [105, 20, 46, 23, 4, 124, 90], ⟨369, true, (59717/500000)⟩⟩, ⟨.polynomial 68, [17, 33, 112, 127, 16, 125, 84], ⟨36, true, (36631/250000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (36631/250000)⟩, ⟨369, true, (59717/500000)⟩, ⟨389, true, (3907/20000)⟩, ⟨78, true, (154263/1000000)⟩, ⟨38, true, (59409/500000)⟩, ⟨189, true, (118077/1000000)⟩, ⟨139, true, (1029/8000)⟩, ⟨15, true, (2973/20000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 22, [114, 33, 105, 31, 110, 121, 79], ⟨257, true, (51617/250000)⟩⟩, ⟨.polynomial 23, [114, 116, 108, 121, 14, 117, 87], ⟨146, true, (168779/1000000)⟩⟩, ⟨.polynomial 81, [99, 20, 16, 114, 17, 113, 80], ⟨278, true, (68387/500000)⟩⟩, ⟨.polynomial 25, [56, 110, 128, 116, 129, 113, 98], ⟨456, true, (41831/200000)⟩⟩, ⟨.polynomial 69, [129, 75, 41, 114, 42, 111, 99], ⟨567, true, (165691/1000000)⟩⟩, ⟨.polynomial 27, [135, 105, 31, 126, 16, 109, 88], ⟨47, true, (124463/1000000)⟩⟩, ⟨.polynomial 71, [127, 18, 21, 109, 126, 104, 89], ⟨479, true, (136939/1000000)⟩⟩, ⟨.polynomial 28, [115, 41, 33, 114, 11, 62, 103], ⟨168, true, (138227/1000000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (138227/1000000)⟩, ⟨479, true, (136939/1000000)⟩, ⟨47, true, (124463/1000000)⟩, ⟨567, true, (165691/1000000)⟩, ⟨456, true, (41831/200000)⟩, ⟨278, true, (68387/500000)⟩, ⟨146, true, (168779/1000000)⟩, ⟨257, true, (51617/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨168, true, (138227/1000000)⟩, ⟨479, true, (136939/1000000)⟩, ⟨47, true, (124463/1000000)⟩, ⟨567, true, (165691/1000000)⟩, ⟨456, true, (41831/200000)⟩, ⟨278, true, (68387/500000)⟩, ⟨146, true, (168779/1000000)⟩, ⟨257, true, (51617/250000)⟩, ⟨36, true, (36631/250000)⟩, ⟨369, true, (59717/500000)⟩, ⟨389, true, (3907/20000)⟩, ⟨78, true, (154263/1000000)⟩, ⟨38, true, (59409/500000)⟩, ⟨189, true, (118077/1000000)⟩, ⟨139, true, (1029/8000)⟩, ⟨15, true, (2973/20000)⟩, ⟨59, true, (144929/1000000)⟩, ⟨356, true, (241003/1000000)⟩, ⟨68, true, (152757/1000000)⟩, ⟨28, true, (3577/31250)⟩, ⟨589, true, (176623/500000)⟩, ⟨346, true, (345727/1000000)⟩, ⟨289, true, (229917/500000)⟩, ⟨279, true, (196747/500000)⟩, ⟨259, true, (17601/50000)⟩, ⟨123, true, (355937/1000000)⟩, ⟨234, true, (70953/200000)⟩, ⟨79, true, (44781/125000)⟩, ⟨49, true, (78243/200000)⟩, ⟨58, true, (710521/1000000)⟩, ⟨57, false, (618227/1000000)⟩, ⟨179, true, (26259/250000)⟩, ⟨127, true, (388653/1000000)⟩, ⟨16, true, (797/6250)⟩, ⟨579, true, (83623/500000)⟩, ⟨67, true, (101551/1000000)⟩, ⟨689, true, (177701/1000000)⟩, ⟨236, true, (169937/1000000)⟩, ⟨169, true, (96811/1000000)⟩, ⟨69, true, (3921/40000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 34, 36, 40, 41, 42, 44, 45, 47, 51, 56, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 72, [29, 38, 20, 33, 16, 0, 61], ⟨156, true, (6121/40000)⟩⟩, ⟨.polynomial 73, [84, 71, 73, 80, 15, 72, 50], ⟨178, true, (1474/15625)⟩⟩, ⟨.polynomial 31, [102, 72, 83, 29, 14, 36, 65], ⟨379, true, (96791/500000)⟩⟩, ⟨.polynomial 33, [11, 42, 12], ⟨39, true, (363983/1000000)⟩⟩, ⟨.polynomial 34, [103, 102, 8], ⟨45, true, (79031/200000)⟩⟩, ⟨.polynomial 35, [7, 16, 78], ⟨48, true, (185863/500000)⟩⟩, ⟨.polynomial 36, [39, 24, 6], ⟨18, true, (52313/125000)⟩⟩, ⟨.polynomial 37, [25, 46, 43], ⟨89, true, (428483/1000000)⟩⟩]
def state51 : List Endpoint := [⟨89, true, (428483/1000000)⟩, ⟨18, true, (52313/125000)⟩, ⟨48, true, (185863/500000)⟩, ⟨45, true, (79031/200000)⟩, ⟨39, true, (363983/1000000)⟩, ⟨379, true, (96791/500000)⟩, ⟨178, true, (1474/15625)⟩, ⟨156, true, (6121/40000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [45, 96, 17], ⟨239, true, (382371/1000000)⟩⟩, ⟨.polynomial 40, [103, 14, 82], ⟨248, true, (161387/500000)⟩⟩, ⟨.polynomial 42, [17, 15, 81], ⟨258, true, (218121/500000)⟩⟩, ⟨.polynomial 76, [96, 8, 12], ⟨349, true, (423521/1000000)⟩⟩, ⟨.polynomial 77, [54, 83, 10], ⟨158, true, (406611/1000000)⟩⟩, ⟨.polynomial 80, [46, 75], ⟨69, true, (24527/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 31, 112, 22, 111, 28, 86], ⟨169, true, (48411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [83, 95, 48, 23, 43, 3, 89], ⟨469, true, (200553/1000000)⟩⟩]
def state52 : List Endpoint := [⟨469, true, (200553/1000000)⟩, ⟨169, true, (48411/500000)⟩, ⟨69, true, (24527/250000)⟩, ⟨158, true, (406611/1000000)⟩, ⟨349, true, (423521/1000000)⟩, ⟨258, true, (218121/500000)⟩, ⟨248, true, (161387/500000)⟩, ⟨239, true, (382371/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 25, 2, 24, 27, 95, 86], ⟨678, true, (25543/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 21, 115, 116, 11, 46], ⟨68, true, (152791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [84, 22, 116, 117, 37, 8, 7], ⟨268, true, (189301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [84, 25, 52, 118, 123, 45, 44], ⟨236, true, (85077/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [85, 26, 53, 119, 60, 114, 52], ⟨267, true, (227/1600)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [51, 24, 56, 119, 33, 102, 100], ⟨368, true, (16309/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 102, 112, 2, 45, 19, 53], ⟨679, true, (79499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 103, 113, 3, 45, 33, 36], ⟨689, true, (89027/500000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (89027/500000)⟩, ⟨679, true, (79499/500000)⟩, ⟨368, true, (16309/125000)⟩, ⟨267, true, (227/1600)⟩, ⟨236, true, (85077/500000)⟩, ⟨268, true, (189301/1000000)⟩, ⟨68, true, (152791/1000000)⟩, ⟨678, true, (25543/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [81, 97, 29, 118, 127, 19, 53], ⟨57, true, (91309/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [82, 98, 30, 119, 126, 124, 7], ⟨67, true, (2539/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [83, 99, 31, 120, 50, 101, 46], ⟨579, true, (83671/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [82, 27, 8, 117, 51, 99, 47], ⟨569, true, (166159/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [82, 4, 116, 9, 130, 21, 125], ⟨16, true, (127559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [82, 106, 111, 114, 54, 124, 121], ⟨127, true, (194389/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [80, 101, 109, 112, 44, 102, 43], ⟨179, true, (52537/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [78, 101, 32, 104, 57, 127, 22], ⟨237, true, (168967/1000000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (168967/1000000)⟩, ⟨179, true, (52537/500000)⟩, ⟨127, true, (194389/500000)⟩, ⟨16, true, (127559/1000000)⟩, ⟨569, true, (166159/1000000)⟩, ⟨579, true, (83671/500000)⟩, ⟨67, true, (2539/25000)⟩, ⟨57, true, (91309/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨237, true, (168967/1000000)⟩, ⟨179, true, (52537/500000)⟩, ⟨127, true, (194389/500000)⟩, ⟨16, true, (127559/1000000)⟩, ⟨569, true, (166159/1000000)⟩, ⟨579, true, (83671/500000)⟩, ⟨67, true, (2539/25000)⟩, ⟨57, true, (91309/250000)⟩, ⟨689, true, (89027/500000)⟩, ⟨679, true, (79499/500000)⟩, ⟨368, true, (16309/125000)⟩, ⟨267, true, (227/1600)⟩, ⟨236, true, (85077/500000)⟩, ⟨268, true, (189301/1000000)⟩, ⟨68, true, (152791/1000000)⟩, ⟨678, true, (25543/250000)⟩, ⟨469, true, (200553/1000000)⟩, ⟨169, true, (48411/500000)⟩, ⟨69, true, (24527/250000)⟩, ⟨158, true, (406611/1000000)⟩, ⟨89, true, (428483/1000000)⟩, ⟨45, true, (79031/200000)⟩, ⟨39, true, (363983/1000000)⟩, ⟨156, true, (6121/40000)⟩, ⟨168, true, (138227/1000000)⟩, ⟨479, true, (136939/1000000)⟩, ⟨47, true, (124463/1000000)⟩, ⟨36, true, (36631/250000)⟩, ⟨369, true, (59717/500000)⟩, ⟨38, true, (59409/500000)⟩, ⟨15, true, (2973/20000)⟩, ⟨59, true, (144929/1000000)⟩, ⟨346, true, (345727/1000000)⟩, ⟨58, true, (710521/1000000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨139, false, (1124424955197/2000000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 28, 31, 32, 33, 34, 40, 41, 44, 47, 48, 53, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [41, 64, 25, 67, 32, 10, 28], ⟨367, true, (76433/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [40, 65, 6, 66, 95, 30, 23], ⟨37, true, (208049/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [41, 66, 7, 67, 59, 33], ⟨57, false, (309099/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [42, 67, 8, 68, 36, 23], ⟨78, true, (154267/1000000)⟩⟩, ⟨.polynomial 48, [10, 19], ⟨58, true, (355291/500000)⟩⟩, ⟨.polynomial 49, [3, 31, 84], ⟨34, true, (53189/125000)⟩⟩, ⟨.polynomial 50, [33, 9, 80], ⟨13, true, (367083/1000000)⟩⟩, ⟨.polynomial 51, [33, 3, 74], ⟨48, true, (37173/100000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (37173/100000)⟩, ⟨13, true, (367083/1000000)⟩, ⟨34, true, (53189/125000)⟩, ⟨58, true, (355291/500000)⟩, ⟨78, true, (154267/1000000)⟩, ⟨57, false, (309099/500000)⟩, ⟨37, true, (208049/1000000)⟩, ⟨367, true, (76433/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 52, [101, 26, 24], ⟨49, true, (391661/1000000)⟩⟩, ⟨.polynomial 53, [12, 23, 33], ⟨18, true, (418577/1000000)⟩⟩, ⟨.polynomial 54, [16, 28, 19], ⟨79, true, (179333/500000)⟩⟩, ⟨.polynomial 55, [25, 29, 19], ⟨89, true, (428953/1000000)⟩⟩, ⟨.polynomial 56, [12, 100, 91], ⟨234, true, (354967/1000000)⟩⟩, ⟨.polynomial 57, [25, 97, 87], ⟨123, true, (178077/500000)⟩⟩, ⟨.polynomial 58, [99, 96, 18], ⟨259, true, (352159/1000000)⟩⟩, ⟨.polynomial 59, [26, 97, 24], ⟨279, true, (393873/1000000)⟩⟩]
def state56 : List Endpoint := [⟨279, true, (393873/1000000)⟩, ⟨259, true, (352159/1000000)⟩, ⟨123, true, (178077/500000)⟩, ⟨234, true, (354967/1000000)⟩, ⟨89, true, (428953/1000000)⟩, ⟨79, true, (179333/500000)⟩, ⟨18, true, (418577/1000000)⟩, ⟨49, true, (391661/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [29, 98, 24], ⟨289, true, (92071/200000)⟩⟩, ⟨.polynomial 61, [96, 16, 52], ⟨346, true, (172999/500000)⟩⟩, ⟨.polynomial 62, [83, 23, 82], ⟨589, true, (176671/500000)⟩⟩, ⟨.polynomial 2, [117, 14, 116, 48, 82], ⟨28, true, (57241/500000)⟩⟩, ⟨.polynomial 4, [113, 15, 12, 112, 80], ⟨68, true, (191/1250)⟩⟩, ⟨.polynomial 64, [102, 95, 3, 98, 67], ⟨356, true, (15073/62500)⟩⟩, ⟨.polynomial 65, [52, 3, 17, 88, 62], ⟨59, true, (72501/500000)⟩⟩, ⟨.polynomial 13, [16, 89, 114, 100, 65], ⟨15, true, (148689/1000000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (148689/1000000)⟩, ⟨59, true, (72501/500000)⟩, ⟨356, true, (15073/62500)⟩, ⟨68, true, (191/1250)⟩, ⟨28, true, (57241/500000)⟩, ⟨589, true, (176671/500000)⟩, ⟨346, true, (172999/500000)⟩, ⟨289, true, (92071/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 13, [17, 90, 115, 101, 82], ⟨139, true, (128659/1000000)⟩⟩, ⟨.polynomial 14, [15, 91, 116, 44, 83], ⟨189, true, (3691/31250)⟩⟩, ⟨.polynomial 16, [6, 101, 21, 116, 76], ⟨38, true, (118831/1000000)⟩⟩, ⟨.polynomial 17, [22, 91, 15, 92, 66], ⟨78, true, (77169/500000)⟩⟩, ⟨.polynomial 66, [118, 9, 11, 103, 78], ⟨389, true, (195537/1000000)⟩⟩, ⟨.polynomial 67, [103, 20, 46, 23, 4, 122, 88], ⟨369, true, (59759/500000)⟩⟩, ⟨.polynomial 68, [17, 33, 110, 125, 16, 123, 82], ⟨36, true, (146593/1000000)⟩⟩, ⟨.polynomial 22, [112, 33, 103, 31, 108, 119, 77], ⟨257, true, (103269/500000)⟩⟩]
def state58 : List Endpoint := [⟨257, true, (103269/500000)⟩, ⟨36, true, (146593/1000000)⟩, ⟨369, true, (59759/500000)⟩, ⟨389, true, (195537/1000000)⟩, ⟨78, true, (77169/500000)⟩, ⟨38, true, (118831/1000000)⟩, ⟨189, true, (3691/31250)⟩, ⟨139, true, (128659/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 23, [112, 114, 106, 119, 14, 115, 85], ⟨146, true, (168813/1000000)⟩⟩, ⟨.polynomial 81, [97, 20, 16, 112, 17, 111, 78], ⟨278, true, (136899/1000000)⟩⟩, ⟨.polynomial 25, [55, 108, 126, 114, 127, 111, 96], ⟨456, true, (52289/250000)⟩⟩, ⟨.polynomial 69, [127, 73, 41, 112, 42, 109, 97], ⟨567, true, (165711/1000000)⟩⟩, ⟨.polynomial 27, [133, 103, 31, 124, 16, 107, 86], ⟨47, true, (15559/125000)⟩⟩, ⟨.polynomial 71, [125, 18, 21, 107, 124, 102, 87], ⟨479, true, (4281/31250)⟩⟩, ⟨.polynomial 28, [113, 41, 33, 112, 11, 61, 101], ⟨168, true, (69137/500000)⟩⟩, ⟨.polynomial 72, [34, 56, 20, 42, 16, 0, 94], ⟨156, true, (15309/100000)⟩⟩]
def state59 : List Endpoint := [⟨156, true, (15309/100000)⟩, ⟨168, true, (69137/500000)⟩, ⟨479, true, (4281/31250)⟩, ⟨47, true, (15559/125000)⟩, ⟨567, true, (165711/1000000)⟩, ⟨456, true, (52289/250000)⟩, ⟨278, true, (136899/1000000)⟩, ⟨146, true, (168813/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨156, true, (15309/100000)⟩, ⟨168, true, (69137/500000)⟩, ⟨479, true, (4281/31250)⟩, ⟨47, true, (15559/125000)⟩, ⟨567, true, (165711/1000000)⟩, ⟨456, true, (52289/250000)⟩, ⟨278, true, (136899/1000000)⟩, ⟨146, true, (168813/1000000)⟩, ⟨257, true, (103269/500000)⟩, ⟨36, true, (146593/1000000)⟩, ⟨369, true, (59759/500000)⟩, ⟨389, true, (195537/1000000)⟩, ⟨78, true, (77169/500000)⟩, ⟨38, true, (118831/1000000)⟩, ⟨189, true, (3691/31250)⟩, ⟨139, true, (128659/1000000)⟩, ⟨15, true, (148689/1000000)⟩, ⟨59, true, (72501/500000)⟩, ⟨356, true, (15073/62500)⟩, ⟨68, true, (191/1250)⟩, ⟨28, true, (57241/500000)⟩, ⟨589, true, (176671/500000)⟩, ⟨346, true, (172999/500000)⟩, ⟨289, true, (92071/200000)⟩, ⟨279, true, (393873/1000000)⟩, ⟨259, true, (352159/1000000)⟩, ⟨123, true, (178077/500000)⟩, ⟨234, true, (354967/1000000)⟩, ⟨79, true, (179333/500000)⟩, ⟨49, true, (391661/1000000)⟩, ⟨58, true, (355291/500000)⟩, ⟨57, false, (309099/500000)⟩, ⟨179, true, (52537/500000)⟩, ⟨127, true, (194389/500000)⟩, ⟨16, true, (127559/1000000)⟩, ⟨579, true, (83671/500000)⟩, ⟨67, true, (2539/25000)⟩, ⟨689, true, (89027/500000)⟩, ⟨236, true, (85077/500000)⟩, ⟨69, true, (24527/250000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨358, false, (11688015619/25000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 35, 37, 41, 42, 43, 45, 46, 48, 52, 58, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 73, [82, 69, 71, 78, 15, 70, 48], ⟨178, true, (94341/1000000)⟩⟩, ⟨.polynomial 31, [100, 70, 81, 29, 14, 36, 63], ⟨379, true, (19373/100000)⟩⟩, ⟨.polynomial 33, [11, 41, 12], ⟨39, true, (364219/1000000)⟩⟩, ⟨.polynomial 34, [101, 100, 8], ⟨45, true, (98789/250000)⟩⟩, ⟨.polynomial 35, [7, 16, 76], ⟨48, true, (37181/100000)⟩⟩, ⟨.polynomial 36, [39, 24, 6], ⟨18, true, (418633/1000000)⟩⟩, ⟨.polynomial 37, [25, 45, 43], ⟨89, true, (214481/500000)⟩⟩, ⟨.polynomial 39, [45, 94, 17], ⟨239, true, (23917/62500)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (23917/62500)⟩, ⟨89, true, (214481/500000)⟩, ⟨18, true, (418633/1000000)⟩, ⟨48, true, (37181/100000)⟩, ⟨45, true, (98789/250000)⟩, ⟨39, true, (364219/1000000)⟩, ⟨379, true, (19373/100000)⟩, ⟨178, true, (94341/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 40, [101, 14, 80], ⟨248, true, (322899/1000000)⟩⟩, ⟨.polynomial 42, [17, 15, 79], ⟨258, true, (436437/1000000)⟩⟩, ⟨.polynomial 76, [94, 8, 12], ⟨349, true, (211861/500000)⟩⟩, ⟨.polynomial 77, [53, 81, 10], ⟨158, true, (50827/125000)⟩⟩, ⟨.polynomial 80, [46, 73], ⟨69, true, (49069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 31, 110, 22, 109, 28, 84], ⟨169, true, (3873/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [81, 93, 48, 23, 43, 3, 87], ⟨469, true, (50169/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [81, 25, 2, 24, 27, 93, 84], ⟨678, true, (10219/100000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (10219/100000)⟩, ⟨469, true, (50169/250000)⟩, ⟨169, true, (3873/40000)⟩, ⟨69, true, (49069/500000)⟩, ⟨158, true, (50827/125000)⟩, ⟨349, true, (211861/500000)⟩, ⟨258, true, (436437/1000000)⟩, ⟨248, true, (322899/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 21, 113, 114, 11, 46], ⟨68, true, (152811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [82, 22, 114, 115, 37, 8, 7], ⟨268, true, (189359/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [82, 25, 52, 116, 121, 45, 44], ⟨236, true, (170229/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [83, 26, 53, 117, 59, 112, 52], ⟨267, true, (141893/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [51, 24, 56, 117, 33, 100, 98], ⟨368, true, (1631/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 100, 110, 2, 45, 19, 53], ⟨679, true, (1591/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 101, 111, 3, 45, 33, 36], ⟨689, true, (8909/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [79, 95, 29, 116, 125, 19, 53], ⟨57, true, (91317/250000)⟩⟩]
def state62 : List Endpoint := [⟨57, true, (91317/250000)⟩, ⟨689, true, (8909/50000)⟩, ⟨679, true, (1591/10000)⟩, ⟨368, true, (1631/12500)⟩, ⟨267, true, (141893/1000000)⟩, ⟨236, true, (170229/1000000)⟩, ⟨268, true, (189359/1000000)⟩, ⟨68, true, (152811/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [80, 96, 30, 117, 124, 122, 7], ⟨67, true, (50781/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [81, 97, 31, 118, 50, 99, 46], ⟨579, true, (1339/8000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [80, 27, 8, 115, 51, 97, 47], ⟨569, true, (2597/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [80, 4, 114, 9, 128, 21, 123], ⟨16, true, (127573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [80, 104, 109, 112, 54, 122, 119], ⟨127, true, (388821/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [78, 99, 107, 110, 44, 100, 43], ⟨179, true, (1642/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [77, 99, 32, 102, 57, 125, 22], ⟨237, true, (169037/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [78, 100, 33, 103, 53, 10, 41], ⟨367, true, (152961/1000000)⟩⟩]
def state63 : List Endpoint := [⟨367, true, (152961/1000000)⟩, ⟨237, true, (169037/1000000)⟩, ⟨179, true, (1642/15625)⟩, ⟨127, true, (388821/1000000)⟩, ⟨16, true, (127573/1000000)⟩, ⟨569, true, (2597/15625)⟩, ⟨579, true, (1339/8000)⟩, ⟨67, true, (50781/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨367, true, (152961/1000000)⟩, ⟨237, true, (169037/1000000)⟩, ⟨179, true, (1642/15625)⟩, ⟨127, true, (388821/1000000)⟩, ⟨16, true, (127573/1000000)⟩, ⟨569, true, (2597/15625)⟩, ⟨579, true, (1339/8000)⟩, ⟨67, true, (50781/500000)⟩, ⟨57, true, (91317/250000)⟩, ⟨689, true, (8909/50000)⟩, ⟨679, true, (1591/10000)⟩, ⟨267, true, (141893/1000000)⟩, ⟨236, true, (170229/1000000)⟩, ⟨268, true, (189359/1000000)⟩, ⟨68, true, (152811/1000000)⟩, ⟨678, true, (10219/100000)⟩, ⟨469, true, (50169/250000)⟩, ⟨169, true, (3873/40000)⟩, ⟨69, true, (49069/500000)⟩, ⟨158, true, (50827/125000)⟩, ⟨89, true, (214481/500000)⟩, ⟨39, true, (364219/1000000)⟩, ⟨156, true, (15309/100000)⟩, ⟨168, true, (69137/500000)⟩, ⟨47, true, (15559/125000)⟩, ⟨456, true, (52289/250000)⟩, ⟨36, true, (146593/1000000)⟩, ⟨38, true, (118831/1000000)⟩, ⟨15, true, (148689/1000000)⟩, ⟨59, true, (72501/500000)⟩, ⟨58, true, (355291/500000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (42353/200000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨158, false, (102247069103/125000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨359, false, (742739/1000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨89, false, (87479/100000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 29, 32, 33, 35, 37, 41, 45, 48, 49, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [36, 59, 6, 60, 89, 27, 21], ⟨37, true, (208091/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [37, 60, 7, 61, 53, 30], ⟨57, false, (154547/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [38, 61, 8, 62, 32, 22], ⟨78, true, (7717/50000)⟩⟩, ⟨.polynomial 48, [10, 18], ⟨58, true, (355301/500000)⟩⟩, ⟨.polynomial 49, [3, 28, 78], ⟨34, true, (425563/1000000)⟩⟩, ⟨.polynomial 50, [31, 9, 74], ⟨13, true, (183583/500000)⟩⟩, ⟨.polynomial 51, [30, 3, 68], ⟨48, true, (92953/250000)⟩⟩, ⟨.polynomial 52, [95, 25, 23], ⟨49, true, (195907/500000)⟩⟩]
def state64 : List Endpoint := [⟨49, true, (195907/500000)⟩, ⟨48, true, (92953/250000)⟩, ⟨13, true, (183583/500000)⟩, ⟨34, true, (425563/1000000)⟩, ⟨58, true, (355301/500000)⟩, ⟨78, true, (7717/50000)⟩, ⟨57, false, (154547/250000)⟩, ⟨37, true, (208091/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [12, 22, 31], ⟨18, true, (209329/500000)⟩⟩, ⟨.polynomial 54, [16, 27, 19], ⟨79, true, (897/2500)⟩⟩, ⟨.polynomial 55, [24, 28, 19], ⟨89, true, (429129/1000000)⟩⟩, ⟨.polynomial 56, [12, 94, 85], ⟨234, true, (355037/1000000)⟩⟩, ⟨.polynomial 57, [24, 91, 81], ⟨123, true, (356229/1000000)⟩⟩, ⟨.polynomial 58, [93, 90, 18], ⟨259, true, (22013/62500)⟩⟩, ⟨.polynomial 59, [25, 91, 24], ⟨279, true, (393993/1000000)⟩⟩, ⟨.polynomial 60, [28, 92, 24], ⟨289, true, (460539/1000000)⟩⟩]
def state65 : List Endpoint := [⟨289, true, (460539/1000000)⟩, ⟨279, true, (393993/1000000)⟩, ⟨259, true, (22013/62500)⟩, ⟨123, true, (356229/1000000)⟩, ⟨234, true, (355037/1000000)⟩, ⟨89, true, (429129/1000000)⟩, ⟨79, true, (897/2500)⟩, ⟨18, true, (209329/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [90, 16, 48], ⟨346, true, (346093/1000000)⟩⟩, ⟨.polynomial 62, [77, 23, 76], ⟨589, true, (2827/8000)⟩⟩, ⟨.polynomial 2, [111, 14, 110, 45, 76], ⟨28, true, (14311/125000)⟩⟩, ⟨.polynomial 4, [107, 15, 12, 106, 74], ⟨68, true, (76407/500000)⟩⟩, ⟨.polynomial 64, [96, 89, 3, 92, 61], ⟨356, true, (120613/500000)⟩⟩, ⟨.polynomial 65, [49, 3, 17, 82, 58], ⟨59, true, (145027/1000000)⟩⟩, ⟨.polynomial 13, [16, 83, 108, 94, 75], ⟨139, true, (128671/1000000)⟩⟩, ⟨.polynomial 14, [14, 84, 109, 42, 76], ⟨189, true, (29531/250000)⟩⟩]
def state66 : List Endpoint := [⟨189, true, (29531/250000)⟩, ⟨139, true, (128671/1000000)⟩, ⟨59, true, (145027/1000000)⟩, ⟨356, true, (120613/500000)⟩, ⟨68, true, (76407/500000)⟩, ⟨28, true, (14311/125000)⟩, ⟨589, true, (2827/8000)⟩, ⟨346, true, (346093/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 16, [5, 94, 20, 109, 69], ⟨38, true, (23767/200000)⟩⟩, ⟨.polynomial 17, [21, 84, 14, 85, 61], ⟨78, true, (30873/200000)⟩⟩, ⟨.polynomial 66, [111, 8, 10, 96, 71], ⟨389, true, (195603/1000000)⟩⟩, ⟨.polynomial 67, [96, 19, 44, 22, 4, 115, 81], ⟨369, true, (119547/1000000)⟩⟩, ⟨.polynomial 68, [16, 32, 103, 118, 15, 116, 75], ⟨36, true, (146617/1000000)⟩⟩, ⟨.polynomial 22, [105, 32, 96, 30, 101, 112, 70], ⟨257, true, (103281/500000)⟩⟩, ⟨.polynomial 23, [105, 107, 99, 112, 13, 108, 78], ⟨146, true, (6753/40000)⟩⟩, ⟨.polynomial 81, [90, 19, 15, 105, 16, 104, 71], ⟨278, true, (136941/1000000)⟩⟩]
def state67 : List Endpoint := [⟨278, true, (136941/1000000)⟩, ⟨146, true, (6753/40000)⟩, ⟨257, true, (103281/500000)⟩, ⟨36, true, (146617/1000000)⟩, ⟨369, true, (119547/1000000)⟩, ⟨389, true, (195603/1000000)⟩, ⟨78, true, (30873/200000)⟩, ⟨38, true, (23767/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 69, [119, 67, 39, 104, 40, 101, 89], ⟨567, true, (165717/1000000)⟩⟩, ⟨.polynomial 27, [125, 95, 29, 116, 14, 99, 78], ⟨47, true, (4979/40000)⟩⟩, ⟨.polynomial 71, [117, 16, 19, 99, 116, 94, 79], ⟨479, true, (137009/1000000)⟩⟩, ⟨.polynomial 28, [105, 39, 31, 104, 10, 57, 93], ⟨168, true, (13829/100000)⟩⟩, ⟨.polynomial 72, [32, 53, 18, 40, 14, 0, 86], ⟨156, true, (19139/125000)⟩⟩, ⟨.polynomial 73, [109, 96, 98, 105, 14, 97, 76], ⟨178, true, (47171/500000)⟩⟩, ⟨.polynomial 31, [127, 97, 108, 28, 13, 44, 90], ⟨379, true, (96889/500000)⟩⟩, ⟨.polynomial 33, [10, 57, 11], ⟨39, true, (182151/500000)⟩⟩]
def state68 : List Endpoint := [⟨39, true, (182151/500000)⟩, ⟨379, true, (96889/500000)⟩, ⟨178, true, (47171/500000)⟩, ⟨156, true, (19139/125000)⟩, ⟨168, true, (13829/100000)⟩, ⟨479, true, (137009/1000000)⟩, ⟨47, true, (4979/40000)⟩, ⟨567, true, (165717/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨39, true, (182151/500000)⟩, ⟨379, true, (96889/500000)⟩, ⟨178, true, (47171/500000)⟩, ⟨156, true, (19139/125000)⟩, ⟨168, true, (13829/100000)⟩, ⟨479, true, (137009/1000000)⟩, ⟨47, true, (4979/40000)⟩, ⟨567, true, (165717/1000000)⟩, ⟨278, true, (136941/1000000)⟩, ⟨146, true, (6753/40000)⟩, ⟨257, true, (103281/500000)⟩, ⟨36, true, (146617/1000000)⟩, ⟨369, true, (119547/1000000)⟩, ⟨389, true, (195603/1000000)⟩, ⟨78, true, (30873/200000)⟩, ⟨38, true, (23767/200000)⟩, ⟨189, true, (29531/250000)⟩, ⟨139, true, (128671/1000000)⟩, ⟨356, true, (120613/500000)⟩, ⟨68, true, (76407/500000)⟩, ⟨28, true, (14311/125000)⟩, ⟨589, true, (2827/8000)⟩, ⟨346, true, (346093/1000000)⟩, ⟨289, true, (460539/1000000)⟩, ⟨279, true, (393993/1000000)⟩, ⟨259, true, (22013/62500)⟩, ⟨123, true, (356229/1000000)⟩, ⟨234, true, (355037/1000000)⟩, ⟨49, true, (195907/500000)⟩, ⟨58, true, (355301/500000)⟩, ⟨57, false, (154547/250000)⟩, ⟨179, true, (1642/15625)⟩, ⟨127, true, (388821/1000000)⟩, ⟨16, true, (127573/1000000)⟩, ⟨67, true, (50781/500000)⟩, ⟨236, true, (170229/1000000)⟩, ⟨456, true, (52289/250000)⟩, ⟨27, true, (73577/500000)⟩, ⟨467, true, (25033/250000)⟩, ⟨157, true, (8771/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨345, false, (11704913863/25000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨128, false, (410106891933/500000000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174463384169/500000000000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (542546786319/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 36, 38, 42, 43, 44, 47, 52, 65, 71, 72, 73, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 35, [6, 14, 64], ⟨48, true, (1162/3125)⟩⟩, ⟨.polynomial 36, [34, 20, 5], ⟨18, true, (418677/1000000)⟩⟩, ⟨.polynomial 39, [37, 81, 14], ⟨239, true, (47847/125000)⟩⟩, ⟨.polynomial 40, [88, 11, 67], ⟨248, true, (322941/1000000)⟩⟩, ⟨.polynomial 42, [14, 12, 66], ⟨258, true, (436503/1000000)⟩⟩, ⟨.polynomial 76, [81, 6, 10], ⟨349, true, (423787/1000000)⟩⟩, ⟨.polynomial 77, [45, 68, 8], ⟨158, true, (406617/1000000)⟩⟩, ⟨.polynomial 80, [40, 60], ⟨69, true, (98149/1000000)⟩⟩]
def state69 : List Endpoint := [⟨69, true, (98149/1000000)⟩, ⟨158, true, (406617/1000000)⟩, ⟨349, true, (423787/1000000)⟩, ⟨258, true, (436503/1000000)⟩, ⟨248, true, (322941/1000000)⟩, ⟨239, true, (47847/125000)⟩, ⟨18, true, (418677/1000000)⟩, ⟨48, true, (1162/3125)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 26, 97, 19, 96, 25, 71], ⟨169, true, (96827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 80, 42, 20, 37, 3, 74], ⟨469, true, (100359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [68, 22, 2, 21, 24, 80, 71], ⟨678, true, (25549/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 47, 100, 101, 10, 40], ⟨68, true, (76409/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [69, 48, 101, 102, 32, 8, 7], ⟨268, true, (189379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [69, 22, 46, 103, 108, 40, 39], ⟨236, true, (34051/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [70, 23, 47, 104, 51, 99, 46], ⟨267, true, (141899/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [45, 22, 49, 104, 30, 87, 85], ⟨368, true, (130483/1000000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (130483/1000000)⟩, ⟨267, true, (141899/1000000)⟩, ⟨236, true, (34051/200000)⟩, ⟨268, true, (189379/1000000)⟩, ⟨68, true, (76409/500000)⟩, ⟨678, true, (25549/250000)⟩, ⟨469, true, (100359/500000)⟩, ⟨169, true, (96827/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 87, 97, 2, 40, 17, 47], ⟨679, true, (79567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 88, 98, 3, 40, 30, 33], ⟨689, true, (7129/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [67, 82, 26, 103, 110, 108, 6], ⟨67, true, (101563/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [68, 83, 27, 104, 44, 85, 40], ⟨579, true, (167387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [67, 24, 7, 101, 45, 83, 41], ⟨569, true, (6649/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [67, 3, 100, 8, 114, 19, 109], ⟨16, true, (63789/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [67, 90, 95, 98, 48, 108, 105], ⟨127, true, (97209/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [65, 84, 28, 87, 50, 110, 20], ⟨237, true, (169061/1000000)⟩⟩]
def state71 : List Endpoint := [⟨237, true, (169061/1000000)⟩, ⟨127, true, (97209/250000)⟩, ⟨16, true, (63789/500000)⟩, ⟨569, true, (6649/40000)⟩, ⟨579, true, (167387/1000000)⟩, ⟨67, true, (101563/1000000)⟩, ⟨689, true, (7129/40000)⟩, ⟨679, true, (79567/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨237, true, (169061/1000000)⟩, ⟨127, true, (97209/250000)⟩, ⟨16, true, (63789/500000)⟩, ⟨569, true, (6649/40000)⟩, ⟨579, true, (167387/1000000)⟩, ⟨67, true, (101563/1000000)⟩, ⟨689, true, (7129/40000)⟩, ⟨679, true, (79567/500000)⟩, ⟨368, true, (130483/1000000)⟩, ⟨267, true, (141899/1000000)⟩, ⟨236, true, (34051/200000)⟩, ⟨268, true, (189379/1000000)⟩, ⟨68, true, (76409/500000)⟩, ⟨678, true, (25549/250000)⟩, ⟨469, true, (100359/500000)⟩, ⟨169, true, (96827/1000000)⟩, ⟨69, true, (98149/1000000)⟩, ⟨158, true, (406617/1000000)⟩, ⟨48, true, (1162/3125)⟩, ⟨39, true, (182151/500000)⟩, ⟨156, true, (19139/125000)⟩, ⟨168, true, (13829/100000)⟩, ⟨479, true, (137009/1000000)⟩, ⟨47, true, (4979/40000)⟩, ⟨36, true, (146617/1000000)⟩, ⟨369, true, (119547/1000000)⟩, ⟨38, true, (23767/200000)⟩, ⟨346, true, (346093/1000000)⟩, ⟨456, true, (52289/250000)⟩, ⟨467, true, (25033/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨349, false, (102680418941/125000000000)⟩, ⟨134, false, (10881678961/12500000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨258, false, (41245233477/50000000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨239, false, (742739/1000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨58, false, (87479/100000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨35, false, (108351/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12945319129/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (233951387601/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 27, 28, 29, 30, 35, 36, 39, 46, 60, 62, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [32, 49, 22, 52, 27, 8, 25], ⟨367, true, (76497/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [32, 50, 5, 51, 78, 27, 20], ⟨37, true, (41621/200000)⟩⟩, ⟨.polynomial 48, [7, 15], ⟨58, true, (710609/1000000)⟩⟩, ⟨.polynomial 49, [1, 26, 67], ⟨34, true, (21279/50000)⟩⟩, ⟨.polynomial 50, [28, 6, 63], ⟨13, true, (73439/200000)⟩⟩, ⟨.polynomial 52, [81, 21, 19], ⟨49, true, (391867/1000000)⟩⟩, ⟨.polynomial 53, [8, 18, 27], ⟨18, true, (209343/500000)⟩⟩, ⟨.polynomial 54, [12, 23, 14], ⟨79, true, (179423/500000)⟩⟩]
def state72 : List Endpoint := [⟨79, true, (179423/500000)⟩, ⟨18, true, (209343/500000)⟩, ⟨49, true, (391867/1000000)⟩, ⟨13, true, (73439/200000)⟩, ⟨34, true, (21279/50000)⟩, ⟨58, true, (710609/1000000)⟩, ⟨37, true, (41621/200000)⟩, ⟨367, true, (76497/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [20, 24, 14], ⟨89, true, (53649/125000)⟩⟩, ⟨.polynomial 56, [9, 81, 73], ⟨234, true, (355061/1000000)⟩⟩, ⟨.polynomial 57, [20, 79, 69], ⟨123, true, (71251/200000)⟩⟩, ⟨.polynomial 58, [81, 78, 14], ⟨259, true, (14089/40000)⟩⟩, ⟨.polynomial 59, [21, 79, 19], ⟨279, true, (394033/1000000)⟩⟩, ⟨.polynomial 60, [24, 80, 19], ⟨289, true, (115151/250000)⟩⟩, ⟨.polynomial 61, [78, 13, 43], ⟨346, true, (173063/500000)⟩⟩, ⟨.polynomial 62, [65, 19, 64], ⟨589, true, (353387/1000000)⟩⟩]
def state73 : List Endpoint := [⟨589, true, (353387/1000000)⟩, ⟨346, true, (173063/500000)⟩, ⟨289, true, (115151/250000)⟩, ⟨279, true, (394033/1000000)⟩, ⟨259, true, (14089/40000)⟩, ⟨123, true, (71251/200000)⟩, ⟨234, true, (355061/1000000)⟩, ⟨89, true, (53649/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 2, [97, 13, 96, 42, 64], ⟨28, true, (11449/100000)⟩⟩, ⟨.polynomial 4, [93, 14, 35, 92, 62], ⟨68, true, (152819/1000000)⟩⟩, ⟨.polynomial 13, [13, 69, 92, 80, 61], ⟨139, true, (5147/40000)⟩⟩, ⟨.polynomial 14, [12, 70, 93, 36, 62], ⟨189, true, (7383/62500)⟩⟩, ⟨.polynomial 16, [3, 80, 17, 93, 56], ⟨38, true, (118837/1000000)⟩⟩, ⟨.polynomial 17, [18, 70, 12, 71, 52], ⟨78, true, (77187/500000)⟩⟩, ⟨.polynomial 66, [95, 6, 8, 82, 58], ⟨389, true, (97813/500000)⟩⟩, ⟨.polynomial 67, [82, 17, 38, 19, 4, 99, 67], ⟨369, true, (119557/1000000)⟩⟩]
def state74 : List Endpoint := [⟨369, true, (119557/1000000)⟩, ⟨389, true, (97813/500000)⟩, ⟨78, true, (77187/500000)⟩, ⟨38, true, (118837/1000000)⟩, ⟨189, true, (7383/62500)⟩, ⟨139, true, (5147/40000)⟩, ⟨68, true, (152819/1000000)⟩, ⟨28, true, (11449/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 68, [14, 26, 89, 102, 13, 100, 62], ⟨36, true, (1173/8000)⟩⟩, ⟨.polynomial 22, [91, 26, 82, 25, 87, 97, 59], ⟨257, true, (206571/1000000)⟩⟩, ⟨.polynomial 23, [91, 93, 85, 97, 11, 94, 65], ⟨146, true, (168829/1000000)⟩⟩, ⟨.polynomial 81, [76, 17, 13, 91, 14, 90, 60], ⟨278, true, (34239/250000)⟩⟩, ⟨.polynomial 27, [108, 80, 25, 100, 11, 84, 64], ⟨47, true, (31119/250000)⟩⟩, ⟨.polynomial 71, [101, 13, 16, 84, 100, 79, 65], ⟨479, true, (27403/200000)⟩⟩, ⟨.polynomial 28, [90, 32, 27, 89, 9, 50, 78], ⟨168, true, (17287/125000)⟩⟩, ⟨.polynomial 31, [108, 80, 91, 23, 10, 35, 73], ⟨379, true, (38759/200000)⟩⟩]
def state75 : List Endpoint := [⟨379, true, (38759/200000)⟩, ⟨168, true, (17287/125000)⟩, ⟨479, true, (27403/200000)⟩, ⟨47, true, (31119/250000)⟩, ⟨278, true, (34239/250000)⟩, ⟨146, true, (168829/1000000)⟩, ⟨257, true, (206571/1000000)⟩, ⟨36, true, (1173/8000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨379, true, (38759/200000)⟩, ⟨168, true, (17287/125000)⟩, ⟨479, true, (27403/200000)⟩, ⟨47, true, (31119/250000)⟩, ⟨278, true, (34239/250000)⟩, ⟨146, true, (168829/1000000)⟩, ⟨257, true, (206571/1000000)⟩, ⟨36, true, (1173/8000)⟩, ⟨369, true, (119557/1000000)⟩, ⟨389, true, (97813/500000)⟩, ⟨78, true, (77187/500000)⟩, ⟨38, true, (118837/1000000)⟩, ⟨189, true, (7383/62500)⟩, ⟨68, true, (152819/1000000)⟩, ⟨28, true, (11449/100000)⟩, ⟨589, true, (353387/1000000)⟩, ⟨289, true, (115151/250000)⟩, ⟨259, true, (14089/40000)⟩, ⟨123, true, (71251/200000)⟩, ⟨234, true, (355061/1000000)⟩, ⟨49, true, (391867/1000000)⟩, ⟨58, true, (710609/1000000)⟩, ⟨16, true, (63789/500000)⟩, ⟨236, true, (34051/200000)⟩, ⟨169, true, (96827/1000000)⟩, ⟨69, true, (98149/1000000)⟩, ⟨456, true, (52289/250000)⟩, ⟨467, true, (25033/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨248, false, (324794338869/500000000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨123, false, (64974064981/100000000000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨45, false, (65873597053/100000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨13, false, (4060887129/6250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 26, 29, 34, 42, 47, 48, 60, 61, 62, 63, 64, 67, 69, 70, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 104, 105, 106, 107, 108, 109, 110, 111, 113] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 33, [7, 25, 8], ⟨39, true, (364331/1000000)⟩⟩, ⟨.polynomial 35, [4, 11, 45], ⟨48, true, (7437/20000)⟩⟩, ⟨.polynomial 36, [24, 15, 3], ⟨18, true, (418693/1000000)⟩⟩, ⟨.polynomial 39, [26, 59, 11], ⟨239, true, (95703/250000)⟩⟩, ⟨.polynomial 40, [62, 8, 48], ⟨248, true, (80739/250000)⟩⟩, ⟨.polynomial 42, [11, 9, 47], ⟨258, true, (436527/1000000)⟩⟩, ⟨.polynomial 76, [59, 6, 8], ⟨349, true, (42381/100000)⟩⟩, ⟨.polynomial 80, [29, 42], ⟨69, true, (98153/1000000)⟩⟩]
def state76 : List Endpoint := [⟨69, true, (98153/1000000)⟩, ⟨349, true, (42381/100000)⟩, ⟨258, true, (436527/1000000)⟩, ⟨248, true, (80739/250000)⟩, ⟨239, true, (95703/250000)⟩, ⟨18, true, (418693/1000000)⟩, ⟨48, true, (7437/20000)⟩, ⟨39, true, (364331/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [48, 56, 30, 15, 28, 1, 53], ⟨469, true, (200733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [48, 17, 1, 16, 19, 56, 50], ⟨678, true, (51099/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [48, 36, 71, 72, 8, 31], ⟨68, true, (7641/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [49, 37, 72, 73, 25, 6, 5], ⟨268, true, (94693/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [49, 17, 34, 74, 78, 31, 30], ⟨236, true, (21283/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [47, 61, 70, 0, 29, 22, 25], ⟨689, true, (557/3125)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [46, 58, 18, 72, 78, 76, 3], ⟨67, true, (25391/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [47, 59, 19, 73, 32, 61, 30], ⟨579, true, (167391/1000000)⟩⟩]
def state77 : List Endpoint := [⟨579, true, (167391/1000000)⟩, ⟨67, true, (25391/250000)⟩, ⟨689, true, (557/3125)⟩, ⟨236, true, (21283/125000)⟩, ⟨268, true, (94693/500000)⟩, ⟨68, true, (7641/50000)⟩, ⟨678, true, (51099/500000)⟩, ⟨469, true, (200733/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨579, true, (167391/1000000)⟩, ⟨67, true, (25391/250000)⟩, ⟨689, true, (557/3125)⟩, ⟨236, true, (21283/125000)⟩, ⟨268, true, (94693/500000)⟩, ⟨68, true, (7641/50000)⟩, ⟨678, true, (51099/500000)⟩, ⟨469, true, (200733/1000000)⟩, ⟨69, true, (98153/1000000)⟩, ⟨239, true, (95703/250000)⟩, ⟨18, true, (418693/1000000)⟩, ⟨39, true, (364331/1000000)⟩, ⟨479, true, (27403/200000)⟩, ⟨47, true, (31119/250000)⟩, ⟨36, true, (1173/8000)⟩, ⟨38, true, (118837/1000000)⟩, ⟨234, true, (355061/1000000)⟩, ⟨169, true, (96827/1000000)⟩, ⟨467, true, (25033/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (68664948493/100000000000)⟩, ⟨489, false, (337350548497/500000000000)⟩, ⟨289, false, (875931/1000000)⟩, ⟨124, false, (436899840621/500000000000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨15, false, (4060887129/6250000000)⟩, ⟨14, false, (37479/50000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (10635819073/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66789594423/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106496035617/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 18, 19, 23, 27, 35, 40, 43, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [22, 2, 41, 4, 49, 10, 45], ⟨16, true, (127579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [22, 29, 13, 32, 17, 45, 10], ⟨237, true, (169069/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [22, 30, 2, 31, 49, 17, 13], ⟨37, true, (20811/100000)⟩⟩, ⟨.polynomial 48, [4, 9], ⟨58, true, (177653/250000)⟩⟩, ⟨.polynomial 49, [1, 17, 42], ⟨34, true, (212793/500000)⟩⟩, ⟨.polynomial 50, [19, 4, 38], ⟨13, true, (91801/250000)⟩⟩, ⟨.polynomial 52, [52, 14, 13], ⟨49, true, (195943/500000)⟩⟩, ⟨.polynomial 55, [12, 15, 9], ⟨89, true, (429213/1000000)⟩⟩]
def state78 : List Endpoint := [⟨89, true, (429213/1000000)⟩, ⟨49, true, (195943/500000)⟩, ⟨13, true, (91801/250000)⟩, ⟨34, true, (212793/500000)⟩, ⟨58, true, (177653/250000)⟩, ⟨37, true, (20811/100000)⟩, ⟨237, true, (169069/1000000)⟩, ⟨16, true, (127579/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 56, [6, 51, 46], ⟨234, true, (355069/1000000)⟩⟩, ⟨.polynomial 57, [12, 51, 42], ⟨123, true, (44533/125000)⟩⟩, ⟨.polynomial 82, [28, 41, 16], ⟨468, true, (29533/100000)⟩⟩, ⟨.polynomial 13, [5, 41, 56, 47, 36], ⟨139, true, (32169/250000)⟩⟩, ⟨.polynomial 17, [8, 40, 4, 41, 32], ⟨78, true, (77189/500000)⟩⟩, ⟨.polynomial 67, [46, 6, 30, 8, 1, 59, 39], ⟨369, true, (2989/25000)⟩⟩, ⟨.polynomial 68, [5, 13, 53, 62, 4, 60, 37], ⟨36, true, (146627/1000000)⟩⟩, ⟨.polynomial 35, [28, 2, 46], ⟨48, true, (185927/500000)⟩⟩]
def state79 : List Endpoint := [⟨48, true, (185927/500000)⟩, ⟨36, true, (146627/1000000)⟩, ⟨369, true, (2989/25000)⟩, ⟨78, true, (77189/500000)⟩, ⟨139, true, (32169/250000)⟩, ⟨468, true, (29533/100000)⟩, ⟨123, true, (44533/125000)⟩, ⟨234, true, (355069/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨48, true, (185927/500000)⟩, ⟨36, true, (146627/1000000)⟩, ⟨369, true, (2989/25000)⟩, ⟨78, true, (77189/500000)⟩, ⟨468, true, (29533/100000)⟩, ⟨234, true, (355069/1000000)⟩, ⟨58, true, (177653/250000)⟩, ⟨16, true, (127579/1000000)⟩, ⟨467, true, (25033/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨19, false, (4718868453/20000000000)⟩, ⟨39, false, (159537401799/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 5, 7, 12, 15, 34, 35, 40, 43, 44, 46, 47, 48, 49, 50, 51, 53, 56, 57, 59, 60, 61, 62, 65, 66] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 80, [7, 10], ⟨69, true, (49077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [12, 3, 0, 2, 4, 16, 13], ⟨678, true, (102199/1000000)⟩⟩]
def state80 : List Endpoint := [⟨678, true, (102199/1000000)⟩, ⟨69, true, (49077/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-177653/250000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-355069/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-77189/500000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor21 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor22 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-185927/500000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-29533/100000),[])]
def factor31 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-102199/1000000),[])]
def factor32 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-25033/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (177653/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((177653/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (355069/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((355069/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (77189/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((77189/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (185927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((185927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (29533/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((29533/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (102199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((102199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (25033/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((25033/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12819/100000),(409231/1000000)), ((63853/500000),(395961/1000000)), ((158217/250000),(213099/250000)), ((268213/500000),(387327/500000)), ((533429/1000000),(387327/500000)), ((635859/1000000),(107053/125000)), ((109957/500000),(438717/1000000)), ((153643/500000),(264597/500000)), ((167431/250000),(214549/250000)), ((17849/62500),(274083/500000)), ((1739/2000),1), ((12819/100000),(40441/100000)), ((63853/500000),(125907/400000)), ((201779/250000),1)]

def box0 : Box := [((12521/100000),(434391/1000000)), ((124069/1000000),(22859/50000)), ((533697/1000000),(866263/1000000)), ((132909/250000),(108351/125000)), ((106319/200000),(108351/125000)), ((552073/1000000),(87479/100000)), ((217057/1000000),(91311/200000)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((101473/125000),1), ((12521/100000),(434051/1000000)), ((124069/1000000),(125907/400000)), ((72321/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(434051/1000000)⟩, ⟨1,1,false,(22859/50000)⟩, ⟨1,2,true,(533697/1000000)⟩, ⟨2,2,false,(866263/1000000)⟩, ⟨2,10,true,(101473/125000)⟩, ⟨3,13,true,(72321/100000)⟩, ⟨4,5,true,(552073/1000000)⟩, ⟨4,6,false,(91311/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12521/100000),(21703/50000)), ((124069/1000000),(22859/50000)), ((533697/1000000),(866263/1000000)), ((132909/250000),(108351/125000)), ((106319/200000),(108351/125000)), ((552073/1000000),(87479/100000)), ((217069/1000000),(91311/200000)), ((306427/1000000),(548239/1000000)), ((312679/500000),(218649/250000)), ((69897/250000),(318269/500000)), ((101473/125000),1), ((12521/100000),(434051/1000000)), ((124069/1000000),(125907/400000)), ((72321/100000),1)]
def cutGroup1 : List Cut := [⟨4,7,false,(548239/1000000)⟩, ⟨5,8,false,(218649/250000)⟩, ⟨6,9,true,(69897/250000)⟩, ⟨7,0,false,(21703/50000)⟩, ⟨7,7,true,(306427/1000000)⟩, ⟨8,9,false,(318269/500000)⟩, ⟨9,6,true,(217069/1000000)⟩, ⟨10,8,true,(312679/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15663/125000),(21703/50000)), ((1241/10000),(22859/50000)), ((9682/15625),(866263/1000000)), ((132909/250000),(108351/125000)), ((106319/200000),(866263/1000000)), ((7821/12500),(109337/125000)), ((217069/1000000),(91311/200000)), ((306427/1000000),(548239/1000000)), ((312679/500000),(218649/250000)), ((69897/250000),(318269/500000)), ((101473/125000),1), ((15663/125000),(434051/1000000)), ((1241/10000),(125907/400000)), ((72321/100000),1)]
def cutGroup2 : List Cut := [⟨11,4,false,(866263/1000000)⟩, ⟨12,0,true,(15663/125000)⟩, ⟨13,11,true,(15663/125000)⟩, ⟨14,5,false,(109337/125000)⟩, ⟨15,12,true,(1241/10000)⟩, ⟨16,1,true,(1241/10000)⟩, ⟨17,2,true,(9682/15625)⟩, ⟨17,5,true,(7821/12500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15663/125000),(21703/50000)), ((1241/10000),(228189/500000)), ((9682/15625),(866169/1000000)), ((531747/1000000),(866263/1000000)), ((132909/250000),(865737/1000000)), ((7821/12500),(109337/125000)), ((217069/1000000),(91311/200000)), ((306427/1000000),(548239/1000000)), ((312679/500000),(218649/250000)), ((69897/250000),(318269/500000)), ((172091/200000),1), ((15663/125000),(54243/125000)), ((1241/10000),(125907/400000)), ((72321/100000),1)]
def cutGroup3 : List Cut := [⟨18,3,false,(866263/1000000)⟩, ⟨18,4,true,(132909/250000)⟩, ⟨19,3,true,(531747/1000000)⟩, ⟨20,4,false,(865737/1000000)⟩, ⟨0,11,false,(54243/125000)⟩, ⟨1,1,false,(228189/500000)⟩, ⟨2,2,false,(866169/1000000)⟩, ⟨2,10,true,(172091/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15663/125000),(21703/50000)), ((1241/10000),(228189/500000)), ((9682/15625),(866169/1000000)), ((531747/1000000),(866263/1000000)), ((132909/250000),(156327/200000)), ((7821/12500),(858563/1000000)), ((217069/1000000),(448707/1000000)), ((306427/1000000),(536031/1000000)), ((312679/500000),(874487/1000000)), ((139841/500000),(318269/500000)), ((172091/200000),1), ((15663/125000),(54243/125000)), ((1241/10000),(125907/400000)), ((201023/250000),1)]
def cutGroup4 : List Cut := [⟨21,4,false,(3241/4000)⟩, ⟨22,4,false,(156327/200000)⟩, ⟨3,5,false,(858563/1000000)⟩, ⟨3,13,true,(201023/250000)⟩, ⟨4,6,false,(448707/1000000)⟩, ⟨4,7,false,(536031/1000000)⟩, ⟨5,8,false,(874487/1000000)⟩, ⟨6,9,true,(139841/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5013/40000),(83687/200000)), ((1241/10000),(228189/500000)), ((9682/15625),(866169/1000000)), ((531747/1000000),(858563/1000000)), ((132909/250000),(156327/200000)), ((7821/12500),(858563/1000000)), ((2171/10000),(448707/1000000)), ((30653/100000),(536031/1000000)), ((164169/250000),(874487/1000000)), ((139841/500000),(127191/200000)), ((172091/200000),1), ((5013/40000),(54243/125000)), ((1241/10000),(125907/400000)), ((201023/250000),1)]
def cutGroup5 : List Cut := [⟨7,0,false,(83687/200000)⟩, ⟨7,7,true,(30653/100000)⟩, ⟨8,9,false,(127191/200000)⟩, ⟨9,6,true,(2171/10000)⟩, ⟨10,8,true,(164169/250000)⟩, ⟨23,3,false,(858563/1000000)⟩, ⟨12,0,true,(5013/40000)⟩, ⟨13,11,true,(5013/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((5013/40000),(83687/200000)), ((63417/500000),(202053/500000)), ((157823/250000),(866169/1000000)), ((533429/1000000),(156327/200000)), ((531747/1000000),(156327/200000)), ((156437/250000),(858563/1000000)), ((2171/10000),(448707/1000000)), ((30653/100000),(536031/1000000)), ((164169/250000),(874487/1000000)), ((139841/500000),(127191/200000)), ((172091/200000),1), ((5013/40000),(54243/125000)), ((63417/500000),(125907/400000)), ((201023/250000),1)]
def cutGroup6 : List Cut := [⟨15,12,true,(63417/500000)⟩, ⟨16,1,true,(63417/500000)⟩, ⟨17,2,true,(157823/250000)⟩, ⟨17,5,true,(156437/250000)⟩, ⟨18,3,false,(156327/200000)⟩, ⟨18,4,true,(531747/1000000)⟩, ⟨19,1,false,(202053/500000)⟩, ⟨19,3,true,(533429/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31447/250000),(83687/200000)), ((63457/500000),(202053/500000)), ((157823/250000),(213099/250000)), ((533429/1000000),(156327/200000)), ((531747/1000000),(156327/200000)), ((156437/250000),(858563/1000000)), ((2171/10000),(448707/1000000)), ((30653/100000),(536031/1000000)), ((164169/250000),(874487/1000000)), ((139841/500000),(127191/200000)), ((1739/2000),1), ((62901/500000),(409781/1000000)), ((63457/500000),(125907/400000)), ((201023/250000),1)]
def cutGroup7 : List Cut := [⟨24,0,true,(31447/250000)⟩, ⟨25,1,true,(63457/500000)⟩, ⟨26,11,false,(409781/1000000)⟩, ⟨27,12,true,(63457/500000)⟩, ⟨28,11,true,(62901/500000)⟩, ⟨29,2,false,(214549/250000)⟩, ⟨2,2,false,(213099/250000)⟩, ⟨2,10,true,(1739/2000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31447/250000),(83687/200000)), ((63457/500000),(202053/500000)), ((157823/250000),(213099/250000)), ((533429/1000000),(156327/200000)), ((531747/1000000),(387327/500000)), ((156437/250000),(107053/125000)), ((2171/10000),(438717/1000000)), ((30653/100000),(264597/500000)), ((164169/250000),(214549/250000)), ((11207/40000),(127191/200000)), ((1739/2000),1), ((62901/500000),(40441/100000)), ((63457/500000),(125907/400000)), ((201779/250000),1)]
def cutGroup8 : List Cut := [⟨22,4,false,(387327/500000)⟩, ⟨3,5,false,(107053/125000)⟩, ⟨3,13,true,(201779/250000)⟩, ⟨30,11,false,(40441/100000)⟩, ⟨4,6,false,(438717/1000000)⟩, ⟨4,7,false,(264597/500000)⟩, ⟨5,8,false,(214549/250000)⟩, ⟨6,9,true,(11207/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((12819/100000),(409231/1000000)), ((63457/500000),(202053/500000)), ((157823/250000),(213099/250000)), ((533429/1000000),(156327/200000)), ((531747/1000000),(387327/500000)), ((156437/250000),(107053/125000)), ((109957/500000),(438717/1000000)), ((153643/500000),(264597/500000)), ((167431/250000),(214549/250000)), ((17849/62500),(274083/500000)), ((1739/2000),1), ((62901/500000),(40441/100000)), ((63457/500000),(125907/400000)), ((201779/250000),1)]
def cutGroup9 : List Cut := [⟨31,9,true,(17849/62500)⟩, ⟨32,9,false,(608013/1000000)⟩, ⟨7,0,false,(409231/1000000)⟩, ⟨7,7,true,(153643/500000)⟩, ⟨8,9,false,(274083/500000)⟩, ⟨9,6,true,(109957/500000)⟩, ⟨10,8,true,(167431/250000)⟩, ⟨12,0,true,(12819/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((12819/100000),(409231/1000000)), ((63853/500000),(395961/1000000)), ((158217/250000),(213099/250000)), ((533429/1000000),(387327/500000)), ((533429/1000000),(387327/500000)), ((635859/1000000),(107053/125000)), ((109957/500000),(438717/1000000)), ((153643/500000),(264597/500000)), ((167431/250000),(214549/250000)), ((17849/62500),(274083/500000)), ((1739/2000),1), ((12819/100000),(40441/100000)), ((63853/500000),(125907/400000)), ((201779/250000),1)]
def cutGroup10 : List Cut := [⟨13,11,true,(12819/100000)⟩, ⟨15,12,true,(63853/500000)⟩, ⟨16,1,true,(63853/500000)⟩, ⟨17,2,true,(158217/250000)⟩, ⟨17,5,true,(635859/1000000)⟩, ⟨18,3,false,(387327/500000)⟩, ⟨18,4,true,(533429/1000000)⟩, ⟨19,1,false,(395961/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,3,true,(268213/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10542225877/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-32316999017/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-11541152897/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-89096364451/400000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-2711781889/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-33088186481/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-287154793641/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-51083476287/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((20893240801/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-61036515503/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-70764238917/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((3641737807/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15688929671/100000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-70360483/2500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-107316881653/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2496291059/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨349, false, (189614440987/250000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨289, false, (436147/500000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨235, false, (72469/100000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨48, false, (10101/15625)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨25, false, (550933915083/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (98798700191/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (130295024853/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (15688929671/100000000000)⟩, ⟨456, true, (90898154039/500000000000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨349, true, (81506291161/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (392609098289/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (173288339063/500000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (22292241/200000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨34, true, (24159343803/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (22540523327/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (37967585859/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((37967585859/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (378704410763/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((378704410763/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (74164290177/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((74164290177/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1021080159237/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1021080159237/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (82742898491/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((82742898491/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (40734612599/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((40734612599/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (189614440987/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((189614440987/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (20116859591/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((20116859591/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (222081409553/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((222081409553/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (436147/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((436147/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (199674775029/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((199674775029/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (161737/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((161737/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (82028436863/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((82028436863/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (90035346729/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((90035346729/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (4405520847/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((4405520847/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (42299074019/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((42299074019/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (72469/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((72469/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (7758023857/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((7758023857/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (72469/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((72469/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (28069200363/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((28069200363/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87181/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87181/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87181/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87181/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (141032345259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((141032345259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (10101/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((10101/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (364117/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((364117/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (163511269689/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((163511269689/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (156695480517/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((156695480517/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (77592968583/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((77592968583/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (42121512651/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((42121512651/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (180179025877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((180179025877/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (550933915083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((550933915083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (98798700191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-98798700191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (130295024853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-130295024853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (15688929671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15688929671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (90898154039/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-90898154039/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (18719448933/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-18719448933/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (68463256733/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-68463256733/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81506291161/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81506291161/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (137775677133/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-137775677133/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (392609098289/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-392609098289/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (385688621057/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-385688621057/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (106216769191/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-106216769191/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (596487409887/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-596487409887/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (155341476389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-155341476389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (173288339063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-173288339063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (22292241/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-22292241/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (592174478591/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-592174478591/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (24159343803/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-24159343803/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (22540523327/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-22540523327/125000000000))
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
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,7⟩
def clause : Clause := [[(1,[234, 457]), (-1,[245, 347]), (-1,[247, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (-1,[457, 28]), (1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (-1,[347, 289]), (-1,[247, 389]), (1,[237, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [[(1,[34, 457]), (-1,[45, 347]), (-1,[47, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [[(1,[158, 69]), (-1,[189, 56]), (-1,[589, 16]), (-1,[159, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 6 0 3 4 9
def clause : Clause := [[(-1,[34, 169]), (-1,[349, 16]), (-1,[49, 136]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 75, 41], ⟨45, true, (91949/250000)⟩⟩, ⟨.polynomial 1, [78, 71, 41], ⟨49, true, (342889/1000000)⟩⟩, ⟨.polynomial 2, [40, 38, 35], ⟨158, true, (44659/100000)⟩⟩, ⟨.polynomial 3, [39, 38, 34], ⟨589, true, (142399/500000)⟩⟩, ⟨.polynomial 4, [90, 78, 88, 82, 32], ⟨28, true, (14191/125000)⟩⟩, ⟨.polynomial 5, [86, 80, 85, 82, 30], ⟨36, true, (69583/500000)⟩⟩, ⟨.polynomial 6, [83, 80, 82, 81, 31], ⟨68, true, (8647/62500)⟩⟩, ⟨.polynomial 7, [88, 53, 87, 57, 15], ⟨37, true, (204927/1000000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (204927/1000000)⟩, ⟨68, true, (8647/62500)⟩, ⟨36, true, (69583/500000)⟩, ⟨28, true, (14191/125000)⟩, ⟨589, true, (142399/500000)⟩, ⟨158, true, (44659/100000)⟩, ⟨49, true, (342889/1000000)⟩, ⟨45, true, (91949/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 55, 74, 61, 15], ⟨235, true, (143319/500000)⟩⟩, ⟨.polynomial 9, [62, 53, 60, 56, 16], ⟨356, true, (55537/250000)⟩⟩, ⟨.polynomial 10, [62, 56, 60, 57, 18], ⟨137, true, (230071/1000000)⟩⟩, ⟨.polynomial 11, [75, 61, 73, 64, 30], ⟨457, true, (12211/125000)⟩⟩, ⟨.polynomial 12, [75, 62, 74, 64, 31], ⟨147, true, (5941/31250)⟩⟩, ⟨.polynomial 13, [75, 61, 74, 63, 32], ⟨479, true, (38873/250000)⟩⟩, ⟨.polynomial 14, [61, 10, 59, 51, 15], ⟨359, true, (240203/1000000)⟩⟩, ⟨.polynomial 15, [94, 52, 86, 62, 18], ⟨15, true, (2353/15625)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (2353/15625)⟩, ⟨359, true, (240203/1000000)⟩, ⟨479, true, (38873/250000)⟩, ⟨147, true, (5941/31250)⟩, ⟨457, true, (12211/125000)⟩, ⟨137, true, (230071/1000000)⟩, ⟨356, true, (55537/250000)⟩, ⟨235, true, (143319/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [95, 53, 87, 63, 38], ⟨139, true, (136287/1000000)⟩⟩, ⟨.polynomial 16, [89, 54, 88, 14, 39], ⟨189, true, (119617/1000000)⟩⟩, ⟨.polynomial 17, [78, 62, 75, 65, 35], ⟨156, true, (17483/125000)⟩⟩, ⟨.polynomial 18, [82, 56, 75, 61, 32], ⟨149, true, (20237/200000)⟩⟩, ⟨.polynomial 19, [15, 65, 94, 85, 32], ⟨38, true, (7331/62500)⟩⟩, ⟨.polynomial 20, [95, 52, 89, 57, 21], ⟨78, true, (159303/1000000)⟩⟩, ⟨.polynomial 21, [87, 18, 76, 67, 34], ⟨389, true, (6633/40000)⟩⟩, ⟨.polynomial 22, [89, 100, 67, 108, 80, 104, 47], ⟨236, true, (108023/1000000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (108023/1000000)⟩, ⟨389, true, (6633/40000)⟩, ⟨78, true, (159303/1000000)⟩, ⟨38, true, (7331/62500)⟩, ⟨149, true, (20237/200000)⟩, ⟨156, true, (17483/125000)⟩, ⟨189, true, (119617/1000000)⟩, ⟨139, true, (136287/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [68, 22, 58, 105, 7, 101, 48], ⟨369, true, (55279/500000)⟩⟩, ⟨.polynomial 24, [89, 3, 13, 20, 87, 99, 48], ⟨257, true, (193553/1000000)⟩⟩, ⟨.polynomial 25, [62, 87, 57, 90, 22, 88, 40], ⟨579, true, (92897/500000)⟩⟩, ⟨.polynomial 26, [58, 79, 9, 77, 59, 76, 33], ⟨178, true, (18729/200000)⟩⟩, ⟨.polynomial 27, [27, 72, 103, 80, 105, 75, 55], ⟨456, true, (219727/1000000)⟩⟩, ⟨.polynomial 28, [88, 12, 84, 76, 87, 73, 46], ⟨569, true, (144299/1000000)⟩⟩, ⟨.polynomial 29, [116, 18, 110, 92, 114, 80, 48], ⟨47, true, (62167/500000)⟩⟩, ⟨.polynomial 30, [76, 104, 105, 75, 10, 12, 59], ⟨168, true, (15861/125000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (15861/125000)⟩, ⟨47, true, (62167/500000)⟩, ⟨569, true, (144299/1000000)⟩, ⟨456, true, (219727/1000000)⟩, ⟨178, true, (18729/200000)⟩, ⟨579, true, (92897/500000)⟩, ⟨257, true, (193553/1000000)⟩, ⟨369, true, (55279/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [77, 102, 106, 7, 11, 2, 60], ⟨689, true, (14197/100000)⟩⟩, ⟨.polynomial 32, [100, 5, 96, 76, 99, 72, 40], ⟨278, true, (133653/1000000)⟩⟩, ⟨.polynomial 33, [81, 65, 71, 77, 17, 70, 38], ⟨178, true, (109163/1000000)⟩⟩, ⟨.polynomial 34, [115, 66, 80, 104, 14, 8, 56], ⟨379, true, (177453/1000000)⟩⟩, ⟨.polynomial 35, [103, 67, 86, 90, 98, 13, 38], ⟨237, true, (2051/15625)⟩⟩, ⟨.polynomial 36, [29, 6, 87], ⟨34, true, (422261/1000000)⟩⟩, ⟨.polynomial 37, [32, 111, 82], ⟨13, true, (162583/500000)⟩⟩, ⟨.polynomial 38, [33, 109, 14], ⟨39, true, (85681/250000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (85681/250000)⟩, ⟨13, true, (162583/500000)⟩, ⟨34, true, (422261/1000000)⟩, ⟨237, true, (2051/15625)⟩, ⟨379, true, (177453/1000000)⟩, ⟨178, true, (109163/1000000)⟩, ⟨278, true, (133653/1000000)⟩, ⟨689, true, (14197/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [117, 115, 11], ⟨45, true, (405727/1000000)⟩⟩, ⟨.polynomial 40, [10, 19, 80], ⟨48, true, (376637/1000000)⟩⟩, ⟨.polynomial 41, [35, 112, 9], ⟨89, true, (186661/500000)⟩⟩, ⟨.polynomial 42, [6, 105, 93], ⟨234, true, (19829/62500)⟩⟩, ⟨.polynomial 43, [20, 99, 19], ⟨239, true, (311581/1000000)⟩⟩, ⟨.polynomial 44, [107, 11, 84], ⟨248, true, (319653/1000000)⟩⟩, ⟨.polynomial 45, [105, 101, 16], ⟨259, true, (330299/1000000)⟩⟩, ⟨.polynomial 46, [21, 13, 83], ⟨258, true, (210103/500000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (210103/500000)⟩, ⟨259, true, (330299/1000000)⟩, ⟨248, true, (319653/1000000)⟩, ⟨239, true, (311581/1000000)⟩, ⟨234, true, (19829/62500)⟩, ⟨89, true, (186661/500000)⟩, ⟨48, true, (376637/1000000)⟩, ⟨45, true, (405727/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨258, true, (210103/500000)⟩, ⟨259, true, (330299/1000000)⟩, ⟨248, true, (319653/1000000)⟩, ⟨239, true, (311581/1000000)⟩, ⟨234, true, (19829/62500)⟩, ⟨89, true, (186661/500000)⟩, ⟨48, true, (376637/1000000)⟩, ⟨45, true, (405727/1000000)⟩, ⟨39, true, (85681/250000)⟩, ⟨13, true, (162583/500000)⟩, ⟨34, true, (422261/1000000)⟩, ⟨379, true, (177453/1000000)⟩, ⟨178, true, (109163/1000000)⟩, ⟨278, true, (133653/1000000)⟩, ⟨168, true, (15861/125000)⟩, ⟨47, true, (62167/500000)⟩, ⟨579, true, (92897/500000)⟩, ⟨369, true, (55279/500000)⟩, ⟨389, true, (6633/40000)⟩, ⟨78, true, (159303/1000000)⟩, ⟨38, true, (7331/62500)⟩, ⟨149, true, (20237/200000)⟩, ⟨156, true, (17483/125000)⟩, ⟨189, true, (119617/1000000)⟩, ⟨139, true, (136287/1000000)⟩, ⟨15, true, (2353/15625)⟩, ⟨359, true, (240203/1000000)⟩, ⟨479, true, (38873/250000)⟩, ⟨147, true, (5941/31250)⟩, ⟨457, true, (12211/125000)⟩, ⟨137, true, (230071/1000000)⟩, ⟨356, true, (55537/250000)⟩, ⟨235, true, (143319/500000)⟩, ⟨37, true, (204927/1000000)⟩, ⟨36, true, (69583/500000)⟩, ⟨28, true, (14191/125000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨289, false, (436147/500000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨235, false, (72469/100000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨48, false, (10101/15625)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨25, false, (550933915083/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (130295024853/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨289, true, (392609098289/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (22540523327/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 118, 119, 121, 122, 123, 125, 128, 130, 131, 132, 133, 134] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [77, 75, 29], ⟨345, true, (35461/125000)⟩⟩, ⟨.polynomial 48, [78, 12, 28], ⟨349, true, (85189/200000)⟩⟩, ⟨.polynomial 49, [71, 69, 14], ⟨158, true, (462753/1000000)⟩⟩, ⟨.polynomial 50, [70, 19, 69], ⟨589, true, (185897/500000)⟩⟩, ⟨.polynomial 51, [5, 69], ⟨59, true, (152417/1000000)⟩⟩, ⟨.polynomial 52, [9], ⟨123, true, (19829/62500)⟩⟩, ⟨.polynomial 53, [5], ⟨135, false, (89539/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [71, 84, 22, 40, 14, 6], ⟨457, true, (50647/500000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (50647/500000)⟩, ⟨135, false, (89539/125000)⟩, ⟨123, true, (19829/62500)⟩, ⟨59, true, (152417/1000000)⟩, ⟨589, true, (185897/500000)⟩, ⟨158, true, (462753/1000000)⟩, ⟨349, true, (85189/200000)⟩, ⟨345, true, (35461/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 39, 102, 42, 99, 32, 76], ⟨169, true, (48889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [71, 82, 101, 43, 16, 8, 80], ⟨456, true, (234391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [72, 83, 102, 44, 103, 84, 7], ⟨568, true, (382371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 84, 103, 45, 30, 83, 23], ⟨678, true, (106557/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [72, 2, 106, 107, 22, 108], ⟨36, true, (36061/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 3, 107, 108, 19, 106], ⟨68, true, (38059/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [74, 4, 108, 109, 115, 18, 46], ⟨236, true, (76211/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [75, 5, 109, 110, 50, 17, 15], ⟨268, true, (46611/250000)⟩⟩]
def state7 : List Endpoint := [⟨268, true, (46611/250000)⟩, ⟨236, true, (76211/500000)⟩, ⟨68, true, (38059/250000)⟩, ⟨36, true, (36061/250000)⟩, ⟨678, true, (106557/1000000)⟩, ⟨568, true, (382371/1000000)⟩, ⟨456, true, (234391/1000000)⟩, ⟨169, true, (48889/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [74, 86, 35, 31, 117, 20, 105], ⟨237, true, (148263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [71, 94, 103, 0, 102, 15], ⟨479, true, (158543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [72, 95, 104, 1, 102, 94, 89], ⟨157, true, (1399/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 92, 101, 4, 104, 17, 40], ⟨469, true, (107133/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [72, 93, 102, 5, 21, 46, 88], ⟨569, true, (30123/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 94, 103, 6, 100, 39, 44], ⟨689, true, (167447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [73, 39, 102, 7, 120, 31, 113], ⟨16, true, (61397/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [72, 93, 36, 109, 122, 30, 116], ⟨57, true, (188739/500000)⟩⟩]
def state8 : List Endpoint := [⟨57, true, (188739/500000)⟩, ⟨16, true, (61397/500000)⟩, ⟨689, true, (167447/1000000)⟩, ⟨569, true, (30123/200000)⟩, ⟨469, true, (107133/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨479, true, (158543/1000000)⟩, ⟨237, true, (148263/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [73, 94, 37, 110, 121, 119, 10], ⟨67, true, (102769/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [73, 47, 107, 108, 29, 24, 103], ⟨346, true, (64947/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [74, 48, 108, 109, 112, 18, 54], ⟨467, true, (106609/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [73, 6, 107, 110, 116, 101, 45], ⟨368, true, (65103/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [73, 42, 12, 110, 29, 96, 24], ⟨569, true, (163161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [72, 21, 104, 106, 130, 129, 128], ⟨27, true, (150229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [73, 22, 105, 107, 24, 117, 114], ⟨127, true, (78011/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [74, 23, 106, 108, 48, 11, 2], ⟨679, true, (71643/500000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (71643/500000)⟩, ⟨127, true, (78011/200000)⟩, ⟨27, true, (150229/1000000)⟩, ⟨569, true, (163161/1000000)⟩, ⟨368, true, (65103/500000)⟩, ⟨467, true, (106609/1000000)⟩, ⟨346, true, (64947/200000)⟩, ⟨67, true, (102769/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨679, true, (71643/500000)⟩, ⟨127, true, (78011/200000)⟩, ⟨27, true, (150229/1000000)⟩, ⟨569, true, (163161/1000000)⟩, ⟨368, true, (65103/500000)⟩, ⟨467, true, (106609/1000000)⟩, ⟨346, true, (64947/200000)⟩, ⟨67, true, (102769/1000000)⟩, ⟨57, true, (188739/500000)⟩, ⟨16, true, (61397/500000)⟩, ⟨689, true, (167447/1000000)⟩, ⟨469, true, (107133/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨479, true, (158543/1000000)⟩, ⟨268, true, (46611/250000)⟩, ⟨236, true, (76211/500000)⟩, ⟨68, true, (38059/250000)⟩, ⟨36, true, (36061/250000)⟩, ⟨678, true, (106557/1000000)⟩, ⟨568, true, (382371/1000000)⟩, ⟨456, true, (234391/1000000)⟩, ⟨169, true, (48889/500000)⟩, ⟨457, true, (50647/500000)⟩, ⟨135, false, (89539/125000)⟩, ⟨59, true, (152417/1000000)⟩, ⟨589, true, (185897/500000)⟩, ⟨239, true, (311581/1000000)⟩, ⟨234, true, (19829/62500)⟩, ⟨89, true, (186661/500000)⟩, ⟨39, true, (85681/250000)⟩, ⟨379, true, (177453/1000000)⟩, ⟨178, true, (109163/1000000)⟩, ⟨168, true, (15861/125000)⟩, ⟨47, true, (62167/500000)⟩, ⟨579, true, (92897/500000)⟩, ⟨369, true, (55279/500000)⟩, ⟨38, true, (7331/62500)⟩, ⟨15, true, (2353/15625)⟩, ⟨147, true, (5941/31250)⟩, ⟨137, true, (230071/1000000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨289, false, (436147/500000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨235, false, (72469/100000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 35, 36, 37, 40, 43, 44, 46, 47, 48, 49, 52, 57, 60, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 133] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [45, 69, 73, 76, 15, 83, 14], ⟨267, true, (1279/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [43, 69, 14, 72, 28, 90, 27], ⟨237, true, (81207/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [44, 70, 15, 73, 8, 6, 37], ⟨367, true, (149379/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [43, 71, 37, 72, 98, 39, 32], ⟨37, true, (112253/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [44, 72, 38, 73, 64, 28], ⟨57, false, (72693/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [45, 73, 39, 74, 97, 33], ⟨78, true, (163397/1000000)⟩⟩, ⟨.polynomial 54, [13, 24], ⟨58, true, (44761/62500)⟩⟩, ⟨.polynomial 55, [3, 40, 85], ⟨34, true, (5523/12500)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (5523/12500)⟩, ⟨58, true, (44761/62500)⟩, ⟨78, true, (163397/1000000)⟩, ⟨57, false, (72693/125000)⟩, ⟨37, true, (112253/500000)⟩, ⟨367, true, (149379/1000000)⟩, ⟨237, true, (81207/500000)⟩, ⟨267, true, (1279/10000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [25, 17, 82], ⟨13, true, (180019/500000)⟩⟩, ⟨.polynomial 0, [103, 102, 29], ⟨45, true, (420391/1000000)⟩⟩, ⟨.polynomial 57, [43, 4, 81], ⟨48, true, (380731/1000000)⟩⟩, ⟨.polynomial 1, [105, 101, 22], ⟨49, true, (200133/500000)⟩⟩, ⟨.polynomial 58, [21, 28, 44], ⟨18, true, (200959/500000)⟩⟩, ⟨.polynomial 59, [20, 103, 13], ⟨79, true, (67811/200000)⟩⟩, ⟨.polynomial 60, [30, 104, 24], ⟨89, true, (412683/1000000)⟩⟩, ⟨.polynomial 61, [13, 101, 93], ⟨234, true, (174207/500000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (174207/500000)⟩, ⟨89, true, (412683/1000000)⟩, ⟨79, true, (67811/200000)⟩, ⟨18, true, (200959/500000)⟩, ⟨49, true, (200133/500000)⟩, ⟨48, true, (380731/1000000)⟩, ⟨45, true, (420391/1000000)⟩, ⟨13, true, (180019/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [31, 98, 90], ⟨123, true, (169211/500000)⟩⟩, ⟨.polynomial 63, [100, 97, 20], ⟨259, true, (349161/1000000)⟩⟩, ⟨.polynomial 64, [17, 98, 18], ⟨279, true, (182093/500000)⟩⟩, ⟨.polynomial 65, [33, 99, 29], ⟨289, true, (446891/1000000)⟩⟩, ⟨.polynomial 66, [98, 96, 42], ⟨345, true, (143647/500000)⟩⟩, ⟨.polynomial 67, [99, 18, 26], ⟨346, true, (87247/250000)⟩⟩, ⟨.polynomial 68, [100, 52, 35], ⟨349, true, (107249/250000)⟩⟩, ⟨.polynomial 2, [35, 92, 54], ⟨158, true, (481963/1000000)⟩⟩]
def state12 : List Endpoint := [⟨158, true, (481963/1000000)⟩, ⟨349, true, (107249/250000)⟩, ⟨346, true, (87247/250000)⟩, ⟨345, true, (143647/500000)⟩, ⟨289, true, (446891/1000000)⟩, ⟨279, true, (182093/500000)⟩, ⟨259, true, (349161/1000000)⟩, ⟨123, true, (169211/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [123, 17, 122, 60, 90], ⟨28, true, (29477/250000)⟩⟩, ⟨.polynomial 6, [119, 18, 14, 118, 88], ⟨68, true, (155971/1000000)⟩⟩, ⟨.polynomial 69, [9, 101, 115, 103, 83], ⟨138, true, (200577/1000000)⟩⟩, ⟨.polynomial 9, [6, 101, 5, 104, 73], ⟨356, true, (33843/125000)⟩⟩, ⟨.polynomial 70, [18, 106, 61, 7, 95], ⟨457, true, (1622/15625)⟩⟩, ⟨.polynomial 13, [115, 6, 114, 107, 87], ⟨479, true, (19881/125000)⟩⟩, ⟨.polynomial 71, [67, 55, 23, 100, 71], ⟨59, true, (161859/1000000)⟩⟩, ⟨.polynomial 15, [22, 101, 122, 108, 74], ⟨15, true, (82677/500000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (82677/500000)⟩, ⟨59, true, (161859/1000000)⟩, ⟨479, true, (19881/125000)⟩, ⟨457, true, (1622/15625)⟩, ⟨356, true, (33843/125000)⟩, ⟨138, true, (200577/1000000)⟩, ⟨68, true, (155971/1000000)⟩, ⟨28, true, (29477/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨15, true, (82677/500000)⟩, ⟨59, true, (161859/1000000)⟩, ⟨479, true, (19881/125000)⟩, ⟨457, true, (1622/15625)⟩, ⟨356, true, (33843/125000)⟩, ⟨138, true, (200577/1000000)⟩, ⟨68, true, (155971/1000000)⟩, ⟨28, true, (29477/250000)⟩, ⟨158, true, (481963/1000000)⟩, ⟨346, true, (87247/250000)⟩, ⟨345, true, (143647/500000)⟩, ⟨289, true, (446891/1000000)⟩, ⟨279, true, (182093/500000)⟩, ⟨259, true, (349161/1000000)⟩, ⟨123, true, (169211/500000)⟩, ⟨234, true, (174207/500000)⟩, ⟨89, true, (412683/1000000)⟩, ⟨79, true, (67811/200000)⟩, ⟨18, true, (200959/500000)⟩, ⟨49, true, (200133/500000)⟩, ⟨45, true, (420391/1000000)⟩, ⟨13, true, (180019/500000)⟩, ⟨34, true, (5523/12500)⟩, ⟨58, true, (44761/62500)⟩, ⟨57, false, (72693/125000)⟩, ⟨37, true, (112253/500000)⟩, ⟨237, true, (81207/500000)⟩, ⟨127, true, (78011/200000)⟩, ⟨27, true, (150229/1000000)⟩, ⟨569, true, (163161/1000000)⟩, ⟨67, true, (102769/1000000)⟩, ⟨57, true, (188739/500000)⟩, ⟨16, true, (61397/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨268, true, (46611/250000)⟩, ⟨236, true, (76211/500000)⟩, ⟨568, true, (382371/1000000)⟩, ⟨169, true, (48889/500000)⟩, ⟨135, false, (89539/125000)⟩, ⟨589, true, (185897/500000)⟩, ⟨178, true, (109163/1000000)⟩, ⟨147, true, (5941/31250)⟩, ⟨137, true, (230071/1000000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨289, false, (436147/500000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 30, 33, 34, 35, 39, 40, 41, 44, 46, 47, 51, 53, 55, 57, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 125, 126, 127, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [21, 72, 92, 79, 63], ⟨139, true, (74823/500000)⟩⟩, ⟨.polynomial 16, [19, 73, 93, 9, 64], ⟨189, true, (9107/62500)⟩⟩, ⟨.polynomial 72, [83, 74, 1, 76, 40], ⟨149, true, (110657/1000000)⟩⟩, ⟨.polynomial 19, [10, 80, 26, 94, 57], ⟨38, true, (1213/10000)⟩⟩, ⟨.polynomial 20, [27, 74, 20, 75, 47], ⟨78, true, (86409/500000)⟩⟩, ⟨.polynomial 21, [96, 44, 16, 82, 59], ⟨389, true, (194151/1000000)⟩⟩, ⟨.polynomial 23, [82, 25, 43, 28, 5, 100, 70], ⟨369, true, (129551/1000000)⟩⟩, ⟨.polynomial 73, [22, 39, 88, 103, 21, 101, 64], ⟨36, true, (74179/500000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (74179/500000)⟩, ⟨369, true, (129551/1000000)⟩, ⟨389, true, (194151/1000000)⟩, ⟨78, true, (86409/500000)⟩, ⟨38, true, (1213/10000)⟩, ⟨149, true, (110657/1000000)⟩, ⟨189, true, (9107/62500)⟩, ⟨139, true, (74823/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [6, 101, 47, 40, 80, 14, 52], ⟨69, true, (97319/1000000)⟩⟩, ⟨.polynomial 25, [80, 96, 79, 99, 48, 97, 65], ⟨579, true, (200141/1000000)⟩⟩, ⟨.polynomial 75, [20, 37, 84, 36, 89, 98, 59], ⟨257, true, (48069/200000)⟩⟩, ⟨.polynomial 76, [92, 93, 87, 98, 20, 94, 69], ⟨146, true, (183663/1000000)⟩⟩, ⟨.polynomial 77, [91, 94, 88, 25, 16, 95, 70], ⟨156, true, (1873/12500)⟩⟩, ⟨.polynomial 78, [106, 55, 43, 92, 44, 89, 80], ⟨567, true, (1817/10000)⟩⟩, ⟨.polynomial 79, [50, 13, 53, 90, 43, 19, 52], ⟨689, true, (173839/1000000)⟩⟩, ⟨.polynomial 80, [113, 88, 38, 103, 22, 18, 69], ⟨47, true, (127749/1000000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (127749/1000000)⟩, ⟨689, true, (173839/1000000)⟩, ⟨567, true, (1817/10000)⟩, ⟨156, true, (1873/12500)⟩, ⟨146, true, (183663/1000000)⟩, ⟨257, true, (48069/200000)⟩, ⟨579, true, (200141/1000000)⟩, ⟨69, true, (97319/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [93, 48, 39, 92, 12, 3, 84], ⟨168, true, (17663/125000)⟩⟩, ⟨.polynomial 81, [40, 54, 56, 49, 18, 0, 78], ⟨156, true, (39731/250000)⟩⟩, ⟨.polynomial 32, [33, 58, 107, 93, 32, 91, 67], ⟨278, true, (77659/500000)⟩⟩, ⟨.polynomial 33, [98, 89, 91, 94, 18, 90, 66], ⟨178, true, (347/3125)⟩⟩, ⟨.polynomial 34, [115, 90, 97, 37, 16, 10, 82], ⟨379, true, (99761/500000)⟩⟩, ⟨.polynomial 38, [13, 12, 14], ⟨39, true, (93807/250000)⟩⟩, ⟨.polynomial 40, [6, 17, 95], ⟨48, true, (393567/1000000)⟩⟩, ⟨.polynomial 82, [55, 29, 6], ⟨18, true, (420069/1000000)⟩⟩]
def state16 : List Endpoint := [⟨18, true, (420069/1000000)⟩, ⟨48, true, (393567/1000000)⟩, ⟨39, true, (93807/250000)⟩, ⟨379, true, (99761/500000)⟩, ⟨178, true, (347/3125)⟩, ⟨278, true, (77659/500000)⟩, ⟨156, true, (39731/250000)⟩, ⟨168, true, (17663/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [30, 15, 9], ⟨89, true, (427129/1000000)⟩⟩, ⟨.polynomial 43, [60, 107, 18], ⟨239, true, (374973/1000000)⟩⟩, ⟨.polynomial 44, [114, 7, 99], ⟨248, true, (170659/500000)⟩⟩, ⟨.polynomial 46, [16, 8, 98], ⟨258, true, (488663/1000000)⟩⟩, ⟨.polynomial 83, [62, 110, 13], ⟨289, true, (453283/1000000)⟩⟩, ⟨.polynomial 47, [109, 107, 32], ⟨345, true, (18113/62500)⟩⟩, ⟨.polynomial 48, [110, 9, 32], ⟨349, true, (45157/100000)⟩⟩, ⟨.polynomial 49, [64, 102, 11], ⟨158, true, (1512/3125)⟩⟩]
def state17 : List Endpoint := [⟨158, true, (1512/3125)⟩, ⟨349, true, (45157/100000)⟩, ⟨345, true, (18113/62500)⟩, ⟨289, true, (453283/1000000)⟩, ⟨258, true, (488663/1000000)⟩, ⟨248, true, (170659/500000)⟩, ⟨239, true, (374973/1000000)⟩, ⟨89, true, (427129/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [103, 22, 102], ⟨589, true, (386141/1000000)⟩⟩, ⟨.polynomial 52, [48], ⟨123, true, (174207/500000)⟩⟩, ⟨.polynomial 53, [4], ⟨135, false, (44387/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [104, 115, 19, 60, 55, 5], ⟨457, true, (21123/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [104, 40, 129, 28, 128, 35, 108], ⟨169, true, (99253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [104, 113, 69, 29, 57, 7, 111], ⟨456, true, (24243/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [105, 114, 70, 30, 33, 113, 18], ⟨678, true, (109269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [104, 1, 132, 133, 16, 62], ⟨68, true, (39449/250000)⟩⟩]
def state18 : List Endpoint := [⟨68, true, (39449/250000)⟩, ⟨678, true, (109269/1000000)⟩, ⟨456, true, (24243/100000)⟩, ⟨169, true, (99253/1000000)⟩, ⟨457, true, (21123/200000)⟩, ⟨135, false, (44387/62500)⟩, ⟨123, true, (174207/500000)⟩, ⟨589, true, (386141/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨68, true, (39449/250000)⟩, ⟨678, true, (109269/1000000)⟩, ⟨456, true, (24243/100000)⟩, ⟨169, true, (99253/1000000)⟩, ⟨457, true, (21123/200000)⟩, ⟨135, false, (44387/62500)⟩, ⟨123, true, (174207/500000)⟩, ⟨589, true, (386141/1000000)⟩, ⟨158, true, (1512/3125)⟩, ⟨349, true, (45157/100000)⟩, ⟨289, true, (453283/1000000)⟩, ⟨258, true, (488663/1000000)⟩, ⟨248, true, (170659/500000)⟩, ⟨239, true, (374973/1000000)⟩, ⟨89, true, (427129/1000000)⟩, ⟨18, true, (420069/1000000)⟩, ⟨39, true, (93807/250000)⟩, ⟨379, true, (99761/500000)⟩, ⟨178, true, (347/3125)⟩, ⟨278, true, (77659/500000)⟩, ⟨156, true, (39731/250000)⟩, ⟨168, true, (17663/125000)⟩, ⟨47, true, (127749/1000000)⟩, ⟨567, true, (1817/10000)⟩, ⟨146, true, (183663/1000000)⟩, ⟨579, true, (200141/1000000)⟩, ⟨69, true, (97319/1000000)⟩, ⟨36, true, (74179/500000)⟩, ⟨369, true, (129551/1000000)⟩, ⟨389, true, (194151/1000000)⟩, ⟨78, true, (86409/500000)⟩, ⟨38, true, (1213/10000)⟩, ⟨149, true, (110657/1000000)⟩, ⟨189, true, (9107/62500)⟩, ⟨15, true, (82677/500000)⟩, ⟨28, true, (29477/250000)⟩, ⟨346, true, (87247/250000)⟩, ⟨279, true, (182093/500000)⟩, ⟨259, true, (349161/1000000)⟩, ⟨234, true, (174207/500000)⟩, ⟨45, true, (420391/1000000)⟩, ⟨58, true, (44761/62500)⟩, ⟨57, false, (72693/125000)⟩, ⟨237, true, (81207/500000)⟩, ⟨127, true, (78011/200000)⟩, ⟨27, true, (150229/1000000)⟩, ⟨67, true, (102769/1000000)⟩, ⟨57, true, (188739/500000)⟩, ⟨16, true, (61397/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨289, false, (436147/500000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 47, 49, 52, 53, 55, 60, 63, 64, 66, 67, 68, 70, 71, 72, 73, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [73, 2, 101, 102, 35, 12, 11], ⟨268, true, (202393/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [73, 25, 49, 103, 108, 40, 7], ⟨236, true, (33737/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [74, 26, 50, 104, 47, 98, 46], ⟨267, true, (145369/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [45, 26, 49, 104, 34, 88, 86], ⟨368, true, (134711/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 83, 34, 51, 104, 84, 37], ⟨179, true, (115823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [73, 93, 101, 48, 100, 14], ⟨479, true, (40697/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 90, 98, 4, 101, 15, 38], ⟨469, true, (224739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 91, 99, 5, 44, 24, 2], ⟨679, true, (8279/50000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (8279/50000)⟩, ⟨469, true, (224739/1000000)⟩, ⟨479, true, (40697/250000)⟩, ⟨179, true, (115823/1000000)⟩, ⟨368, true, (134711/1000000)⟩, ⟨267, true, (145369/1000000)⟩, ⟨236, true, (33737/200000)⟩, ⟨268, true, (202393/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 92, 100, 6, 18, 37, 41], ⟨689, true, (99529/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [73, 90, 28, 105, 115, 49, 50], ⟨57, true, (390043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [74, 91, 29, 106, 114, 112, 10], ⟨67, true, (51843/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [74, 31, 103, 104, 107, 15, 61], ⟨467, true, (107167/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [72, 33, 11, 104, 50, 92, 19], ⟨569, true, (43113/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 4, 103, 12, 118, 28, 113], ⟨16, true, (12787/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [72, 18, 100, 102, 20, 111, 108], ⟨127, true, (2551/6250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [68, 93, 9, 96, 54, 114, 28], ⟨237, true, (177233/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (177233/1000000)⟩, ⟨127, true, (2551/6250)⟩, ⟨16, true, (12787/100000)⟩, ⟨569, true, (43113/250000)⟩, ⟨467, true, (107167/1000000)⟩, ⟨67, true, (51843/500000)⟩, ⟨57, true, (390043/1000000)⟩, ⟨689, true, (99529/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [69, 94, 10, 97, 52, 12, 44], ⟨367, true, (82681/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 95, 42, 96, 120, 48, 33], ⟨37, true, (11613/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [69, 96, 43, 97, 59, 32], ⟨78, true, (175029/1000000)⟩⟩, ⟨.polynomial 54, [8, 20], ⟨58, true, (143961/200000)⟩⟩, ⟨.polynomial 55, [2, 42, 108], ⟨34, true, (453009/1000000)⟩⟩, ⟨.polynomial 56, [48, 7, 105], ⟨13, true, (92307/250000)⟩⟩, ⟨.polynomial 0, [124, 123, 24], ⟨45, true, (42843/100000)⟩⟩, ⟨.polynomial 57, [45, 4, 104], ⟨48, true, (197889/500000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (197889/500000)⟩, ⟨45, true, (42843/100000)⟩, ⟨13, true, (92307/250000)⟩, ⟨34, true, (453009/1000000)⟩, ⟨58, true, (143961/200000)⟩, ⟨78, true, (175029/1000000)⟩, ⟨37, true, (11613/50000)⟩, ⟨367, true, (82681/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨48, true, (197889/500000)⟩, ⟨45, true, (42843/100000)⟩, ⟨13, true, (92307/250000)⟩, ⟨34, true, (453009/1000000)⟩, ⟨58, true, (143961/200000)⟩, ⟨37, true, (11613/50000)⟩, ⟨367, true, (82681/500000)⟩, ⟨237, true, (177233/1000000)⟩, ⟨127, true, (2551/6250)⟩, ⟨16, true, (12787/100000)⟩, ⟨569, true, (43113/250000)⟩, ⟨467, true, (107167/1000000)⟩, ⟨67, true, (51843/500000)⟩, ⟨57, true, (390043/1000000)⟩, ⟨689, true, (99529/500000)⟩, ⟨679, true, (8279/50000)⟩, ⟨469, true, (224739/1000000)⟩, ⟨479, true, (40697/250000)⟩, ⟨267, true, (145369/1000000)⟩, ⟨236, true, (33737/200000)⟩, ⟨268, true, (202393/1000000)⟩, ⟨68, true, (39449/250000)⟩, ⟨169, true, (99253/1000000)⟩, ⟨457, true, (21123/200000)⟩, ⟨135, false, (44387/62500)⟩, ⟨589, true, (386141/1000000)⟩, ⟨158, true, (1512/3125)⟩, ⟨379, true, (99761/500000)⟩, ⟨178, true, (347/3125)⟩, ⟨156, true, (39731/250000)⟩, ⟨168, true, (17663/125000)⟩, ⟨47, true, (127749/1000000)⟩, ⟨69, true, (97319/1000000)⟩, ⟨38, true, (1213/10000)⟩, ⟨15, true, (82677/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 27, 28, 29, 31, 32, 41, 42, 44, 45, 46, 50, 55, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [87, 32, 16], ⟨49, true, (207529/500000)⟩⟩, ⟨.polynomial 58, [10, 22, 31], ⟨18, true, (42697/100000)⟩⟩, ⟨.polynomial 59, [14, 34, 17], ⟨79, true, (73317/200000)⟩⟩, ⟨.polynomial 60, [24, 35, 17], ⟨89, true, (454173/1000000)⟩⟩, ⟨.polynomial 61, [11, 85, 77], ⟨234, true, (363233/1000000)⟩⟩, ⟨.polynomial 62, [24, 82, 74], ⟨123, true, (70937/200000)⟩⟩, ⟨.polynomial 63, [84, 81, 16], ⟨259, true, (89613/250000)⟩⟩, ⟨.polynomial 64, [25, 82, 22], ⟨279, true, (403949/1000000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (403949/1000000)⟩, ⟨259, true, (89613/250000)⟩, ⟨123, true, (70937/200000)⟩, ⟨234, true, (363233/1000000)⟩, ⟨89, true, (454173/1000000)⟩, ⟨79, true, (73317/200000)⟩, ⟨18, true, (42697/100000)⟩, ⟨49, true, (207529/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [28, 83, 22], ⟨289, true, (494451/1000000)⟩⟩, ⟨.polynomial 66, [82, 80, 32], ⟨345, true, (58323/200000)⟩⟩, ⟨.polynomial 67, [83, 16, 21], ⟨346, true, (365529/1000000)⟩⟩, ⟨.polynomial 68, [84, 38, 28], ⟨349, true, (45531/100000)⟩⟩, ⟨.polynomial 4, [104, 16, 103, 45, 73], ⟨28, true, (23927/200000)⟩⟩, ⟨.polynomial 6, [100, 17, 13, 99, 71], ⟨68, true, (158627/1000000)⟩⟩, ⟨.polynomial 9, [4, 83, 3, 86, 57], ⟨356, true, (141251/500000)⟩⟩, ⟨.polynomial 70, [16, 88, 46, 5, 77], ⟨457, true, (106973/1000000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (106973/1000000)⟩, ⟨356, true, (141251/500000)⟩, ⟨68, true, (158627/1000000)⟩, ⟨28, true, (23927/200000)⟩, ⟨349, true, (45531/100000)⟩, ⟨346, true, (365529/1000000)⟩, ⟨345, true, (58323/200000)⟩, ⟨289, true, (494451/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [97, 4, 96, 89, 69], ⟨479, true, (163407/1000000)⟩⟩, ⟨.polynomial 71, [51, 42, 21, 82, 55], ⟨59, true, (172683/1000000)⟩⟩, ⟨.polynomial 15, [20, 83, 103, 90, 58], ⟨15, true, (41757/250000)⟩⟩, ⟨.polynomial 15, [21, 84, 104, 91, 75], ⟨139, true, (151161/1000000)⟩⟩, ⟨.polynomial 16, [18, 85, 105, 46, 76], ⟨189, true, (18769/125000)⟩⟩, ⟨.polynomial 72, [95, 86, 1, 88, 45], ⟨149, true, (11201/100000)⟩⟩, ⟨.polynomial 19, [9, 92, 26, 106, 69], ⟨38, true, (122299/1000000)⟩⟩, ⟨.polynomial 20, [27, 86, 19, 87, 60], ⟨78, true, (7189/40000)⟩⟩]
def state24 : List Endpoint := [⟨78, true, (7189/40000)⟩, ⟨38, true, (122299/1000000)⟩, ⟨149, true, (11201/100000)⟩, ⟨189, true, (18769/125000)⟩, ⟨139, true, (151161/1000000)⟩, ⟨15, true, (41757/250000)⟩, ⟨59, true, (172683/1000000)⟩, ⟨479, true, (163407/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 21, [108, 49, 15, 94, 71], ⟨389, true, (105977/500000)⟩⟩, ⟨.polynomial 23, [94, 24, 47, 28, 5, 112, 82], ⟨369, true, (134051/1000000)⟩⟩, ⟨.polynomial 73, [21, 35, 100, 115, 20, 113, 76], ⟨36, true, (154477/1000000)⟩⟩, ⟨.polynomial 74, [6, 113, 52, 36, 92, 13, 65], ⟨69, true, (1611/15625)⟩⟩, ⟨.polynomial 25, [92, 108, 91, 111, 53, 109, 77], ⟨579, true, (202507/1000000)⟩⟩, ⟨.polynomial 75, [19, 37, 96, 36, 101, 110, 72], ⟨257, true, (252449/1000000)⟩⟩, ⟨.polynomial 76, [104, 105, 99, 110, 19, 106, 81], ⟨146, true, (92893/500000)⟩⟩, ⟨.polynomial 80, [122, 97, 35, 112, 18, 15, 78], ⟨47, true, (128841/1000000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (128841/1000000)⟩, ⟨146, true, (92893/500000)⟩, ⟨257, true, (252449/1000000)⟩, ⟨579, true, (202507/1000000)⟩, ⟨69, true, (1611/15625)⟩, ⟨36, true, (154477/1000000)⟩, ⟨369, true, (134051/1000000)⟩, ⟨389, true, (105977/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [102, 41, 36, 101, 9, 61, 93], ⟨168, true, (144883/1000000)⟩⟩, ⟨.polynomial 81, [37, 55, 58, 42, 15, 0, 87], ⟨156, true, (167281/1000000)⟩⟩, ⟨.polynomial 32, [29, 62, 116, 102, 28, 100, 77], ⟨278, true, (32011/200000)⟩⟩, ⟨.polynomial 33, [107, 98, 100, 103, 15, 99, 76], ⟨178, true, (111253/1000000)⟩⟩, ⟨.polynomial 34, [124, 99, 106, 33, 13, 7, 91], ⟨379, true, (208893/1000000)⟩⟩, ⟨.polynomial 37, [10, 46, 106], ⟨13, true, (375347/1000000)⟩⟩, ⟨.polynomial 38, [11, 10, 12], ⟨39, true, (24477/62500)⟩⟩, ⟨.polynomial 84, [126, 11, 55], ⟨49, true, (420843/1000000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (420843/1000000)⟩, ⟨39, true, (24477/62500)⟩, ⟨13, true, (375347/1000000)⟩, ⟨379, true, (208893/1000000)⟩, ⟨178, true, (111253/1000000)⟩, ⟨278, true, (32011/200000)⟩, ⟨156, true, (167281/1000000)⟩, ⟨168, true, (144883/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨49, true, (420843/1000000)⟩, ⟨39, true, (24477/62500)⟩, ⟨13, true, (375347/1000000)⟩, ⟨379, true, (208893/1000000)⟩, ⟨178, true, (111253/1000000)⟩, ⟨278, true, (32011/200000)⟩, ⟨156, true, (167281/1000000)⟩, ⟨168, true, (144883/1000000)⟩, ⟨47, true, (128841/1000000)⟩, ⟨146, true, (92893/500000)⟩, ⟨257, true, (252449/1000000)⟩, ⟨579, true, (202507/1000000)⟩, ⟨69, true, (1611/15625)⟩, ⟨36, true, (154477/1000000)⟩, ⟨369, true, (134051/1000000)⟩, ⟨389, true, (105977/500000)⟩, ⟨78, true, (7189/40000)⟩, ⟨38, true, (122299/1000000)⟩, ⟨149, true, (11201/100000)⟩, ⟨189, true, (18769/125000)⟩, ⟨139, true, (151161/1000000)⟩, ⟨15, true, (41757/250000)⟩, ⟨479, true, (163407/1000000)⟩, ⟨457, true, (106973/1000000)⟩, ⟨356, true, (141251/500000)⟩, ⟨68, true, (158627/1000000)⟩, ⟨28, true, (23927/200000)⟩, ⟨346, true, (365529/1000000)⟩, ⟨289, true, (494451/1000000)⟩, ⟨279, true, (403949/1000000)⟩, ⟨259, true, (89613/250000)⟩, ⟨234, true, (363233/1000000)⟩, ⟨45, true, (42843/100000)⟩, ⟨58, true, (143961/200000)⟩, ⟨37, true, (11613/50000)⟩, ⟨237, true, (177233/1000000)⟩, ⟨16, true, (12787/100000)⟩, ⟨569, true, (43113/250000)⟩, ⟨57, true, (390043/1000000)⟩, ⟨689, true, (99529/500000)⟩, ⟨236, true, (33737/200000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 41, 44, 45, 47, 49, 50, 53, 54, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [8, 16, 72], ⟨48, true, (200783/500000)⟩⟩, ⟨.polynomial 41, [26, 13, 40], ⟨89, true, (460789/1000000)⟩⟩, ⟨.polynomial 43, [42, 83, 16], ⟨239, true, (49467/125000)⟩⟩, ⟨.polynomial 44, [90, 8, 75], ⟨248, true, (69211/200000)⟩⟩, ⟨.polynomial 46, [14, 9, 74], ⟨258, true, (15797/31250)⟩⟩, ⟨.polynomial 47, [84, 82, 28], ⟨345, true, (292973/1000000)⟩⟩, ⟨.polynomial 48, [85, 9, 28], ⟨349, true, (4653/10000)⟩⟩, ⟨.polynomial 49, [48, 77, 11], ⟨158, true, (484053/1000000)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (484053/1000000)⟩, ⟨349, true, (4653/10000)⟩, ⟨345, true, (292973/1000000)⟩, ⟨258, true, (15797/31250)⟩, ⟨248, true, (69211/200000)⟩, ⟨239, true, (49467/125000)⟩, ⟨89, true, (460789/1000000)⟩, ⟨48, true, (200783/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [78, 19, 77], ⟨589, true, (388507/1000000)⟩⟩, ⟨.polynomial 52, [40], ⟨123, true, (363233/1000000)⟩⟩, ⟨.polynomial 53, [4], ⟨135, false, (707027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [79, 90, 19, 45, 43, 5], ⟨457, true, (53829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 36, 104, 25, 103, 32, 83], ⟨169, true, (4971/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [79, 88, 49, 26, 45, 7, 86], ⟨456, true, (122563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [80, 89, 50, 27, 14, 7, 32], ⟨469, true, (46211/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 90, 51, 28, 31, 89, 19], ⟨678, true, (22107/200000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (22107/200000)⟩, ⟨469, true, (46211/200000)⟩, ⟨456, true, (122563/500000)⟩, ⟨169, true, (4971/50000)⟩, ⟨457, true, (53829/500000)⟩, ⟨135, false, (707027/1000000)⟩, ⟨123, true, (363233/1000000)⟩, ⟨589, true, (388507/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 2, 108, 109, 15, 49], ⟨68, true, (3189/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [81, 3, 109, 110, 43, 13, 12], ⟨268, true, (206697/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [81, 27, 54, 111, 116, 49, 8], ⟨236, true, (2187/12500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 89, 35, 57, 110, 90, 38], ⟨179, true, (118569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [79, 99, 107, 55, 106, 13], ⟨479, true, (82531/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 96, 104, 2, 50, 24, 1], ⟨679, true, (87433/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 97, 105, 3, 50, 37, 41], ⟨689, true, (52751/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 37, 104, 4, 119, 25, 114], ⟨16, true, (129233/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (129233/1000000)⟩, ⟨689, true, (52751/250000)⟩, ⟨679, true, (87433/500000)⟩, ⟨479, true, (82531/500000)⟩, ⟨179, true, (118569/1000000)⟩, ⟨236, true, (2187/12500)⟩, ⟨268, true, (206697/1000000)⟩, ⟨68, true, (3189/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [79, 96, 29, 111, 119, 117, 7], ⟨67, true, (51979/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [79, 31, 108, 109, 112, 13, 67], ⟨467, true, (107431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [78, 63, 107, 110, 116, 102, 41], ⟨368, true, (136837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [78, 34, 9, 110, 57, 98, 18], ⟨569, true, (175561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [78, 16, 105, 107, 18, 116, 113], ⟨127, true, (208387/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [77, 99, 103, 106, 49, 100, 48], ⟨179, true, (59663/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [75, 99, 9, 102, 61, 120, 27], ⟨237, true, (18281/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [76, 100, 10, 103, 58, 4, 45], ⟨367, true, (171109/1000000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (171109/1000000)⟩, ⟨237, true, (18281/100000)⟩, ⟨179, true, (59663/500000)⟩, ⟨127, true, (208387/500000)⟩, ⟨569, true, (175561/1000000)⟩, ⟨368, true, (136837/1000000)⟩, ⟨467, true, (107431/1000000)⟩, ⟨67, true, (51979/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨367, true, (171109/1000000)⟩, ⟨237, true, (18281/100000)⟩, ⟨179, true, (59663/500000)⟩, ⟨127, true, (208387/500000)⟩, ⟨569, true, (175561/1000000)⟩, ⟨467, true, (107431/1000000)⟩, ⟨67, true, (51979/500000)⟩, ⟨16, true, (129233/1000000)⟩, ⟨689, true, (52751/250000)⟩, ⟨679, true, (87433/500000)⟩, ⟨479, true, (82531/500000)⟩, ⟨236, true, (2187/12500)⟩, ⟨268, true, (206697/1000000)⟩, ⟨68, true, (3189/20000)⟩, ⟨678, true, (22107/200000)⟩, ⟨469, true, (46211/200000)⟩, ⟨456, true, (122563/500000)⟩, ⟨169, true, (4971/50000)⟩, ⟨457, true, (53829/500000)⟩, ⟨135, false, (707027/1000000)⟩, ⟨123, true, (363233/1000000)⟩, ⟨589, true, (388507/1000000)⟩, ⟨158, true, (484053/1000000)⟩, ⟨89, true, (460789/1000000)⟩, ⟨39, true, (24477/62500)⟩, ⟨379, true, (208893/1000000)⟩, ⟨178, true, (111253/1000000)⟩, ⟨156, true, (167281/1000000)⟩, ⟨168, true, (144883/1000000)⟩, ⟨47, true, (128841/1000000)⟩, ⟨579, true, (202507/1000000)⟩, ⟨69, true, (1611/15625)⟩, ⟨36, true, (154477/1000000)⟩, ⟨38, true, (122299/1000000)⟩, ⟨15, true, (41757/250000)⟩, ⟨58, true, (143961/200000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30, 33, 35, 36, 38, 39, 40, 43, 44, 45, 49, 53, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [38, 64, 30, 65, 89, 33, 24], ⟨37, true, (47093/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [39, 65, 31, 66, 36, 24], ⟨78, true, (90369/500000)⟩⟩, ⟨.polynomial 54, [8, 16], ⟨58, true, (721343/1000000)⟩⟩, ⟨.polynomial 55, [2, 32, 77], ⟨34, true, (228653/500000)⟩⟩, ⟨.polynomial 56, [36, 11, 74], ⟨13, true, (37671/100000)⟩⟩, ⟨.polynomial 0, [93, 92, 21], ⟨45, true, (215563/500000)⟩⟩, ⟨.polynomial 57, [35, 4, 73], ⟨48, true, (402579/1000000)⟩⟩, ⟨.polynomial 1, [95, 38, 22], ⟨49, true, (427159/1000000)⟩⟩]
def state31 : List Endpoint := [⟨49, true, (427159/1000000)⟩, ⟨48, true, (402579/1000000)⟩, ⟨45, true, (215563/500000)⟩, ⟨13, true, (37671/100000)⟩, ⟨34, true, (228653/500000)⟩, ⟨58, true, (721343/1000000)⟩, ⟨78, true, (90369/500000)⟩, ⟨37, true, (47093/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [15, 21, 36], ⟨18, true, (216783/500000)⟩⟩, ⟨.polynomial 59, [15, 40, 18], ⟨79, true, (47741/125000)⟩⟩, ⟨.polynomial 60, [23, 41, 18], ⟨89, true, (236779/500000)⟩⟩, ⟨.polynomial 61, [12, 93, 85], ⟨234, true, (36881/100000)⟩⟩, ⟨.polynomial 63, [91, 88, 16], ⟨259, true, (361561/1000000)⟩⟩, ⟨.polynomial 65, [25, 89, 21], ⟨289, true, (510701/1000000)⟩⟩, ⟨.polynomial 66, [88, 86, 32], ⟨345, true, (146829/500000)⟩⟩, ⟨.polynomial 67, [89, 15, 20], ⟨346, true, (18577/50000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (18577/50000)⟩, ⟨345, true, (146829/500000)⟩, ⟨289, true, (510701/1000000)⟩, ⟨259, true, (361561/1000000)⟩, ⟨234, true, (36881/100000)⟩, ⟨89, true, (236779/500000)⟩, ⟨79, true, (47741/125000)⟩, ⟨18, true, (216783/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [90, 41, 26], ⟨349, true, (93391/200000)⟩⟩, ⟨.polynomial 4, [110, 14, 109, 50, 79], ⟨28, true, (15017/125000)⟩⟩, ⟨.polynomial 6, [106, 15, 11, 105, 77], ⟨68, true, (39953/250000)⟩⟩, ⟨.polynomial 8, [7, 92, 39, 4, 63], ⟨235, true, (38359/100000)⟩⟩, ⟨.polynomial 9, [5, 90, 4, 93, 64], ⟨356, true, (28683/100000)⟩⟩, ⟨.polynomial 70, [15, 95, 50, 6, 84], ⟨457, true, (3379/31250)⟩⟩, ⟨.polynomial 13, [104, 5, 103, 96, 76], ⟨479, true, (165337/1000000)⟩⟩, ⟨.polynomial 71, [57, 44, 20, 89, 62], ⟨59, true, (174247/1000000)⟩⟩]
def state33 : List Endpoint := [⟨59, true, (174247/1000000)⟩, ⟨479, true, (165337/1000000)⟩, ⟨457, true, (3379/31250)⟩, ⟨356, true, (28683/100000)⟩, ⟨235, true, (38359/100000)⟩, ⟨68, true, (39953/250000)⟩, ⟨28, true, (15017/125000)⟩, ⟨349, true, (93391/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 15, [19, 90, 110, 97, 65], ⟨15, true, (168391/1000000)⟩⟩, ⟨.polynomial 15, [20, 91, 111, 98, 82], ⟨139, true, (30479/200000)⟩⟩, ⟨.polynomial 16, [17, 92, 112, 48, 83], ⟨189, true, (75637/500000)⟩⟩, ⟨.polynomial 72, [102, 93, 1, 95, 46], ⟨149, true, (56419/500000)⟩⟩, ⟨.polynomial 19, [10, 99, 25, 113, 76], ⟨38, true, (122643/1000000)⟩⟩, ⟨.polynomial 20, [26, 93, 18, 94, 67], ⟨78, true, (11433/62500)⟩⟩, ⟨.polynomial 21, [115, 51, 16, 101, 78], ⟨389, true, (217749/1000000)⟩⟩, ⟨.polynomial 23, [101, 23, 48, 27, 5, 119, 89], ⟨369, true, (34111/250000)⟩⟩]
def state34 : List Endpoint := [⟨369, true, (34111/250000)⟩, ⟨389, true, (217749/1000000)⟩, ⟨78, true, (11433/62500)⟩, ⟨38, true, (122643/1000000)⟩, ⟨149, true, (56419/500000)⟩, ⟨189, true, (75637/500000)⟩, ⟨139, true, (30479/200000)⟩, ⟨15, true, (168391/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 73, [20, 39, 107, 122, 52, 120, 83], ⟨36, true, (78427/500000)⟩⟩, ⟨.polynomial 74, [6, 120, 54, 40, 99, 14, 72], ⟨69, true, (52243/500000)⟩⟩, ⟨.polynomial 25, [99, 115, 98, 118, 55, 116, 84], ⟨579, true, (202897/1000000)⟩⟩, ⟨.polynomial 75, [20, 38, 103, 36, 108, 117, 79], ⟨257, true, (128963/500000)⟩⟩, ⟨.polynomial 76, [111, 112, 106, 117, 20, 113, 88], ⟨146, true, (186557/1000000)⟩⟩, ⟨.polynomial 80, [129, 104, 34, 119, 19, 15, 85], ⟨47, true, (517/4000)⟩⟩, ⟨.polynomial 30, [109, 45, 35, 108, 9, 65, 100], ⟨168, true, (29357/200000)⟩⟩, ⟨.polynomial 81, [36, 56, 60, 46, 15, 0, 94], ⟨156, true, (169189/1000000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (169189/1000000)⟩, ⟨168, true, (29357/200000)⟩, ⟨47, true, (517/4000)⟩, ⟨146, true, (186557/1000000)⟩, ⟨257, true, (128963/500000)⟩, ⟨579, true, (202897/1000000)⟩, ⟨69, true, (52243/500000)⟩, ⟨36, true, (78427/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨156, true, (169189/1000000)⟩, ⟨168, true, (29357/200000)⟩, ⟨47, true, (517/4000)⟩, ⟨146, true, (186557/1000000)⟩, ⟨257, true, (128963/500000)⟩, ⟨579, true, (202897/1000000)⟩, ⟨69, true, (52243/500000)⟩, ⟨36, true, (78427/500000)⟩, ⟨369, true, (34111/250000)⟩, ⟨389, true, (217749/1000000)⟩, ⟨78, true, (11433/62500)⟩, ⟨38, true, (122643/1000000)⟩, ⟨149, true, (56419/500000)⟩, ⟨189, true, (75637/500000)⟩, ⟨139, true, (30479/200000)⟩, ⟨15, true, (168391/1000000)⟩, ⟨479, true, (165337/1000000)⟩, ⟨457, true, (3379/31250)⟩, ⟨356, true, (28683/100000)⟩, ⟨235, true, (38359/100000)⟩, ⟨68, true, (39953/250000)⟩, ⟨28, true, (15017/125000)⟩, ⟨346, true, (18577/50000)⟩, ⟨289, true, (510701/1000000)⟩, ⟨259, true, (361561/1000000)⟩, ⟨234, true, (36881/100000)⟩, ⟨79, true, (47741/125000)⟩, ⟨45, true, (215563/500000)⟩, ⟨58, true, (721343/1000000)⟩, ⟨37, true, (47093/200000)⟩, ⟨237, true, (18281/100000)⟩, ⟨179, true, (59663/500000)⟩, ⟨569, true, (175561/1000000)⟩, ⟨67, true, (51979/500000)⟩, ⟨16, true, (129233/1000000)⟩, ⟨689, true, (52751/250000)⟩, ⟨679, true, (87433/500000)⟩, ⟨236, true, (2187/12500)⟩, ⟨469, true, (46211/200000)⟩, ⟨123, true, (363233/1000000)⟩, ⟨178, true, (111253/1000000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 30, 34, 37, 39, 41, 42, 44, 46, 47, 48, 49, 51, 55, 60, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 32, [25, 40, 87, 74, 39, 72, 49], ⟨278, true, (16191/100000)⟩⟩, ⟨.polynomial 33, [79, 70, 72, 75, 15, 71, 48], ⟨178, true, (111427/1000000)⟩⟩, ⟨.polynomial 34, [95, 71, 78, 28, 13, 7, 63], ⟨379, true, (106969/500000)⟩⟩, ⟨.polynomial 37, [10, 37, 78], ⟨13, true, (379087/1000000)⟩⟩, ⟨.polynomial 38, [11, 10, 12], ⟨39, true, (49723/125000)⟩⟩, ⟨.polynomial 84, [97, 11, 43], ⟨49, true, (428541/1000000)⟩⟩, ⟨.polynomial 40, [8, 16, 78], ⟨48, true, (202589/500000)⟩⟩, ⟨.polynomial 85, [40, 13, 43], ⟨79, true, (38331/100000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (38331/100000)⟩, ⟨48, true, (202589/500000)⟩, ⟨49, true, (428541/1000000)⟩, ⟨39, true, (49723/125000)⟩, ⟨13, true, (379087/1000000)⟩, ⟨379, true, (106969/500000)⟩, ⟨178, true, (111427/1000000)⟩, ⟨278, true, (16191/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [28, 14, 43], ⟨89, true, (237651/500000)⟩⟩, ⟨.polynomial 43, [46, 90, 17], ⟨239, true, (101101/250000)⟩⟩, ⟨.polynomial 44, [96, 9, 82], ⟨248, true, (34791/100000)⟩⟩, ⟨.polynomial 46, [15, 10, 81], ⟨258, true, (128209/250000)⟩⟩, ⟨.polynomial 47, [91, 89, 29], ⟨345, true, (18383/62500)⟩⟩, ⟨.polynomial 48, [92, 10, 29], ⟨349, true, (18891/40000)⟩⟩, ⟨.polynomial 49, [55, 84, 12], ⟨158, true, (484227/1000000)⟩⟩, ⟨.polynomial 50, [85, 20, 84], ⟨589, true, (388897/1000000)⟩⟩]
def state37 : List Endpoint := [⟨589, true, (388897/1000000)⟩, ⟨158, true, (484227/1000000)⟩, ⟨349, true, (18891/40000)⟩, ⟨345, true, (18383/62500)⟩, ⟨258, true, (128209/250000)⟩, ⟨248, true, (34791/100000)⟩, ⟨239, true, (101101/250000)⟩, ⟨89, true, (237651/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [41], ⟨123, true, (36881/100000)⟩⟩, ⟨.polynomial 53, [4], ⟨135, false, (44117/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [86, 97, 20, 47, 45, 5], ⟨457, true, (108379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 37, 110, 26, 109, 33, 90], ⟨169, true, (24889/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [86, 95, 54, 27, 47, 7, 93], ⟨456, true, (123001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [87, 96, 55, 28, 15, 7, 33], ⟨469, true, (29371/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 97, 56, 29, 32, 96, 20], ⟨678, true, (111129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 98, 57, 30, 15, 20, 54], ⟨679, true, (178573/1000000)⟩⟩]
def state38 : List Endpoint := [⟨679, true, (178573/1000000)⟩, ⟨678, true, (111129/1000000)⟩, ⟨469, true, (29371/125000)⟩, ⟨456, true, (123001/500000)⟩, ⟨169, true, (24889/250000)⟩, ⟨457, true, (108379/1000000)⟩, ⟨135, false, (44117/62500)⟩, ⟨123, true, (36881/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [88, 3, 115, 116, 17, 52], ⟨68, true, (80091/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [89, 4, 116, 117, 46, 14, 13], ⟨268, true, (104181/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [89, 29, 60, 118, 123, 51, 9], ⟨236, true, (11073/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [86, 106, 113, 57, 112, 13], ⟨479, true, (83109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [86, 103, 110, 1, 51, 37, 41], ⟨689, true, (215093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [86, 37, 110, 2, 124, 25, 119], ⟨16, true, (129713/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [85, 102, 29, 116, 124, 122, 5], ⟨67, true, (104079/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [85, 31, 113, 114, 117, 12, 73], ⟨467, true, (26881/250000)⟩⟩]
def state39 : List Endpoint := [⟨467, true, (26881/250000)⟩, ⟨67, true, (104079/1000000)⟩, ⟨16, true, (129713/1000000)⟩, ⟨689, true, (215093/1000000)⟩, ⟨479, true, (83109/500000)⟩, ⟨236, true, (11073/62500)⟩, ⟨268, true, (104181/500000)⟩, ⟨68, true, (80091/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨467, true, (26881/250000)⟩, ⟨67, true, (104079/1000000)⟩, ⟨16, true, (129713/1000000)⟩, ⟨689, true, (215093/1000000)⟩, ⟨479, true, (83109/500000)⟩, ⟨236, true, (11073/62500)⟩, ⟨268, true, (104181/500000)⟩, ⟨68, true, (80091/500000)⟩, ⟨679, true, (178573/1000000)⟩, ⟨678, true, (111129/1000000)⟩, ⟨469, true, (29371/125000)⟩, ⟨456, true, (123001/500000)⟩, ⟨169, true, (24889/250000)⟩, ⟨457, true, (108379/1000000)⟩, ⟨135, false, (44117/62500)⟩, ⟨123, true, (36881/100000)⟩, ⟨589, true, (388897/1000000)⟩, ⟨158, true, (484227/1000000)⟩, ⟨239, true, (101101/250000)⟩, ⟨89, true, (237651/500000)⟩, ⟨39, true, (49723/125000)⟩, ⟨379, true, (106969/500000)⟩, ⟨178, true, (111427/1000000)⟩, ⟨156, true, (169189/1000000)⟩, ⟨168, true, (29357/200000)⟩, ⟨47, true, (517/4000)⟩, ⟨579, true, (202897/1000000)⟩, ⟨69, true, (52243/500000)⟩, ⟨36, true, (78427/500000)⟩, ⟨369, true, (34111/250000)⟩, ⟨389, true, (217749/1000000)⟩, ⟨38, true, (122643/1000000)⟩, ⟨189, true, (75637/500000)⟩, ⟨139, true, (30479/200000)⟩, ⟨15, true, (168391/1000000)⟩, ⟨235, true, (38359/100000)⟩, ⟨346, true, (18577/50000)⟩, ⟨259, true, (361561/1000000)⟩, ⟨58, true, (721343/1000000)⟩, ⟨569, true, (175561/1000000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 43, 45, 46, 47, 51, 54, 56, 60, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [51, 39, 80, 82, 88, 75, 30], ⟨368, true, (13767/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [51, 25, 7, 82, 38, 71, 17], ⟨569, true, (17681/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 15, 78, 80, 17, 88, 85], ⟨127, true, (84003/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [50, 72, 76, 79, 36, 73, 35], ⟨179, true, (14983/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 72, 8, 75, 40, 3, 33], ⟨367, true, (173637/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [47, 73, 31, 74, 97, 36, 25], ⟨37, true, (47329/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [48, 74, 32, 75, 44, 25], ⟨78, true, (36639/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [49, 75, 33, 76, 42, 95, 25], ⟨237, true, (185159/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (185159/1000000)⟩, ⟨78, true, (36639/200000)⟩, ⟨37, true, (47329/200000)⟩, ⟨367, true, (173637/1000000)⟩, ⟨179, true, (14983/125000)⟩, ⟨127, true, (84003/200000)⟩, ⟨569, true, (17681/100000)⟩, ⟨368, true, (13767/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 54, [9, 17], ⟨58, true, (361029/500000)⟩⟩, ⟨.polynomial 55, [3, 34, 87], ⟨34, true, (91779/200000)⟩⟩, ⟨.polynomial 56, [38, 12, 84], ⟨13, true, (379567/1000000)⟩⟩, ⟨.polynomial 0, [102, 101, 22], ⟨45, true, (216001/500000)⟩⟩, ⟨.polynomial 57, [37, 5, 83], ⟨48, true, (81089/200000)⟩⟩, ⟨.polynomial 1, [104, 40, 23], ⟨49, true, (216227/500000)⟩⟩, ⟨.polynomial 58, [16, 21, 38], ⟨18, true, (10917/25000)⟩⟩, ⟨.polynomial 59, [16, 42, 23], ⟨79, true, (193569/500000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (193569/500000)⟩, ⟨18, true, (10917/25000)⟩, ⟨49, true, (216227/500000)⟩, ⟨48, true, (81089/200000)⟩, ⟨45, true, (216001/500000)⟩, ⟨13, true, (379567/1000000)⟩, ⟨34, true, (91779/200000)⟩, ⟨58, true, (361029/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [23, 43, 19], ⟨89, true, (479761/1000000)⟩⟩, ⟨.polynomial 61, [9, 102, 95], ⟨234, true, (371159/1000000)⟩⟩, ⟨.polynomial 63, [100, 98, 16], ⟨259, true, (36281/100000)⟩⟩, ⟨.polynomial 65, [25, 99, 22], ⟨289, true, (103291/200000)⟩⟩, ⟨.polynomial 66, [98, 96, 33], ⟨345, true, (294379/1000000)⟩⟩, ⟨.polynomial 67, [99, 16, 21], ⟨346, true, (374161/1000000)⟩⟩, ⟨.polynomial 68, [100, 43, 26], ⟨349, true, (118289/250000)⟩⟩, ⟨.polynomial 4, [119, 14, 118, 54, 89], ⟨28, true, (120329/1000000)⟩⟩]
def state42 : List Endpoint := [⟨28, true, (120329/1000000)⟩, ⟨349, true, (118289/250000)⟩, ⟨346, true, (374161/1000000)⟩, ⟨345, true, (294379/1000000)⟩, ⟨289, true, (103291/200000)⟩, ⟨259, true, (36281/100000)⟩, ⟨234, true, (371159/1000000)⟩, ⟨89, true, (479761/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [115, 15, 11, 114, 87], ⟨68, true, (160321/1000000)⟩⟩, ⟨.polynomial 8, [7, 102, 40, 4, 73], ⟨235, true, (77511/200000)⟩⟩, ⟨.polynomial 9, [5, 100, 4, 103, 74], ⟨356, true, (288697/1000000)⟩⟩, ⟨.polynomial 70, [15, 105, 52, 6, 94], ⟨457, true, (108537/1000000)⟩⟩, ⟨.polynomial 13, [113, 5, 112, 106, 86], ⟨479, true, (41591/250000)⟩⟩, ⟨.polynomial 71, [63, 45, 20, 99, 72], ⟨59, true, (2189/12500)⟩⟩, ⟨.polynomial 15, [19, 100, 119, 107, 75], ⟨15, true, (10557/62500)⟩⟩, ⟨.polynomial 15, [20, 101, 120, 108, 92], ⟨139, true, (76433/500000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (76433/500000)⟩, ⟨15, true, (10557/62500)⟩, ⟨59, true, (2189/12500)⟩, ⟨479, true, (41591/250000)⟩, ⟨457, true, (108537/1000000)⟩, ⟨356, true, (288697/1000000)⟩, ⟨235, true, (77511/200000)⟩, ⟨68, true, (160321/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨139, true, (76433/500000)⟩, ⟨15, true, (10557/62500)⟩, ⟨59, true, (2189/12500)⟩, ⟨479, true, (41591/250000)⟩, ⟨457, true, (108537/1000000)⟩, ⟨356, true, (288697/1000000)⟩, ⟨235, true, (77511/200000)⟩, ⟨68, true, (160321/1000000)⟩, ⟨28, true, (120329/1000000)⟩, ⟨349, true, (118289/250000)⟩, ⟨346, true, (374161/1000000)⟩, ⟨345, true, (294379/1000000)⟩, ⟨289, true, (103291/200000)⟩, ⟨259, true, (36281/100000)⟩, ⟨234, true, (371159/1000000)⟩, ⟨89, true, (479761/1000000)⟩, ⟨79, true, (193569/500000)⟩, ⟨18, true, (10917/25000)⟩, ⟨49, true, (216227/500000)⟩, ⟨45, true, (216001/500000)⟩, ⟨34, true, (91779/200000)⟩, ⟨58, true, (361029/500000)⟩, ⟨237, true, (185159/1000000)⟩, ⟨37, true, (47329/200000)⟩, ⟨179, true, (14983/125000)⟩, ⟨127, true, (84003/200000)⟩, ⟨569, true, (17681/100000)⟩, ⟨67, true, (104079/1000000)⟩, ⟨16, true, (129713/1000000)⟩, ⟨689, true, (215093/1000000)⟩, ⟨236, true, (11073/62500)⟩, ⟨679, true, (178573/1000000)⟩, ⟨469, true, (29371/125000)⟩, ⟨169, true, (24889/250000)⟩, ⟨135, false, (44117/62500)⟩, ⟨123, true, (36881/100000)⟩, ⟨589, true, (388897/1000000)⟩, ⟨158, true, (484227/1000000)⟩, ⟨178, true, (111427/1000000)⟩, ⟨156, true, (169189/1000000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 28, 29, 30, 33, 34, 35, 37, 40, 42, 44, 46, 47, 48, 49, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [17, 70, 89, 37, 61], ⟨189, true, (18977/125000)⟩⟩, ⟨.polynomial 72, [80, 71, 1, 73, 35], ⟨149, true, (28287/250000)⟩⟩, ⟨.polynomial 19, [10, 77, 23, 90, 54], ⟨38, true, (12279/100000)⟩⟩, ⟨.polynomial 20, [24, 71, 18, 72, 45], ⟨78, true, (183987/1000000)⟩⟩, ⟨.polynomial 21, [92, 40, 16, 79, 56], ⟨389, true, (219751/1000000)⟩⟩, ⟨.polynomial 23, [79, 23, 38, 25, 5, 96, 67], ⟨369, true, (137483/1000000)⟩⟩, ⟨.polynomial 73, [20, 34, 85, 99, 41, 97, 61], ⟨36, true, (39509/250000)⟩⟩, ⟨.polynomial 74, [6, 97, 43, 35, 77, 14, 50], ⟨69, true, (3279/31250)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (3279/31250)⟩, ⟨36, true, (39509/250000)⟩, ⟨369, true, (137483/1000000)⟩, ⟨389, true, (219751/1000000)⟩, ⟨78, true, (183987/1000000)⟩, ⟨38, true, (12279/100000)⟩, ⟨149, true, (28287/250000)⟩, ⟨189, true, (18977/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 25, [77, 92, 76, 95, 44, 93, 62], ⟨579, true, (101481/500000)⟩⟩, ⟨.polynomial 75, [20, 34, 81, 31, 86, 94, 57], ⟨257, true, (260031/1000000)⟩⟩, ⟨.polynomial 80, [105, 81, 31, 95, 18, 14, 62], ⟨47, true, (16177/125000)⟩⟩, ⟨.polynomial 86, [31, 44, 20, 39, 29, 85, 75], ⟨146, true, (9399/50000)⟩⟩, ⟨.polynomial 30, [87, 40, 33, 86, 9, 51, 78], ⟨168, true, (14733/100000)⟩⟩, ⟨.polynomial 81, [34, 46, 49, 41, 15, 0, 72], ⟨156, true, (169911/1000000)⟩⟩, ⟨.polynomial 32, [28, 52, 100, 87, 49, 85, 62], ⟨278, true, (2037/12500)⟩⟩, ⟨.polynomial 33, [92, 83, 85, 88, 15, 84, 61], ⟨178, true, (111493/1000000)⟩⟩]
def state45 : List Endpoint := [⟨178, true, (111493/1000000)⟩, ⟨278, true, (2037/12500)⟩, ⟨156, true, (169911/1000000)⟩, ⟨168, true, (14733/100000)⟩, ⟨146, true, (9399/50000)⟩, ⟨47, true, (16177/125000)⟩, ⟨257, true, (260031/1000000)⟩, ⟨579, true, (101481/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 34, [108, 84, 91, 32, 13, 7, 76], ⟨379, true, (215649/1000000)⟩⟩, ⟨.polynomial 37, [10, 45, 91], ⟨13, true, (380749/1000000)⟩⟩, ⟨.polynomial 38, [11, 10, 12], ⟨39, true, (400447/1000000)⟩⟩, ⟨.polynomial 84, [110, 11, 51], ⟨49, true, (6764/15625)⟩⟩, ⟨.polynomial 40, [9, 16, 91], ⟨48, true, (406403/1000000)⟩⟩, ⟨.polynomial 85, [48, 13, 52], ⟨79, true, (19379/50000)⟩⟩, ⟨.polynomial 41, [29, 14, 51], ⟨89, true, (240171/500000)⟩⟩, ⟨.polynomial 43, [53, 103, 17], ⟨239, true, (407651/1000000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (407651/1000000)⟩, ⟨89, true, (240171/500000)⟩, ⟨79, true, (19379/50000)⟩, ⟨48, true, (406403/1000000)⟩, ⟨49, true, (6764/15625)⟩, ⟨39, true, (400447/1000000)⟩, ⟨13, true, (380749/1000000)⟩, ⟨379, true, (215649/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 44, [109, 9, 95], ⟨248, true, (2181/6250)⟩⟩, ⟨.polynomial 46, [15, 10, 94], ⟨258, true, (515991/1000000)⟩⟩, ⟨.polynomial 47, [104, 102, 30], ⟨345, true, (294537/1000000)⟩⟩, ⟨.polynomial 48, [105, 10, 30], ⟨349, true, (475013/1000000)⟩⟩, ⟨.polynomial 49, [68, 97, 12], ⟨158, true, (484293/1000000)⟩⟩, ⟨.polynomial 50, [98, 20, 97], ⟨589, true, (194481/500000)⟩⟩, ⟨.polynomial 52, [44], ⟨123, true, (371159/1000000)⟩⟩, ⟨.polynomial 53, [4], ⟨135, false, (705463/1000000)⟩⟩]
def state47 : List Endpoint := [⟨135, false, (705463/1000000)⟩, ⟨123, true, (371159/1000000)⟩, ⟨589, true, (194481/500000)⟩, ⟨158, true, (484293/1000000)⟩, ⟨349, true, (475013/1000000)⟩, ⟨345, true, (294537/1000000)⟩, ⟨258, true, (515991/1000000)⟩, ⟨248, true, (2181/6250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [99, 110, 21, 55, 51, 5], ⟨457, true, (108633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [99, 38, 123, 26, 122, 33, 103], ⟨169, true, (12451/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [99, 108, 62, 27, 53, 7, 106], ⟨456, true, (123151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [100, 109, 63, 28, 15, 7, 33], ⟨469, true, (236669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 110, 64, 29, 32, 109, 20], ⟨678, true, (111339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [102, 111, 65, 30, 15, 20, 61], ⟨679, true, (44997/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [101, 3, 128, 129, 17, 59], ⟨68, true, (80229/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [102, 4, 129, 130, 47, 14, 13], ⟨268, true, (104549/500000)⟩⟩]
def state48 : List Endpoint := [⟨268, true, (104549/500000)⟩, ⟨68, true, (80229/500000)⟩, ⟨679, true, (44997/250000)⟩, ⟨678, true, (111339/1000000)⟩, ⟨469, true, (236669/1000000)⟩, ⟨456, true, (123151/500000)⟩, ⟨169, true, (12451/125000)⟩, ⟨457, true, (108633/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨268, true, (104549/500000)⟩, ⟨68, true, (80229/500000)⟩, ⟨679, true, (44997/250000)⟩, ⟨678, true, (111339/1000000)⟩, ⟨469, true, (236669/1000000)⟩, ⟨456, true, (123151/500000)⟩, ⟨169, true, (12451/125000)⟩, ⟨457, true, (108633/1000000)⟩, ⟨135, false, (705463/1000000)⟩, ⟨123, true, (371159/1000000)⟩, ⟨589, true, (194481/500000)⟩, ⟨158, true, (484293/1000000)⟩, ⟨349, true, (475013/1000000)⟩, ⟨239, true, (407651/1000000)⟩, ⟨89, true, (240171/500000)⟩, ⟨39, true, (400447/1000000)⟩, ⟨13, true, (380749/1000000)⟩, ⟨379, true, (215649/1000000)⟩, ⟨178, true, (111493/1000000)⟩, ⟨278, true, (2037/12500)⟩, ⟨156, true, (169911/1000000)⟩, ⟨168, true, (14733/100000)⟩, ⟨146, true, (9399/50000)⟩, ⟨47, true, (16177/125000)⟩, ⟨579, true, (101481/500000)⟩, ⟨69, true, (3279/31250)⟩, ⟨36, true, (39509/250000)⟩, ⟨369, true, (137483/1000000)⟩, ⟨389, true, (219751/1000000)⟩, ⟨38, true, (12279/100000)⟩, ⟨189, true, (18977/125000)⟩, ⟨139, true, (76433/500000)⟩, ⟨15, true, (10557/62500)⟩, ⟨235, true, (77511/200000)⟩, ⟨346, true, (374161/1000000)⟩, ⟨289, true, (103291/200000)⟩, ⟨259, true, (36281/100000)⟩, ⟨234, true, (371159/1000000)⟩, ⟨58, true, (361029/500000)⟩, ⟨237, true, (185159/1000000)⟩, ⟨569, true, (17681/100000)⟩, ⟨16, true, (129713/1000000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 39, 40, 41, 46, 50, 52, 53, 54, 61, 62, 66, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 22, 41, 93, 98, 37, 9], ⟨236, true, (44517/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [61, 81, 88, 40, 87, 13], ⟨479, true, (10417/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 78, 85, 1, 37, 30, 32], ⟨689, true, (108317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 30, 85, 2, 99, 19, 94], ⟨16, true, (129927/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [60, 77, 23, 91, 99, 97, 5], ⟨67, true, (833/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 25, 88, 89, 92, 12, 48], ⟨467, true, (107557/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [59, 46, 88, 90, 96, 83, 34], ⟨368, true, (68979/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [59, 28, 7, 90, 43, 79, 17], ⟨569, true, (177231/1000000)⟩⟩]
def state49 : List Endpoint := [⟨569, true, (177231/1000000)⟩, ⟨368, true, (68979/500000)⟩, ⟨467, true, (107557/1000000)⟩, ⟨67, true, (833/8000)⟩, ⟨16, true, (129927/1000000)⟩, ⟨689, true, (108317/500000)⟩, ⟨479, true, (10417/62500)⟩, ⟨236, true, (44517/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [59, 15, 86, 88, 17, 96, 93], ⟨127, true, (421381/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [58, 80, 84, 87, 40, 81, 39], ⟨179, true, (24019/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [56, 80, 8, 83, 44, 3, 37], ⟨367, true, (87357/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 81, 35, 82, 105, 40, 26], ⟨37, true, (47431/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [56, 82, 36, 83, 50, 26], ⟨78, true, (46019/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [57, 83, 37, 84, 46, 103, 26], ⟨237, true, (23283/125000)⟩⟩, ⟨.polynomial 54, [9, 17], ⟨58, true, (361157/500000)⟩⟩, ⟨.polynomial 55, [3, 38, 95], ⟨34, true, (459571/1000000)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (459571/1000000)⟩, ⟨58, true, (361157/500000)⟩, ⟨237, true, (23283/125000)⟩, ⟨78, true, (46019/250000)⟩, ⟨37, true, (47431/200000)⟩, ⟨367, true, (87357/500000)⟩, ⟨179, true, (24019/200000)⟩, ⟨127, true, (421381/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 56, [42, 12, 92], ⟨13, true, (380963/1000000)⟩⟩, ⟨.polynomial 0, [110, 109, 22], ⟨45, true, (216151/500000)⟩⟩, ⟨.polynomial 57, [41, 5, 91], ⟨48, true, (101623/250000)⟩⟩, ⟨.polynomial 1, [112, 44, 23], ⟨49, true, (434597/1000000)⟩⟩, ⟨.polynomial 58, [16, 21, 41], ⟨18, true, (87543/200000)⟩⟩, ⟨.polynomial 59, [16, 46, 23], ⟨79, true, (389041/1000000)⟩⟩, ⟨.polynomial 60, [23, 47, 19], ⟨89, true, (24101/50000)⟩⟩, ⟨.polynomial 61, [9, 110, 103], ⟨234, true, (46533/125000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (46533/125000)⟩, ⟨89, true, (24101/50000)⟩, ⟨79, true, (389041/1000000)⟩, ⟨18, true, (87543/200000)⟩, ⟨49, true, (434597/1000000)⟩, ⟨48, true, (101623/250000)⟩, ⟨45, true, (216151/500000)⟩, ⟨13, true, (380963/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [108, 106, 16], ⟨259, true, (363231/1000000)⟩⟩, ⟨.polynomial 65, [25, 107, 22], ⟨289, true, (129683/250000)⟩⟩, ⟨.polynomial 66, [106, 104, 33], ⟨345, true, (294633/1000000)⟩⟩, ⟨.polynomial 67, [107, 16, 21], ⟨346, true, (375271/1000000)⟩⟩, ⟨.polynomial 68, [108, 45, 26], ⟨349, true, (475321/1000000)⟩⟩, ⟨.polynomial 4, [127, 14, 126, 58, 97], ⟨28, true, (24081/200000)⟩⟩, ⟨.polynomial 6, [123, 15, 11, 122, 95], ⟨68, true, (160507/1000000)⟩⟩, ⟨.polynomial 8, [7, 110, 40, 4, 81], ⟨235, true, (97321/250000)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (97321/250000)⟩, ⟨68, true, (160507/1000000)⟩, ⟨28, true, (24081/200000)⟩, ⟨349, true, (475321/1000000)⟩, ⟨346, true, (375271/1000000)⟩, ⟨345, true, (294633/1000000)⟩, ⟨289, true, (129683/250000)⟩, ⟨259, true, (363231/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨235, true, (97321/250000)⟩, ⟨68, true, (160507/1000000)⟩, ⟨28, true, (24081/200000)⟩, ⟨349, true, (475321/1000000)⟩, ⟨346, true, (375271/1000000)⟩, ⟨345, true, (294633/1000000)⟩, ⟨289, true, (129683/250000)⟩, ⟨259, true, (363231/1000000)⟩, ⟨234, true, (46533/125000)⟩, ⟨89, true, (24101/50000)⟩, ⟨79, true, (389041/1000000)⟩, ⟨18, true, (87543/200000)⟩, ⟨49, true, (434597/1000000)⟩, ⟨45, true, (216151/500000)⟩, ⟨13, true, (380963/1000000)⟩, ⟨34, true, (459571/1000000)⟩, ⟨58, true, (361157/500000)⟩, ⟨237, true, (23283/125000)⟩, ⟨37, true, (47431/200000)⟩, ⟨179, true, (24019/200000)⟩, ⟨127, true, (421381/1000000)⟩, ⟨569, true, (177231/1000000)⟩, ⟨67, true, (833/8000)⟩, ⟨16, true, (129927/1000000)⟩, ⟨689, true, (108317/500000)⟩, ⟨236, true, (44517/250000)⟩, ⟨679, true, (44997/250000)⟩, ⟨469, true, (236669/1000000)⟩, ⟨169, true, (12451/125000)⟩, ⟨135, false, (705463/1000000)⟩, ⟨123, true, (371159/1000000)⟩, ⟨589, true, (194481/500000)⟩, ⟨158, true, (484293/1000000)⟩, ⟨178, true, (111493/1000000)⟩, ⟨156, true, (169911/1000000)⟩, ⟨47, true, (16177/125000)⟩, ⟨15, true, (10557/62500)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 23, 24, 27, 28, 29, 31, 34, 36, 38, 40, 41, 42, 43, 50, 52, 55, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 9, [5, 71, 4, 74, 45], ⟨356, true, (144741/500000)⟩⟩, ⟨.polynomial 70, [14, 76, 36, 6, 65], ⟨457, true, (108689/1000000)⟩⟩, ⟨.polynomial 13, [84, 5, 83, 77, 57], ⟨479, true, (166723/1000000)⟩⟩, ⟨.polynomial 71, [39, 34, 19, 70, 43], ⟨59, true, (87717/500000)⟩⟩, ⟨.polynomial 15, [18, 71, 90, 78, 46], ⟨15, true, (84583/500000)⟩⟩, ⟨.polynomial 15, [19, 72, 91, 79, 63], ⟨139, true, (19137/125000)⟩⟩, ⟨.polynomial 16, [17, 73, 92, 38, 64], ⟨189, true, (75999/500000)⟩⟩, ⟨.polynomial 72, [83, 74, 1, 76, 36], ⟨149, true, (56637/500000)⟩⟩]
def state53 : List Endpoint := [⟨149, true, (56637/500000)⟩, ⟨189, true, (75999/500000)⟩, ⟨139, true, (19137/125000)⟩, ⟨15, true, (84583/500000)⟩, ⟨59, true, (87717/500000)⟩, ⟨479, true, (166723/1000000)⟩, ⟨457, true, (108689/1000000)⟩, ⟨356, true, (144741/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 19, [10, 80, 24, 93, 57], ⟨38, true, (24569/200000)⟩⟩, ⟨.polynomial 20, [25, 74, 18, 75, 48], ⟨78, true, (46093/250000)⟩⟩, ⟨.polynomial 21, [95, 41, 16, 82, 59], ⟨389, true, (55133/250000)⟩⟩, ⟨.polynomial 23, [82, 23, 39, 26, 5, 99, 70], ⟨369, true, (17239/125000)⟩⟩, ⟨.polynomial 73, [20, 35, 88, 102, 42, 100, 64], ⟨36, true, (79279/500000)⟩⟩, ⟨.polynomial 74, [6, 100, 44, 36, 80, 14, 53], ⟨69, true, (52547/500000)⟩⟩, ⟨.polynomial 25, [80, 95, 79, 98, 45, 96, 65], ⟨579, true, (50743/250000)⟩⟩, ⟨.polynomial 75, [20, 35, 84, 32, 89, 97, 60], ⟨257, true, (260921/1000000)⟩⟩]
def state54 : List Endpoint := [⟨257, true, (260921/1000000)⟩, ⟨579, true, (50743/250000)⟩, ⟨69, true, (52547/500000)⟩, ⟨36, true, (79279/500000)⟩, ⟨369, true, (17239/125000)⟩, ⟨389, true, (55133/250000)⟩, ⟨78, true, (46093/250000)⟩, ⟨38, true, (24569/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 80, [108, 84, 32, 98, 18, 14, 65], ⟨47, true, (64739/500000)⟩⟩, ⟨.polynomial 86, [32, 45, 20, 40, 29, 88, 78], ⟨146, true, (188839/1000000)⟩⟩, ⟨.polynomial 30, [90, 41, 34, 89, 9, 52, 81], ⟨168, true, (73773/500000)⟩⟩, ⟨.polynomial 81, [35, 47, 50, 42, 15, 0, 75], ⟨156, true, (34037/200000)⟩⟩, ⟨.polynomial 32, [28, 53, 103, 90, 50, 88, 65], ⟨278, true, (32683/200000)⟩⟩, ⟨.polynomial 33, [95, 86, 88, 91, 15, 87, 64], ⟨178, true, (4461/40000)⟩⟩, ⟨.polynomial 34, [111, 87, 94, 32, 13, 7, 79], ⟨379, true, (13517/62500)⟩⟩, ⟨.polynomial 37, [10, 46, 94], ⟨13, true, (76297/200000)⟩⟩]
def state55 : List Endpoint := [⟨13, true, (76297/200000)⟩, ⟨379, true, (13517/62500)⟩, ⟨178, true, (4461/40000)⟩, ⟨278, true, (32683/200000)⟩, ⟨156, true, (34037/200000)⟩, ⟨168, true, (73773/500000)⟩, ⟨146, true, (188839/1000000)⟩, ⟨47, true, (64739/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 38, [11, 10, 12], ⟨39, true, (100391/250000)⟩⟩, ⟨.polynomial 84, [113, 11, 52], ⟨49, true, (434763/1000000)⟩⟩, ⟨.polynomial 40, [9, 16, 94], ⟨48, true, (8137/20000)⟩⟩, ⟨.polynomial 85, [49, 13, 53], ⟨79, true, (389207/1000000)⟩⟩, ⟨.polynomial 41, [29, 14, 52], ⟨89, true, (96447/200000)⟩⟩, ⟨.polynomial 43, [54, 106, 17], ⟨239, true, (20449/50000)⟩⟩, ⟨.polynomial 44, [112, 9, 98], ⟨248, true, (69883/200000)⟩⟩, ⟨.polynomial 46, [15, 10, 97], ⟨258, true, (64667/125000)⟩⟩]
def state56 : List Endpoint := [⟨258, true, (64667/125000)⟩, ⟨248, true, (69883/200000)⟩, ⟨239, true, (20449/50000)⟩, ⟨89, true, (96447/200000)⟩, ⟨79, true, (389207/1000000)⟩, ⟨48, true, (8137/20000)⟩, ⟨49, true, (434763/1000000)⟩, ⟨39, true, (100391/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 47, [107, 105, 30], ⟨345, true, (294689/1000000)⟩⟩, ⟨.polynomial 48, [108, 10, 30], ⟨349, true, (95199/200000)⟩⟩, ⟨.polynomial 49, [71, 100, 12], ⟨158, true, (19373/40000)⟩⟩, ⟨.polynomial 50, [101, 20, 100], ⟨589, true, (97243/250000)⟩⟩, ⟨.polynomial 52, [44], ⟨123, true, (46533/125000)⟩⟩, ⟨.polynomial 53, [4], ⟨135, false, (705311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [102, 113, 21, 56, 51, 5], ⟨457, true, (27181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [102, 38, 126, 26, 125, 33, 106], ⟨169, true, (49817/500000)⟩⟩]
def state57 : List Endpoint := [⟨169, true, (49817/500000)⟩, ⟨457, true, (27181/250000)⟩, ⟨135, false, (705311/1000000)⟩, ⟨123, true, (46533/125000)⟩, ⟨589, true, (97243/250000)⟩, ⟨158, true, (19373/40000)⟩, ⟨349, true, (95199/200000)⟩, ⟨345, true, (294689/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [102, 111, 63, 27, 53, 7, 109], ⟨456, true, (15401/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [103, 112, 64, 28, 15, 7, 33], ⟨469, true, (2967/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [104, 113, 65, 29, 32, 112, 20], ⟨678, true, (111421/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [105, 114, 66, 30, 15, 20, 62], ⟨679, true, (2821/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [104, 3, 131, 132, 17, 60], ⟨68, true, (80279/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [105, 4, 132, 133, 47, 14, 13], ⟨268, true, (3272/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [105, 28, 69, 134, 139, 54, 9], ⟨236, true, (22311/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [102, 122, 129, 64, 128, 13], ⟨479, true, (83417/500000)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (83417/500000)⟩, ⟨236, true, (22311/125000)⟩, ⟨268, true, (3272/15625)⟩, ⟨68, true, (80279/500000)⟩, ⟨679, true, (2821/15625)⟩, ⟨678, true, (111421/1000000)⟩, ⟨469, true, (2967/12500)⟩, ⟨456, true, (15401/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨479, true, (83417/500000)⟩, ⟨236, true, (22311/125000)⟩, ⟨268, true, (3272/15625)⟩, ⟨68, true, (80279/500000)⟩, ⟨679, true, (2821/15625)⟩, ⟨678, true, (111421/1000000)⟩, ⟨469, true, (2967/12500)⟩, ⟨456, true, (15401/62500)⟩, ⟨169, true, (49817/500000)⟩, ⟨457, true, (27181/250000)⟩, ⟨135, false, (705311/1000000)⟩, ⟨123, true, (46533/125000)⟩, ⟨589, true, (97243/250000)⟩, ⟨158, true, (19373/40000)⟩, ⟨239, true, (20449/50000)⟩, ⟨89, true, (96447/200000)⟩, ⟨39, true, (100391/250000)⟩, ⟨13, true, (76297/200000)⟩, ⟨379, true, (13517/62500)⟩, ⟨178, true, (4461/40000)⟩, ⟨278, true, (32683/200000)⟩, ⟨156, true, (34037/200000)⟩, ⟨168, true, (73773/500000)⟩, ⟨47, true, (64739/500000)⟩, ⟨579, true, (50743/250000)⟩, ⟨69, true, (52547/500000)⟩, ⟨36, true, (79279/500000)⟩, ⟨369, true, (17239/125000)⟩, ⟨389, true, (55133/250000)⟩, ⟨38, true, (24569/200000)⟩, ⟨189, true, (75999/500000)⟩, ⟨139, true, (19137/125000)⟩, ⟨15, true, (84583/500000)⟩, ⟨235, true, (97321/250000)⟩, ⟨346, true, (375271/1000000)⟩, ⟨289, true, (129683/250000)⟩, ⟨259, true, (363231/1000000)⟩, ⟨58, true, (361157/500000)⟩, ⟨569, true, (177231/1000000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨358, false, (40734612599/100000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨128, false, (199674775029/250000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 39, 41, 42, 43, 48, 52, 54, 55, 64, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 73, 80, 1, 35, 28, 30], ⟨689, true, (10861/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 28, 80, 2, 94, 18, 89], ⟨16, true, (130021/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [55, 72, 22, 86, 94, 92, 5], ⟨67, true, (104141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 24, 83, 84, 87, 12, 43], ⟨467, true, (6723/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [54, 42, 83, 85, 91, 78, 32], ⟨368, true, (13807/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [54, 27, 7, 85, 41, 74, 17], ⟨569, true, (177383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 15, 81, 83, 17, 91, 88], ⟨127, true, (422023/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [53, 75, 79, 82, 38, 76, 37], ⟨179, true, (12019/100000)⟩⟩]
def state59 : List Endpoint := [⟨179, true, (12019/100000)⟩, ⟨127, true, (422023/1000000)⟩, ⟨569, true, (177383/1000000)⟩, ⟨368, true, (13807/100000)⟩, ⟨467, true, (6723/62500)⟩, ⟨67, true, (104141/1000000)⟩, ⟨16, true, (130021/1000000)⟩, ⟨689, true, (10861/50000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [51, 75, 8, 78, 42, 3, 35], ⟨367, true, (175161/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 76, 33, 77, 100, 38, 25], ⟨37, true, (59341/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [51, 77, 34, 78, 47, 25], ⟨78, true, (36881/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [52, 78, 35, 79, 44, 98, 25], ⟨237, true, (46683/250000)⟩⟩, ⟨.polynomial 54, [9, 17], ⟨58, true, (180603/250000)⟩⟩, ⟨.polynomial 55, [3, 36, 90], ⟨34, true, (229921/500000)⟩⟩, ⟨.polynomial 56, [40, 12, 87], ⟨13, true, (381579/1000000)⟩⟩, ⟨.polynomial 0, [105, 104, 22], ⟨45, true, (13513/31250)⟩⟩]
def state60 : List Endpoint := [⟨45, true, (13513/31250)⟩, ⟨13, true, (381579/1000000)⟩, ⟨34, true, (229921/500000)⟩, ⟨58, true, (180603/250000)⟩, ⟨237, true, (46683/250000)⟩, ⟨78, true, (36881/200000)⟩, ⟨37, true, (59341/250000)⟩, ⟨367, true, (175161/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 57, [39, 5, 86], ⟨48, true, (406883/1000000)⟩⟩, ⟨.polynomial 1, [107, 42, 23], ⟨49, true, (217727/500000)⟩⟩, ⟨.polynomial 58, [16, 21, 40], ⟨18, true, (701/1600)⟩⟩, ⟨.polynomial 59, [16, 44, 23], ⟨79, true, (389779/1000000)⟩⟩, ⟨.polynomial 60, [23, 45, 19], ⟨89, true, (60359/125000)⟩⟩, ⟨.polynomial 61, [9, 105, 98], ⟨234, true, (93183/250000)⟩⟩, ⟨.polynomial 65, [24, 101, 21], ⟨289, true, (129907/250000)⟩⟩, ⟨.polynomial 66, [100, 98, 32], ⟨345, true, (73681/250000)⟩⟩]
def state61 : List Endpoint := [⟨345, true, (73681/250000)⟩, ⟨289, true, (129907/250000)⟩, ⟨234, true, (93183/250000)⟩, ⟨89, true, (60359/125000)⟩, ⟨79, true, (389779/1000000)⟩, ⟨18, true, (701/1600)⟩, ⟨49, true, (217727/500000)⟩, ⟨48, true, (406883/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [101, 15, 20], ⟨346, true, (375729/1000000)⟩⟩, ⟨.polynomial 68, [102, 43, 25], ⟨349, true, (238053/500000)⟩⟩, ⟨.polynomial 4, [121, 13, 120, 55, 91], ⟨28, true, (60217/500000)⟩⟩, ⟨.polynomial 6, [117, 14, 10, 116, 89], ⟨68, true, (2509/15625)⟩⟩, ⟨.polynomial 8, [6, 104, 39, 4, 75], ⟨235, true, (390049/1000000)⟩⟩, ⟨.polynomial 9, [5, 102, 4, 105, 76], ⟨356, true, (72451/250000)⟩⟩, ⟨.polynomial 70, [14, 107, 53, 6, 96], ⟨457, true, (21749/200000)⟩⟩, ⟨.polynomial 13, [115, 5, 114, 108, 88], ⟨479, true, (166853/1000000)⟩⟩]
def state62 : List Endpoint := [⟨479, true, (166853/1000000)⟩, ⟨457, true, (21749/200000)⟩, ⟨356, true, (72451/250000)⟩, ⟨235, true, (390049/1000000)⟩, ⟨68, true, (2509/15625)⟩, ⟨28, true, (60217/500000)⟩, ⟨349, true, (238053/500000)⟩, ⟨346, true, (375729/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨479, true, (166853/1000000)⟩, ⟨457, true, (21749/200000)⟩, ⟨356, true, (72451/250000)⟩, ⟨235, true, (390049/1000000)⟩, ⟨68, true, (2509/15625)⟩, ⟨28, true, (60217/500000)⟩, ⟨349, true, (238053/500000)⟩, ⟨346, true, (375729/1000000)⟩, ⟨345, true, (73681/250000)⟩, ⟨289, true, (129907/250000)⟩, ⟨234, true, (93183/250000)⟩, ⟨89, true, (60359/125000)⟩, ⟨79, true, (389779/1000000)⟩, ⟨18, true, (701/1600)⟩, ⟨49, true, (217727/500000)⟩, ⟨45, true, (13513/31250)⟩, ⟨13, true, (381579/1000000)⟩, ⟨34, true, (229921/500000)⟩, ⟨58, true, (180603/250000)⟩, ⟨237, true, (46683/250000)⟩, ⟨37, true, (59341/250000)⟩, ⟨179, true, (12019/100000)⟩, ⟨127, true, (422023/1000000)⟩, ⟨569, true, (177383/1000000)⟩, ⟨67, true, (104141/1000000)⟩, ⟨16, true, (130021/1000000)⟩, ⟨689, true, (10861/50000)⟩, ⟨236, true, (22311/125000)⟩, ⟨679, true, (2821/15625)⟩, ⟨469, true, (2967/12500)⟩, ⟨169, true, (49817/500000)⟩, ⟨135, false, (705311/1000000)⟩, ⟨123, true, (46533/125000)⟩, ⟨589, true, (97243/250000)⟩, ⟨158, true, (19373/40000)⟩, ⟨178, true, (4461/40000)⟩, ⟨156, true, (34037/200000)⟩, ⟨15, true, (84583/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨139, false, (1021080159237/2000000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨245, true, (155341476389/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 29, 30, 31, 33, 36, 38, 40, 42, 43, 44, 45, 51, 53, 64, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 71, [37, 33, 18, 66, 41], ⟨59, true, (175579/1000000)⟩⟩, ⟨.polynomial 15, [17, 67, 86, 74, 44], ⟨15, true, (84639/500000)⟩⟩, ⟨.polynomial 15, [18, 68, 87, 75, 59], ⟨139, true, (76599/500000)⟩⟩, ⟨.polynomial 16, [16, 69, 88, 37, 60], ⟨189, true, (152071/1000000)⟩⟩, ⟨.polynomial 72, [79, 70, 1, 72, 35], ⟨149, true, (56663/500000)⟩⟩, ⟨.polynomial 19, [10, 76, 23, 89, 53], ⟨38, true, (61433/500000)⟩⟩, ⟨.polynomial 20, [24, 70, 17, 71, 46], ⟨78, true, (92259/500000)⟩⟩, ⟨.polynomial 21, [91, 40, 16, 78, 55], ⟨389, true, (110419/500000)⟩⟩]
def state63 : List Endpoint := [⟨389, true, (110419/500000)⟩, ⟨78, true, (92259/500000)⟩, ⟨38, true, (61433/500000)⟩, ⟨149, true, (56663/500000)⟩, ⟨189, true, (152071/1000000)⟩, ⟨139, true, (76599/500000)⟩, ⟨15, true, (84639/500000)⟩, ⟨59, true, (175579/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 23, [78, 22, 38, 25, 5, 95, 66], ⟨369, true, (17261/125000)⟩⟩, ⟨.polynomial 73, [19, 34, 84, 98, 41, 96, 60], ⟨36, true, (158793/1000000)⟩⟩, ⟨.polynomial 74, [6, 96, 43, 35, 76, 14, 51], ⟨69, true, (52581/500000)⟩⟩, ⟨.polynomial 25, [76, 91, 75, 94, 44, 92, 61], ⟨579, true, (101487/500000)⟩⟩, ⟨.polynomial 75, [20, 34, 80, 31, 85, 93, 57], ⟨257, true, (261313/1000000)⟩⟩, ⟨.polynomial 80, [104, 80, 31, 94, 18, 14, 61], ⟨47, true, (129501/1000000)⟩⟩, ⟨.polynomial 86, [31, 44, 20, 39, 28, 84, 74], ⟨146, true, (94589/500000)⟩⟩, ⟨.polynomial 30, [86, 40, 33, 85, 9, 51, 77], ⟨168, true, (9227/62500)⟩⟩]
def state64 : List Endpoint := [⟨168, true, (9227/62500)⟩, ⟨146, true, (94589/500000)⟩, ⟨47, true, (129501/1000000)⟩, ⟨257, true, (261313/1000000)⟩, ⟨579, true, (101487/500000)⟩, ⟨69, true, (52581/500000)⟩, ⟨36, true, (158793/1000000)⟩, ⟨369, true, (17261/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [34, 46, 49, 41, 15, 0, 71], ⟨156, true, (170303/1000000)⟩⟩, ⟨.polynomial 32, [27, 52, 99, 86, 49, 84, 62], ⟨278, true, (81811/500000)⟩⟩, ⟨.polynomial 33, [91, 82, 84, 87, 15, 83, 62], ⟨178, true, (111539/1000000)⟩⟩, ⟨.polynomial 34, [107, 83, 90, 31, 13, 7, 75], ⟨379, true, (108257/500000)⟩⟩, ⟨.polynomial 37, [10, 45, 90], ⟨13, true, (190907/500000)⟩⟩, ⟨.polynomial 38, [11, 10, 12], ⟨39, true, (402043/1000000)⟩⟩, ⟨.polynomial 84, [109, 11, 51], ⟨49, true, (217761/500000)⟩⟩, ⟨.polynomial 40, [9, 16, 90], ⟨48, true, (407019/1000000)⟩⟩]
def state65 : List Endpoint := [⟨48, true, (407019/1000000)⟩, ⟨49, true, (217761/500000)⟩, ⟨39, true, (402043/1000000)⟩, ⟨13, true, (190907/500000)⟩, ⟨379, true, (108257/500000)⟩, ⟨178, true, (111539/1000000)⟩, ⟨278, true, (81811/500000)⟩, ⟨156, true, (170303/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 85, [48, 13, 52], ⟨79, true, (389847/1000000)⟩⟩, ⟨.polynomial 41, [29, 14, 51], ⟨89, true, (241479/500000)⟩⟩, ⟨.polynomial 43, [53, 102, 17], ⟨239, true, (51197/125000)⟩⟩, ⟨.polynomial 44, [108, 9, 94], ⟨248, true, (174811/500000)⟩⟩, ⟨.polynomial 46, [15, 10, 93], ⟨258, true, (103587/200000)⟩⟩, ⟨.polynomial 47, [103, 101, 30], ⟨345, true, (58949/200000)⟩⟩, ⟨.polynomial 48, [104, 10, 30], ⟨349, true, (476367/1000000)⟩⟩, ⟨.polynomial 49, [69, 96, 12], ⟨158, true, (484339/1000000)⟩⟩]
def state66 : List Endpoint := [⟨158, true, (484339/1000000)⟩, ⟨349, true, (476367/1000000)⟩, ⟨345, true, (58949/200000)⟩, ⟨258, true, (103587/200000)⟩, ⟨248, true, (174811/500000)⟩, ⟨239, true, (51197/125000)⟩, ⟨89, true, (241479/500000)⟩, ⟨79, true, (389847/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 50, [97, 20, 96], ⟨589, true, (194487/500000)⟩⟩, ⟨.polynomial 52, [43], ⟨123, true, (93183/250000)⟩⟩, ⟨.polynomial 53, [4], ⟨135, false, (141051/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [98, 109, 21, 55, 50, 5], ⟨457, true, (108759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [98, 38, 122, 26, 121, 33, 102], ⟨169, true, (19929/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [98, 107, 62, 27, 52, 7, 105], ⟨456, true, (246461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [99, 108, 63, 28, 15, 7, 33], ⟨469, true, (5941/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [100, 109, 64, 29, 32, 108, 20], ⟨678, true, (111453/1000000)⟩⟩]
def state67 : List Endpoint := [⟨678, true, (111453/1000000)⟩, ⟨469, true, (5941/25000)⟩, ⟨456, true, (246461/1000000)⟩, ⟨169, true, (19929/200000)⟩, ⟨457, true, (108759/1000000)⟩, ⟨135, false, (141051/200000)⟩, ⟨123, true, (93183/250000)⟩, ⟨589, true, (194487/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨678, true, (111453/1000000)⟩, ⟨469, true, (5941/25000)⟩, ⟨456, true, (246461/1000000)⟩, ⟨169, true, (19929/200000)⟩, ⟨457, true, (108759/1000000)⟩, ⟨135, false, (141051/200000)⟩, ⟨123, true, (93183/250000)⟩, ⟨589, true, (194487/500000)⟩, ⟨158, true, (484339/1000000)⟩, ⟨349, true, (476367/1000000)⟩, ⟨258, true, (103587/200000)⟩, ⟨248, true, (174811/500000)⟩, ⟨239, true, (51197/125000)⟩, ⟨89, true, (241479/500000)⟩, ⟨79, true, (389847/1000000)⟩, ⟨48, true, (407019/1000000)⟩, ⟨39, true, (402043/1000000)⟩, ⟨13, true, (190907/500000)⟩, ⟨379, true, (108257/500000)⟩, ⟨178, true, (111539/1000000)⟩, ⟨278, true, (81811/500000)⟩, ⟨156, true, (170303/1000000)⟩, ⟨168, true, (9227/62500)⟩, ⟨146, true, (94589/500000)⟩, ⟨47, true, (129501/1000000)⟩, ⟨579, true, (101487/500000)⟩, ⟨69, true, (52581/500000)⟩, ⟨36, true, (158793/1000000)⟩, ⟨369, true, (17261/125000)⟩, ⟨389, true, (110419/500000)⟩, ⟨38, true, (61433/500000)⟩, ⟨189, true, (152071/1000000)⟩, ⟨15, true, (84639/500000)⟩, ⟨235, true, (390049/1000000)⟩, ⟨28, true, (60217/500000)⟩, ⟨346, true, (375729/1000000)⟩, ⟨289, true, (129907/250000)⟩, ⟨234, true, (93183/250000)⟩, ⟨58, true, (180603/250000)⟩, ⟨237, true, (46683/250000)⟩, ⟨179, true, (12019/100000)⟩, ⟨569, true, (177383/1000000)⟩, ⟨16, true, (130021/1000000)⟩, ⟨157, true, (1399/5000)⟩, ⟨147, true, (5941/31250)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨489, false, (74164290177/125000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨345, false, (222081409553/500000000000)⟩, ⟨259, false, (161737/250000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨125, false, (90035346729/125000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (385688621057/1000000000000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 36, 38, 43, 45, 47, 49, 50, 58, 59, 61, 63, 65, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 74, 42, 27, 14, 18, 40], ⟨679, true, (90383/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 3, 90, 91, 16, 39], ⟨68, true, (40149/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [65, 4, 91, 92, 36, 13, 12], ⟨268, true, (26193/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [65, 26, 45, 93, 98, 40, 9], ⟨236, true, (178667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [62, 82, 89, 43, 88, 13], ⟨479, true, (10431/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 79, 86, 1, 41, 34, 36], ⟨689, true, (217451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 34, 86, 2, 99, 23, 94], ⟨16, true, (130063/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [61, 78, 27, 92, 99, 97, 5], ⟨67, true, (104147/1000000)⟩⟩]
def state68 : List Endpoint := [⟨67, true, (104147/1000000)⟩, ⟨16, true, (130063/1000000)⟩, ⟨689, true, (217451/1000000)⟩, ⟨479, true, (10431/62500)⟩, ⟨236, true, (178667/1000000)⟩, ⟨268, true, (26193/125000)⟩, ⟨68, true, (40149/250000)⟩, ⟨679, true, (90383/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [61, 29, 89, 90, 93, 12, 52], ⟨467, true, (107573/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [60, 50, 89, 91, 96, 84, 38], ⟨368, true, (69057/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 14, 86, 88, 16, 96, 93], ⟨127, true, (84459/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [58, 79, 6, 82, 46, 1, 39], ⟨367, true, (10959/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 80, 37, 81, 103, 42, 28], ⟨37, true, (59363/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [58, 81, 38, 82, 51, 26], ⟨78, true, (184531/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [59, 82, 39, 83, 47, 101, 26], ⟨237, true, (9347/50000)⟩⟩, ⟨.polynomial 54, [7, 15], ⟨58, true, (14449/20000)⟩⟩]
def state69 : List Endpoint := [⟨58, true, (14449/20000)⟩, ⟨237, true, (9347/50000)⟩, ⟨78, true, (184531/1000000)⟩, ⟨37, true, (59363/250000)⟩, ⟨367, true, (10959/62500)⟩, ⟨127, true, (84459/200000)⟩, ⟨368, true, (69057/500000)⟩, ⟨467, true, (107573/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨58, true, (14449/20000)⟩, ⟨237, true, (9347/50000)⟩, ⟨78, true, (184531/1000000)⟩, ⟨37, true, (59363/250000)⟩, ⟨367, true, (10959/62500)⟩, ⟨127, true, (84459/200000)⟩, ⟨467, true, (107573/1000000)⟩, ⟨67, true, (104147/1000000)⟩, ⟨16, true, (130063/1000000)⟩, ⟨689, true, (217451/1000000)⟩, ⟨479, true, (10431/62500)⟩, ⟨236, true, (178667/1000000)⟩, ⟨268, true, (26193/125000)⟩, ⟨68, true, (40149/250000)⟩, ⟨679, true, (90383/500000)⟩, ⟨469, true, (5941/25000)⟩, ⟨456, true, (246461/1000000)⟩, ⟨169, true, (19929/200000)⟩, ⟨457, true, (108759/1000000)⟩, ⟨135, false, (141051/200000)⟩, ⟨123, true, (93183/250000)⟩, ⟨589, true, (194487/500000)⟩, ⟨158, true, (484339/1000000)⟩, ⟨379, true, (108257/500000)⟩, ⟨178, true, (111539/1000000)⟩, ⟨156, true, (170303/1000000)⟩, ⟨168, true, (9227/62500)⟩, ⟨47, true, (129501/1000000)⟩, ⟨579, true, (101487/500000)⟩, ⟨69, true, (52581/500000)⟩, ⟨36, true, (158793/1000000)⟩, ⟨38, true, (61433/500000)⟩, ⟨15, true, (84639/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨89, false, (87181/100000)⟩, ⟨58, false, (87181/100000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 34, 35, 37, 38, 40, 41, 42, 43, 46, 48, 59, 61, 62, 64, 65, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 55, [3, 27, 63], ⟨34, true, (459953/1000000)⟩⟩, ⟨.polynomial 56, [31, 9, 60], ⟨13, true, (11933/31250)⟩⟩, ⟨.polynomial 0, [75, 74, 18], ⟨45, true, (432461/1000000)⟩⟩, ⟨.polynomial 57, [30, 5, 59], ⟨48, true, (50879/125000)⟩⟩, ⟨.polynomial 1, [77, 33, 19], ⟨49, true, (217901/500000)⟩⟩, ⟨.polynomial 58, [13, 18, 31], ⟨18, true, (438291/1000000)⟩⟩, ⟨.polynomial 59, [13, 35, 20], ⟨79, true, (15603/40000)⟩⟩, ⟨.polynomial 60, [20, 36, 16], ⟨89, true, (483209/1000000)⟩⟩]
def state70 : List Endpoint := [⟨89, true, (483209/1000000)⟩, ⟨79, true, (15603/40000)⟩, ⟨18, true, (438291/1000000)⟩, ⟨49, true, (217901/500000)⟩, ⟨48, true, (50879/125000)⟩, ⟨45, true, (432461/1000000)⟩, ⟨13, true, (11933/31250)⟩, ⟨34, true, (459953/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [9, 76, 71], ⟨234, true, (18647/50000)⟩⟩, ⟨.polynomial 65, [21, 74, 18], ⟨289, true, (103999/200000)⟩⟩, ⟨.polynomial 66, [73, 71, 28], ⟨345, true, (294759/1000000)⟩⟩, ⟨.polynomial 67, [74, 15, 17], ⟨346, true, (375917/1000000)⟩⟩, ⟨.polynomial 68, [75, 35, 22], ⟨349, true, (47641/100000)⟩⟩, ⟨.polynomial 4, [91, 13, 90, 44, 64], ⟨28, true, (60223/500000)⟩⟩, ⟨.polynomial 6, [87, 14, 10, 86, 62], ⟨68, true, (160603/1000000)⟩⟩, ⟨.polynomial 8, [6, 77, 35, 4, 52], ⟨235, true, (195189/500000)⟩⟩]
def state71 : List Endpoint := [⟨235, true, (195189/500000)⟩, ⟨68, true, (160603/1000000)⟩, ⟨28, true, (60223/500000)⟩, ⟨349, true, (47641/100000)⟩, ⟨346, true, (375917/1000000)⟩, ⟨345, true, (294759/1000000)⟩, ⟨289, true, (103999/200000)⟩, ⟨234, true, (18647/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 9, [5, 75, 4, 78, 53], ⟨356, true, (18121/62500)⟩⟩, ⟨.polynomial 70, [14, 80, 44, 6, 69], ⟨457, true, (108767/1000000)⟩⟩, ⟨.polynomial 13, [86, 5, 85, 81, 61], ⟨479, true, (166903/1000000)⟩⟩, ⟨.polynomial 71, [51, 40, 19, 74, 54], ⟨59, true, (175641/1000000)⟩⟩, ⟨.polynomial 15, [18, 75, 91, 82, 66], ⟨139, true, (153243/1000000)⟩⟩, ⟨.polynomial 16, [15, 76, 92, 43, 67], ⟨189, true, (1521/10000)⟩⟩, ⟨.polynomial 72, [86, 77, 1, 79, 41], ⟨149, true, (113347/1000000)⟩⟩, ⟨.polynomial 19, [9, 83, 23, 93, 61], ⟨38, true, (61437/500000)⟩⟩]
def state72 : List Endpoint := [⟨38, true, (61437/500000)⟩, ⟨149, true, (113347/1000000)⟩, ⟨189, true, (1521/10000)⟩, ⟨139, true, (153243/1000000)⟩, ⟨59, true, (175641/1000000)⟩, ⟨479, true, (166903/1000000)⟩, ⟨457, true, (108767/1000000)⟩, ⟨356, true, (18121/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 20, [24, 77, 16, 78, 58], ⟨78, true, (7383/40000)⟩⟩, ⟨.polynomial 21, [95, 46, 15, 85, 63], ⟨389, true, (220963/1000000)⟩⟩, ⟨.polynomial 23, [85, 21, 43, 25, 5, 99, 73], ⟨369, true, (1727/12500)⟩⟩, ⟨.polynomial 73, [18, 35, 91, 102, 47, 100, 67], ⟨36, true, (31779/200000)⟩⟩, ⟨.polynomial 74, [6, 100, 49, 36, 83, 13, 63], ⟨69, true, (10519/100000)⟩⟩, ⟨.polynomial 75, [18, 34, 86, 30, 91, 97, 66], ⟨257, true, (261479/1000000)⟩⟩, ⟨.polynomial 80, [107, 86, 30, 98, 16, 12, 68], ⟨47, true, (12951/100000)⟩⟩, ⟨.polynomial 86, [30, 48, 18, 39, 26, 90, 80], ⟨146, true, (47329/250000)⟩⟩]
def state73 : List Endpoint := [⟨146, true, (47329/250000)⟩, ⟨47, true, (12951/100000)⟩, ⟨257, true, (261479/1000000)⟩, ⟨69, true, (10519/100000)⟩, ⟨36, true, (31779/200000)⟩, ⟨369, true, (1727/12500)⟩, ⟨389, true, (220963/1000000)⟩, ⟨78, true, (7383/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 30, [92, 40, 32, 91, 8, 57, 83], ⟨168, true, (147669/1000000)⟩⟩, ⟨.polynomial 81, [33, 50, 54, 41, 13, 0, 77], ⟨156, true, (85177/500000)⟩⟩, ⟨.polynomial 32, [25, 58, 103, 92, 54, 90, 71], ⟨278, true, (163711/1000000)⟩⟩, ⟨.polynomial 33, [97, 88, 90, 93, 14, 89, 71], ⟨178, true, (55773/500000)⟩⟩, ⟨.polynomial 34, [110, 89, 96, 29, 12, 64, 81], ⟨379, true, (21661/100000)⟩⟩, ⟨.polynomial 37, [9, 45, 96], ⟨13, true, (190979/500000)⟩⟩, ⟨.polynomial 38, [10, 9, 11], ⟨39, true, (80449/200000)⟩⟩, ⟨.polynomial 84, [112, 10, 54], ⟨49, true, (43583/100000)⟩⟩]
def state74 : List Endpoint := [⟨49, true, (43583/100000)⟩, ⟨39, true, (80449/200000)⟩, ⟨13, true, (190979/500000)⟩, ⟨379, true, (21661/100000)⟩, ⟨178, true, (55773/500000)⟩, ⟨278, true, (163711/1000000)⟩, ⟨156, true, (85177/500000)⟩, ⟨168, true, (147669/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨49, true, (43583/100000)⟩, ⟨39, true, (80449/200000)⟩, ⟨13, true, (190979/500000)⟩, ⟨379, true, (21661/100000)⟩, ⟨178, true, (55773/500000)⟩, ⟨278, true, (163711/1000000)⟩, ⟨156, true, (85177/500000)⟩, ⟨168, true, (147669/1000000)⟩, ⟨146, true, (47329/250000)⟩, ⟨47, true, (12951/100000)⟩, ⟨257, true, (261479/1000000)⟩, ⟨69, true, (10519/100000)⟩, ⟨36, true, (31779/200000)⟩, ⟨369, true, (1727/12500)⟩, ⟨389, true, (220963/1000000)⟩, ⟨78, true, (7383/40000)⟩, ⟨38, true, (61437/500000)⟩, ⟨149, true, (113347/1000000)⟩, ⟨189, true, (1521/10000)⟩, ⟨139, true, (153243/1000000)⟩, ⟨479, true, (166903/1000000)⟩, ⟨457, true, (108767/1000000)⟩, ⟨356, true, (18121/62500)⟩, ⟨235, true, (195189/500000)⟩, ⟨68, true, (160603/1000000)⟩, ⟨28, true, (60223/500000)⟩, ⟨289, true, (103999/200000)⟩, ⟨234, true, (18647/50000)⟩, ⟨45, true, (432461/1000000)⟩, ⟨58, true, (14449/20000)⟩, ⟨237, true, (9347/50000)⟩, ⟨37, true, (59363/250000)⟩, ⟨16, true, (130063/1000000)⟩, ⟨689, true, (217451/1000000)⟩, ⟨236, true, (178667/1000000)⟩, ⟨589, true, (194487/500000)⟩, ⟨579, true, (101487/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨234, false, (28069200363/50000000000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (106216769191/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (592174478591/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 30, 31, 37, 40, 41, 43, 48, 49, 51, 61, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 40, [9, 15, 58], ⟨48, true, (81417/200000)⟩⟩, ⟨.polynomial 41, [25, 12, 34], ⟨89, true, (120811/250000)⟩⟩, ⟨.polynomial 43, [36, 69, 15], ⟨239, true, (409827/1000000)⟩⟩, ⟨.polynomial 44, [73, 8, 61], ⟨248, true, (349711/1000000)⟩⟩, ⟨.polynomial 46, [14, 9, 60], ⟨258, true, (51819/100000)⟩⟩, ⟨.polynomial 47, [70, 68, 26], ⟨345, true, (294767/1000000)⟩⟩, ⟨.polynomial 48, [71, 9, 26], ⟨349, true, (476513/1000000)⟩⟩, ⟨.polynomial 49, [44, 63, 11], ⟨158, true, (242173/500000)⟩⟩]
def state75 : List Endpoint := [⟨158, true, (242173/500000)⟩, ⟨349, true, (476513/1000000)⟩, ⟨345, true, (294767/1000000)⟩, ⟨258, true, (51819/100000)⟩, ⟨248, true, (349711/1000000)⟩, ⟨239, true, (409827/1000000)⟩, ⟨89, true, (120811/250000)⟩, ⟨48, true, (81417/200000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 52, [35], ⟨123, true, (18647/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [63, 74, 18, 40, 37, 3], ⟨457, true, (27193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 32, 84, 22, 83, 29, 67], ⟨169, true, (1993/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 72, 43, 23, 39, 5, 70], ⟨456, true, (246479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [64, 73, 44, 24, 12, 5, 29], ⟨469, true, (118877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 74, 45, 25, 28, 73, 17], ⟨678, true, (111467/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 2, 88, 89, 13, 43], ⟨68, true, (16061/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [65, 3, 89, 90, 40, 11, 10], ⟨268, true, (209601/1000000)⟩⟩]
def state76 : List Endpoint := [⟨268, true, (209601/1000000)⟩, ⟨68, true, (16061/100000)⟩, ⟨678, true, (111467/1000000)⟩, ⟨469, true, (118877/500000)⟩, ⟨456, true, (246479/1000000)⟩, ⟨169, true, (1993/20000)⟩, ⟨457, true, (27193/250000)⟩, ⟨123, true, (18647/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [65, 24, 48, 91, 96, 43, 7], ⟨236, true, (178747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [64, 82, 87, 47, 86, 10], ⟨479, true, (4173/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 79, 86, 1, 44, 32, 36], ⟨689, true, (43509/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 32, 86, 2, 97, 21, 92], ⟨16, true, (65041/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [63, 78, 25, 90, 97, 95, 5], ⟨67, true, (2083/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 76, 57, 77, 97, 37, 22], ⟨37, true, (14843/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [60, 77, 58, 78, 51, 20], ⟨78, true, (184581/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [61, 78, 59, 79, 46, 95, 20], ⟨237, true, (187029/1000000)⟩⟩]
def state77 : List Endpoint := [⟨237, true, (187029/1000000)⟩, ⟨78, true, (184581/1000000)⟩, ⟨37, true, (14843/62500)⟩, ⟨67, true, (2083/20000)⟩, ⟨16, true, (65041/500000)⟩, ⟨689, true, (43509/200000)⟩, ⟨479, true, (4173/25000)⟩, ⟨236, true, (178747/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨237, true, (187029/1000000)⟩, ⟨78, true, (184581/1000000)⟩, ⟨37, true, (14843/62500)⟩, ⟨67, true, (2083/20000)⟩, ⟨16, true, (65041/500000)⟩, ⟨689, true, (43509/200000)⟩, ⟨479, true, (4173/25000)⟩, ⟨236, true, (178747/1000000)⟩, ⟨268, true, (209601/1000000)⟩, ⟨68, true, (16061/100000)⟩, ⟨678, true, (111467/1000000)⟩, ⟨469, true, (118877/500000)⟩, ⟨456, true, (246479/1000000)⟩, ⟨169, true, (1993/20000)⟩, ⟨457, true, (27193/250000)⟩, ⟨123, true, (18647/50000)⟩, ⟨158, true, (242173/500000)⟩, ⟨379, true, (21661/100000)⟩, ⟨178, true, (55773/500000)⟩, ⟨156, true, (85177/500000)⟩, ⟨168, true, (147669/1000000)⟩, ⟨47, true, (12951/100000)⟩, ⟨69, true, (10519/100000)⟩, ⟨36, true, (31779/200000)⟩, ⟨38, true, (61437/500000)⟩, ⟨589, true, (194487/500000)⟩, ⟨579, true, (101487/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨134, false, (20116859591/25000000000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨39, false, (156695480517/200000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (596487409887/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 27, 28, 30, 31, 33, 35, 36, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 54, [3, 10], ⟨58, true, (722467/1000000)⟩⟩, ⟨.polynomial 55, [3, 22, 55], ⟨34, true, (229999/500000)⟩⟩, ⟨.polynomial 56, [25, 6, 52], ⟨13, true, (381977/1000000)⟩⟩, ⟨.polynomial 0, [66, 65, 15], ⟨45, true, (432479/1000000)⟩⟩, ⟨.polynomial 57, [25, 5, 51], ⟨48, true, (407091/1000000)⟩⟩, ⟨.polynomial 1, [68, 27, 16], ⟨49, true, (54493/125000)⟩⟩, ⟨.polynomial 58, [10, 15, 26], ⟨18, true, (438361/1000000)⟩⟩, ⟨.polynomial 60, [16, 29, 12], ⟨89, true, (96669/200000)⟩⟩]
def state78 : List Endpoint := [⟨89, true, (96669/200000)⟩, ⟨18, true, (438361/1000000)⟩, ⟨49, true, (54493/125000)⟩, ⟨48, true, (407091/1000000)⟩, ⟨45, true, (432479/1000000)⟩, ⟨13, true, (381977/1000000)⟩, ⟨34, true, (229999/500000)⟩, ⟨58, true, (722467/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 61, [8, 66, 62], ⟨234, true, (373029/1000000)⟩⟩, ⟨.polynomial 65, [17, 65, 14], ⟨289, true, (260073/500000)⟩⟩, ⟨.polynomial 66, [64, 62, 24], ⟨345, true, (73693/250000)⟩⟩, ⟨.polynomial 68, [65, 28, 17], ⟨349, true, (47653/100000)⟩⟩, ⟨.polynomial 4, [79, 11, 78, 36, 54], ⟨28, true, (2409/20000)⟩⟩, ⟨.polynomial 6, [76, 12, 8, 75, 52], ⟨68, true, (80307/500000)⟩⟩, ⟨.polynomial 8, [5, 67, 29, 3, 45], ⟨235, true, (390521/1000000)⟩⟩, ⟨.polynomial 70, [11, 69, 36, 4, 58], ⟨457, true, (4351/40000)⟩⟩]
def state79 : List Endpoint := [⟨457, true, (4351/40000)⟩, ⟨235, true, (390521/1000000)⟩, ⟨68, true, (80307/500000)⟩, ⟨28, true, (2409/20000)⟩, ⟨349, true, (47653/100000)⟩, ⟨345, true, (73693/250000)⟩, ⟨289, true, (260073/500000)⟩, ⟨234, true, (373029/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 15, [13, 62, 77, 69, 53], ⟨139, true, (153263/1000000)⟩⟩, ⟨.polynomial 16, [10, 63, 78, 33, 54], ⟨189, true, (152113/1000000)⟩⟩, ⟨.polynomial 19, [5, 69, 17, 78, 50], ⟨38, true, (61439/500000)⟩⟩, ⟨.polynomial 20, [18, 63, 11, 64, 47], ⟨78, true, (184599/1000000)⟩⟩, ⟨.polynomial 21, [80, 45, 10, 71, 52], ⟨389, true, (44203/200000)⟩⟩, ⟨.polynomial 23, [71, 15, 34, 19, 4, 84, 59], ⟨369, true, (13819/100000)⟩⟩, ⟨.polynomial 73, [13, 26, 77, 86, 37, 85, 56], ⟨36, true, (7947/50000)⟩⟩, ⟨.polynomial 74, [5, 85, 48, 27, 69, 9, 52], ⟨69, true, (105203/1000000)⟩⟩]
def state80 : List Endpoint := [⟨69, true, (105203/1000000)⟩, ⟨36, true, (7947/50000)⟩, ⟨369, true, (13819/100000)⟩, ⟨389, true, (44203/200000)⟩, ⟨78, true, (184599/1000000)⟩, ⟨38, true, (61439/500000)⟩, ⟨189, true, (152113/1000000)⟩, ⟨139, true, (153263/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 80, [90, 71, 23, 82, 11, 8, 56], ⟨47, true, (64757/500000)⟩⟩, ⟨.polynomial 86, [23, 38, 13, 29, 19, 75, 65], ⟨146, true, (189373/1000000)⟩⟩, ⟨.polynomial 30, [77, 30, 25, 76, 7, 45, 68], ⟨168, true, (29537/200000)⟩⟩, ⟨.polynomial 32, [18, 45, 86, 76, 42, 74, 58], ⟨278, true, (163751/1000000)⟩⟩, ⟨.polynomial 33, [81, 72, 74, 77, 11, 73, 58], ⟨178, true, (111549/1000000)⟩⟩, ⟨.polynomial 37, [6, 33, 79], ⟨13, true, (191011/500000)⟩⟩, ⟨.polynomial 40, [5, 10, 77], ⟨48, true, (407113/1000000)⟩⟩, ⟨.polynomial 41, [17, 7, 36], ⟨89, true, (241681/500000)⟩⟩]
def state81 : List Endpoint := [⟨89, true, (241681/500000)⟩, ⟨48, true, (407113/1000000)⟩, ⟨13, true, (191011/500000)⟩, ⟨178, true, (111549/1000000)⟩, ⟨278, true, (163751/1000000)⟩, ⟨168, true, (29537/200000)⟩, ⟨146, true, (189373/1000000)⟩, ⟨47, true, (64757/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨89, true, (241681/500000)⟩, ⟨48, true, (407113/1000000)⟩, ⟨13, true, (191011/500000)⟩, ⟨178, true, (111549/1000000)⟩, ⟨278, true, (163751/1000000)⟩, ⟨168, true, (29537/200000)⟩, ⟨146, true, (189373/1000000)⟩, ⟨47, true, (64757/500000)⟩, ⟨69, true, (105203/1000000)⟩, ⟨36, true, (7947/50000)⟩, ⟨369, true, (13819/100000)⟩, ⟨389, true, (44203/200000)⟩, ⟨78, true, (184599/1000000)⟩, ⟨38, true, (61439/500000)⟩, ⟨189, true, (152113/1000000)⟩, ⟨457, true, (4351/40000)⟩, ⟨235, true, (390521/1000000)⟩, ⟨289, true, (260073/500000)⟩, ⟨234, true, (373029/1000000)⟩, ⟨45, true, (432479/1000000)⟩, ⟨58, true, (722467/1000000)⟩, ⟨37, true, (14843/62500)⟩, ⟨16, true, (65041/500000)⟩, ⟨236, true, (178747/1000000)⟩, ⟨589, true, (194487/500000)⟩, ⟨579, true, (101487/500000)⟩, ⟨157, true, (1399/5000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨248, false, (4405520847/7812500000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨239, false, (72469/100000)⟩, ⟨123, false, (7758023857/12500000000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨14, false, (364117/500000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (18719448933/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 22, 23, 28, 31, 34, 36, 39, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 43, [23, 53, 10], ⟨239, true, (409937/1000000)⟩⟩, ⟨.polynomial 47, [52, 50, 16], ⟨345, true, (11791/40000)⟩⟩, ⟨.polynomial 49, [28, 44, 5], ⟨158, true, (484349/1000000)⟩⟩, ⟨.polynomial 52, [21], ⟨123, true, (373029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [44, 55, 11, 25, 23, 2], ⟨457, true, (108777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [43, 52, 27, 14, 24, 3, 50], ⟨456, true, (246487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [44, 53, 28, 15, 18, 52, 9], ⟨678, true, (6967/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [44, 1, 65, 66, 8, 27], ⟨68, true, (160617/1000000)⟩⟩]
def state82 : List Endpoint := [⟨68, true, (160617/1000000)⟩, ⟨678, true, (6967/62500)⟩, ⟨456, true, (246487/1000000)⟩, ⟨457, true, (108777/1000000)⟩, ⟨123, true, (373029/1000000)⟩, ⟨158, true, (484349/1000000)⟩, ⟨345, true, (11791/40000)⟩, ⟨239, true, (409937/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [44, 14, 30, 67, 71, 26, 4], ⟨236, true, (89391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [43, 56, 63, 0, 26, 20, 23], ⟨689, true, (43517/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 20, 63, 1, 71, 12, 67], ⟨16, true, (13009/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [42, 55, 15, 66, 71, 70, 3], ⟨67, true, (104151/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [39, 53, 37, 54, 32, 12], ⟨78, true, (184601/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [40, 54, 38, 55, 29, 69, 12], ⟨237, true, (46767/250000)⟩⟩, ⟨.polynomial 54, [2, 7], ⟨58, true, (722473/1000000)⟩⟩, ⟨.polynomial 56, [24, 4, 62], ⟨13, true, (38203/100000)⟩⟩]
def state83 : List Endpoint := [⟨13, true, (38203/100000)⟩, ⟨58, true, (722473/1000000)⟩, ⟨237, true, (46767/250000)⟩, ⟨78, true, (184601/1000000)⟩, ⟨67, true, (104151/1000000)⟩, ⟨16, true, (13009/100000)⟩, ⟨689, true, (43517/200000)⟩, ⟨236, true, (89391/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨13, true, (38203/100000)⟩, ⟨58, true, (722473/1000000)⟩, ⟨237, true, (46767/250000)⟩, ⟨78, true, (184601/1000000)⟩, ⟨16, true, (13009/100000)⟩, ⟨689, true, (43517/200000)⟩, ⟨68, true, (160617/1000000)⟩, ⟨456, true, (246487/1000000)⟩, ⟨457, true, (108777/1000000)⟩, ⟨123, true, (373029/1000000)⟩, ⟨158, true, (484349/1000000)⟩, ⟨168, true, (29537/200000)⟩, ⟨47, true, (64757/500000)⟩, ⟨69, true, (105203/1000000)⟩, ⟨38, true, (61439/500000)⟩, ⟨589, true, (194487/500000)⟩, ⟨579, true, (101487/500000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨158, false, (378704410763/500000000000)⟩, ⟨359, false, (82742898491/125000000000)⟩, ⟨258, false, (82028436863/100000000000)⟩, ⟨124, false, (42299074019/50000000000)⟩, ⟨15, false, (141032345259/250000000000)⟩, ⟨45, false, (163511269689/250000000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨35, false, (42121512651/50000000000)⟩, ⟨34, false, (180179025877/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68463256733/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (137775677133/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 21, 23, 24, 29, 40, 41, 43, 44, 45, 46, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 0, [43, 42, 7], ⟨45, true, (432487/1000000)⟩⟩, ⟨.polynomial 57, [13, 4, 31], ⟨48, true, (81423/200000)⟩⟩, ⟨.polynomial 58, [6, 8, 13], ⟨18, true, (54799/125000)⟩⟩, ⟨.polynomial 60, [9, 16, 8], ⟨89, true, (96681/200000)⟩⟩, ⟨.polynomial 61, [6, 43, 40], ⟨234, true, (93267/250000)⟩⟩, ⟨.polynomial 66, [41, 39, 13], ⟨345, true, (294777/1000000)⟩⟩, ⟨.polynomial 4, [53, 7, 52, 20, 31], ⟨28, true, (30113/250000)⟩⟩, ⟨.polynomial 6, [50, 8, 5, 49, 30], ⟨68, true, (80309/500000)⟩⟩]
def state84 : List Endpoint := [⟨68, true, (80309/500000)⟩, ⟨28, true, (30113/250000)⟩, ⟨345, true, (294777/1000000)⟩, ⟨234, true, (93267/250000)⟩, ⟨89, true, (96681/200000)⟩, ⟨18, true, (54799/125000)⟩, ⟨48, true, (81423/200000)⟩, ⟨45, true, (432487/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 70, [7, 44, 20, 2, 34], ⟨457, true, (108779/1000000)⟩⟩, ⟨.polynomial 15, [9, 38, 50, 44, 31], ⟨139, true, (19159/125000)⟩⟩, ⟨.polynomial 16, [7, 39, 51, 20, 32], ⟨189, true, (152119/1000000)⟩⟩, ⟨.polynomial 20, [12, 38, 7, 39, 28], ⟨78, true, (184609/1000000)⟩⟩, ⟨.polynomial 73, [7, 16, 49, 56, 21, 55, 33], ⟨36, true, (158959/1000000)⟩⟩, ⟨.polynomial 74, [2, 55, 28, 17, 42, 5, 31], ⟨69, true, (13151/125000)⟩⟩, ⟨.polynomial 80, [60, 44, 15, 53, 7, 5, 34], ⟨47, true, (25903/200000)⟩⟩, ⟨.polynomial 33, [50, 42, 44, 46, 5, 43, 34], ⟨178, true, (2231/20000)⟩⟩]
def state85 : List Endpoint := [⟨178, true, (2231/20000)⟩, ⟨47, true, (25903/200000)⟩, ⟨69, true, (13151/125000)⟩, ⟨36, true, (158959/1000000)⟩, ⟨78, true, (184609/1000000)⟩, ⟨189, true, (152119/1000000)⟩, ⟨139, true, (19159/125000)⟩, ⟨457, true, (108779/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨178, true, (2231/20000)⟩, ⟨47, true, (25903/200000)⟩, ⟨69, true, (13151/125000)⟩, ⟨36, true, (158959/1000000)⟩, ⟨78, true, (184609/1000000)⟩, ⟨457, true, (108779/1000000)⟩, ⟨68, true, (80309/500000)⟩, ⟨234, true, (93267/250000)⟩, ⟨58, true, (722473/1000000)⟩, ⟨16, true, (13009/100000)⟩, ⟨689, true, (43517/200000)⟩, ⟨579, true, (101487/500000)⟩, ⟨589, false, (37967585859/62500000000)⟩, ⟨13, false, (77592968583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 7, 8, 11, 17, 20, 21, 32, 33, 40, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 57, 59, 61, 63] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 37, [3, 9, 19], ⟨13, true, (382049/1000000)⟩⟩, ⟨.polynomial 40, [2, 5, 18], ⟨48, true, (101781/250000)⟩⟩, ⟨.polynomial 41, [8, 4, 12], ⟨89, true, (483411/1000000)⟩⟩, ⟨.polynomial 47, [25, 24, 8], ⟨345, true, (294779/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨135, false, (705221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [18, 24, 14, 8, 9, 23, 5], ⟨678, true, (4459/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [18, 20, 17, 21, 14, 3], ⟨78, true, (18461/100000)⟩⟩]
def state86 : List Endpoint := [⟨78, true, (18461/100000)⟩, ⟨678, true, (4459/40000)⟩, ⟨135, false, (705221/1000000)⟩, ⟨345, true, (294779/1000000)⟩, ⟨89, true, (483411/1000000)⟩, ⟨48, true, (101781/250000)⟩, ⟨13, true, (382049/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-382049/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-101781/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-93267/250000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor8 : Polynomial := [((705221/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((705221/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-18461/100000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-2231/20000),[])]
def factor27 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-4459/40000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (382049/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((382049/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (101781/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((101781/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨234, true, (93267/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((93267/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (294779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((294779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (705221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((705221/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨78, true, (18461/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((18461/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨178, true, (2231/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((2231/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (4459/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((4459/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((17219/125000),(364167/1000000)), ((65559/500000),(62487/200000)), ((319943/500000),(805711/1000000)), ((552127/1000000),(147711/200000)), ((552127/1000000),(147711/200000)), ((336351/500000),(105879/125000)), ((223587/1000000),(98819/250000)), ((63977/200000),(124367/250000)), ((137269/200000),(12633/15625)), ((66541/200000),(470843/1000000)), ((886963/1000000),1), ((17219/125000),(289831/1000000)), ((65559/500000),(125907/400000)), ((212397/250000),1)]

def box0 : Box := [((12833/100000),(408219/1000000)), ((12773/100000),(370803/1000000)), ((158217/250000),(829999/1000000)), ((268213/500000),(387327/500000)), ((533429/1000000),(387327/500000)), ((635859/1000000),(107053/125000)), ((109957/500000),(438717/1000000)), ((153643/500000),(264597/500000)), ((167431/250000),(214549/250000)), ((17849/62500),(274083/500000)), ((1739/2000),1), ((64167/500000),(36753/100000)), ((12773/100000),(125907/400000)), ((201779/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(12833/100000)⟩, ⟨1,1,true,(12773/100000)⟩, ⟨2,0,false,(408219/1000000)⟩, ⟨3,11,false,(36753/100000)⟩, ⟨4,12,true,(12773/100000)⟩, ⟨5,11,true,(64167/500000)⟩, ⟨6,1,false,(370803/1000000)⟩, ⟨7,2,false,(829999/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12833/100000),(408219/1000000)), ((12773/100000),(370803/1000000)), ((158217/250000),(829999/1000000)), ((268213/500000),(387327/500000)), ((533429/1000000),(23333/31250)), ((635859/1000000),(42487/50000)), ((109957/500000),(420407/1000000)), ((153643/500000),(128137/250000)), ((167431/250000),(856109/1000000)), ((17849/62500),(274083/500000)), ((875321/1000000),1), ((64167/500000),(36753/100000)), ((12773/100000),(125907/400000)), ((822707/1000000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(875321/1000000)⟩, ⟨8,4,false,(191937/250000)⟩, ⟨9,4,false,(23333/31250)⟩, ⟨10,5,false,(42487/50000)⟩, ⟨10,13,true,(822707/1000000)⟩, ⟨11,6,false,(420407/1000000)⟩, ⟨11,7,false,(128137/250000)⟩, ⟨12,8,false,(856109/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((132427/1000000),(386599/1000000)), ((12773/100000),(370803/1000000)), ((158217/250000),(829999/1000000)), ((268213/500000),(387327/500000)), ((533429/1000000),(23333/31250)), ((635859/1000000),(42487/50000)), ((22073/100000),(420407/1000000)), ((77769/250000),(128137/250000)), ((674039/1000000),(417333/500000)), ((156471/500000),(104241/200000)), ((875321/1000000),1), ((64167/500000),(36753/100000)), ((12773/100000),(125907/400000)), ((822707/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(417333/500000)⟩, ⟨14,9,true,(156471/500000)⟩, ⟨15,0,false,(386599/1000000)⟩, ⟨15,7,true,(77769/250000)⟩, ⟨16,9,false,(104241/200000)⟩, ⟨17,6,true,(22073/100000)⟩, ⟨18,8,true,(674039/1000000)⟩, ⟨19,0,true,(132427/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((132427/1000000),(386599/1000000)), ((2593/20000),(368501/1000000)), ((318923/500000),(829999/1000000)), ((268213/500000),(23333/31250)), ((268213/500000),(23333/31250)), ((653017/1000000),(42487/50000)), ((22073/100000),(420407/1000000)), ((77769/250000),(128137/250000)), ((674039/1000000),(417333/500000)), ((156471/500000),(104241/200000)), ((875321/1000000),1), ((132427/1000000),(36753/100000)), ((2593/20000),(125907/400000)), ((822707/1000000),1)]
def cutGroup3 : List Cut := [⟨20,11,true,(132427/1000000)⟩, ⟨21,12,true,(2593/20000)⟩, ⟨22,1,true,(2593/20000)⟩, ⟨23,2,true,(318923/500000)⟩, ⟨23,5,true,(653017/1000000)⟩, ⟨24,3,false,(23333/31250)⟩, ⟨24,4,true,(268213/500000)⟩, ⟨25,1,false,(368501/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((13279/100000),(386599/1000000)), ((32429/250000),(82587/250000)), ((318923/500000),(407943/500000)), ((2167/4000),(23333/31250)), ((268213/500000),(23333/31250)), ((653017/1000000),(42487/50000)), ((22073/100000),(420407/1000000)), ((77769/250000),(128137/250000)), ((674039/1000000),(417333/500000)), ((156471/500000),(104241/200000)), ((875321/1000000),1), ((132803/1000000),(84883/250000)), ((32429/250000),(125907/400000)), ((822707/1000000),1)]
def cutGroup4 : List Cut := [⟨25,3,true,(2167/4000)⟩, ⟨0,0,true,(13279/100000)⟩, ⟨1,1,true,(32429/250000)⟩, ⟨3,11,false,(84883/250000)⟩, ⟨4,12,true,(32429/250000)⟩, ⟨5,11,true,(132803/1000000)⟩, ⟨6,1,false,(82587/250000)⟩, ⟨7,2,false,(407943/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((13279/100000),(386599/1000000)), ((32429/250000),(82587/250000)), ((318923/500000),(407943/500000)), ((2167/4000),(23333/31250)), ((268213/500000),(741021/1000000)), ((653017/1000000),(847867/1000000)), ((22073/100000),(406857/1000000)), ((77769/250000),(504499/1000000)), ((674039/1000000),(102669/125000)), ((9919/31250),(104241/200000)), ((88241/100000),1), ((132803/1000000),(84883/250000)), ((32429/250000),(125907/400000)), ((839259/1000000),1)]
def cutGroup5 : List Cut := [⟨7,10,true,(88241/100000)⟩, ⟨9,4,false,(741021/1000000)⟩, ⟨10,5,false,(847867/1000000)⟩, ⟨10,13,true,(839259/1000000)⟩, ⟨11,6,false,(406857/1000000)⟩, ⟨11,7,false,(504499/1000000)⟩, ⟨13,8,false,(102669/125000)⟩, ⟨14,9,true,(9919/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67767/500000),(187303/500000)), ((32429/250000),(82587/250000)), ((318923/500000),(407943/500000)), ((2167/4000),(23333/31250)), ((268213/500000),(741021/1000000)), ((653017/1000000),(847867/1000000)), ((55679/250000),(406857/1000000)), ((316059/1000000),(504499/1000000)), ((340751/500000),(102669/125000)), ((9919/31250),(19461/40000)), ((88241/100000),1), ((132803/1000000),(160461/500000)), ((32429/250000),(125907/400000)), ((839259/1000000),1)]
def cutGroup6 : List Cut := [⟨15,0,false,(187303/500000)⟩, ⟨15,7,true,(316059/1000000)⟩, ⟨16,9,false,(19461/40000)⟩, ⟨17,6,true,(55679/250000)⟩, ⟨18,8,true,(340751/500000)⟩, ⟨26,11,false,(10573/31250)⟩, ⟨27,11,false,(160461/500000)⟩, ⟨19,0,true,(67767/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67767/500000),(187303/500000)), ((32639/250000),(82587/250000)), ((127851/200000),(407943/500000)), ((272561/500000),(741021/1000000)), ((2167/4000),(741021/1000000)), ((664313/1000000),(847867/1000000)), ((55679/250000),(406857/1000000)), ((316059/1000000),(504499/1000000)), ((340751/500000),(102669/125000)), ((9919/31250),(19461/40000)), ((88241/100000),1), ((67767/500000),(160461/500000)), ((32639/250000),(125907/400000)), ((839259/1000000),1)]
def cutGroup7 : List Cut := [⟨20,11,true,(67767/500000)⟩, ⟨21,12,true,(32639/250000)⟩, ⟨22,1,true,(32639/250000)⟩, ⟨23,2,true,(127851/200000)⟩, ⟨23,5,true,(664313/1000000)⟩, ⟨24,3,false,(741021/1000000)⟩, ⟨24,4,true,(2167/4000)⟩, ⟨25,3,true,(272561/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135701/1000000),(187303/500000)), ((130587/1000000),(62487/200000)), ((127851/200000),(805711/1000000)), ((272561/500000),(741021/1000000)), ((2167/4000),(147711/200000)), ((664313/1000000),(847867/1000000)), ((55679/250000),(406857/1000000)), ((316059/1000000),(504499/1000000)), ((340751/500000),(102669/125000)), ((9919/31250),(19461/40000)), ((886963/1000000),1), ((135707/1000000),(160461/500000)), ((130587/1000000),(125907/400000)), ((839259/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(135701/1000000)⟩, ⟨1,1,true,(130587/1000000)⟩, ⟨4,12,true,(130587/1000000)⟩, ⟨5,11,true,(135707/1000000)⟩, ⟨6,1,false,(62487/200000)⟩, ⟨7,2,false,(805711/1000000)⟩, ⟨7,10,true,(886963/1000000)⟩, ⟨9,4,false,(147711/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((135701/1000000),(364167/1000000)), ((130587/1000000),(62487/200000)), ((127851/200000),(805711/1000000)), ((272561/500000),(741021/1000000)), ((2167/4000),(147711/200000)), ((664313/1000000),(105879/125000)), ((55679/250000),(98819/250000)), ((316059/1000000),(124367/250000)), ((340751/500000),(12633/15625)), ((323553/1000000),(19461/40000)), ((886963/1000000),1), ((135707/1000000),(160461/500000)), ((130587/1000000),(125907/400000)), ((212397/250000),1)]
def cutGroup9 : List Cut := [⟨10,5,false,(105879/125000)⟩, ⟨10,13,true,(212397/250000)⟩, ⟨11,6,false,(98819/250000)⟩, ⟨11,7,false,(124367/250000)⟩, ⟨13,8,false,(12633/15625)⟩, ⟨14,9,true,(64063/200000)⟩, ⟨28,9,true,(323553/1000000)⟩, ⟨15,0,false,(364167/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((135701/1000000),(364167/1000000)), ((130587/1000000),(62487/200000)), ((127851/200000),(805711/1000000)), ((552127/1000000),(741021/1000000)), ((2167/4000),(147711/200000)), ((664313/1000000),(105879/125000)), ((223587/1000000),(98819/250000)), ((63977/200000),(124367/250000)), ((137269/200000),(12633/15625)), ((66541/200000),(470843/1000000)), ((886963/1000000),1), ((135707/1000000),(289831/1000000)), ((130587/1000000),(125907/400000)), ((212397/250000),1)]
def cutGroup10 : List Cut := [⟨15,7,true,(63977/200000)⟩, ⟨16,3,true,(552127/1000000)⟩, ⟨16,9,false,(470843/1000000)⟩, ⟨17,6,true,(223587/1000000)⟩, ⟨18,8,true,(137269/200000)⟩, ⟨26,11,false,(314101/1000000)⟩, ⟨27,9,true,(66541/200000)⟩, ⟨27,11,false,(289831/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,0,true,(17219/125000)⟩, ⟨20,11,true,(17219/125000)⟩, ⟨21,12,true,(65559/500000)⟩, ⟨22,1,true,(65559/500000)⟩, ⟨23,2,true,(319943/500000)⟩, ⟨23,5,true,(336351/500000)⟩, ⟨24,3,false,(147711/200000)⟩, ⟨24,4,true,(552127/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  exact coordinate_bounds p hbox hs hstate86


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-109646545899/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((15579773/320000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-69158716011/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-22965184851/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-59917627683/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-258897209/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-4331859521/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-71095738299/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-159772999409/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-47369845253/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-126628483113/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-50238176447/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((5659759843/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-17589342867/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-434671857963/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-56329325249/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-279656522571/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((28013410929/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-4881935457/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨148, false, (613064914649/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨358, false, (385549278729/1000000000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨249, false, (434441/500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨123, false, (71425232247/125000000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨78, false, (333091/1000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨48, false, (600803/1000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨25, false, (11690346051/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (251200881883/2000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (312692925963/1000000000000)⟩, ⟨156, true, (42482750161/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (434671857963/2000000000000)⟩, ⟨457, true, (26753400101/250000000000)⟩, ⟨456, true, (44226611379/200000000000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨349, true, (872257529513/2000000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23022135847/40000000000)⟩, ⟨289, true, (974872127313/2000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨128, true, (53690585097/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (11275630357/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨245, true, (1864259717/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (21788916991/200000000000)⟩, ⟨236, true, (20949332627/200000000000)⟩, ⟨89, true, (440297254071/1000000000000)⟩, ⟨79, true, (59917627683/200000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (34070100789/200000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (44795368839/125000000000)⟩, ⟨38, true, (15272615897/125000000000)⟩, ⟨37, true, (109646545899/500000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (153667217/800000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (140771450929/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((140771450929/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2889551989/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2889551989/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (551579870711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((551579870711/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (613064914649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((613064914649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (38596129267/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((38596129267/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (385549278729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((385549278729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (16455723471/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((16455723471/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (388809543189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((388809543189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (84985769649/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((84985769649/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (386986459641/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((386986459641/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (607437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((607437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (101360896029/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((101360896029/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1052144181/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1052144181/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (434441/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((434441/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (261013456123/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((261013456123/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (416404356357/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((416404356357/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (674593/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((674593/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (71425232247/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((71425232247/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (674593/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((674593/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (99644806623/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((99644806623/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (107781/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((107781/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (333091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((333091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (65470167297/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((65470167297/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (107781/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((107781/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (654802863/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((654802863/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (600803/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((600803/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (4433/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((4433/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (1013536599/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1013536599/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (19019170807/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((19019170807/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (3571716863/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((3571716863/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (24889378959/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((24889378959/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (166453882467/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((166453882467/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (11690346051/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((11690346051/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (251200881883/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-251200881883/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (312692925963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-312692925963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (42482750161/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-42482750161/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (434671857963/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-434671857963/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,7) true (26753400101/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-26753400101/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (44226611379/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-44226611379/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (212861080579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-212861080579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (70693914839/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-70693914839/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (872257529513/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-872257529513/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23022135847/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23022135847/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (974872127313/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-974872127313/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (13924534923/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-13924534923/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (53690585097/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-53690585097/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (11275630357/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-11275630357/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (207165798159/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-207165798159/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (232969717473/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-232969717473/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5080241199/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5080241199/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (1864259717/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1864259717/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (21788916991/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-21788916991/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (20949332627/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-20949332627/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (440297254071/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-440297254071/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,7,9) true (59917627683/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
              [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-59917627683/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (34070100789/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-34070100789/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (44795368839/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-44795368839/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (15272615897/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-15272615897/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (109646545899/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-109646545899/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (607927068247/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-607927068247/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (153667217/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-153667217/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,5,7⟩
def clause : Clause := [[(1,[234, 457]), (-1,[245, 347]), (-1,[247, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,2,5,7,9⟩
def clause : Clause := [[(-1,[258, 789]), (1,[278, 589]), (-1,[289, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 2 3 4 5 7
def clause : Clause := [[(1,[345, 27]), (-1,[457, 23]), (-1,[357, 24]), (-1,[347, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (-1,[457, 28]), (1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [[(-1,[26, 137]), (1,[267, 13]), (-1,[67, 123]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 3 4 5 7
def clause : Clause := [[(1,[345, 679]), (-1,[457, 369]), (-1,[357, 469]), (-1,[347, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (-1,[347, 289]), (-1,[247, 389]), (1,[237, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,2,0,6,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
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
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [[(1,[158, 69]), (-1,[189, 56]), (-1,[589, 16]), (-1,[159, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,0,2,3,5⟩
def clause : Clause := [[(-1,[24, 345]), (1,[34, 245]), (-1,[45, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [[(1,[126, 79]), (-1,[169, 27]), (-1,[269, 17]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (1,[257]), (-1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.supportPent (5,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 7 8 2 3 5 9
def clause : Clause := [[(-1,[235, 789]), (1,[359, 278]), (-1,[259, 378]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨8,0,3,5,9⟩
def clause : Clause := [[(-1,[38, 589]), (1,[58, 389]), (-1,[89, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,6,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 79, 52], ⟨34, true, (405293/1000000)⟩⟩, ⟨.polynomial 1, [81, 78, 45], ⟨45, true, (407133/1000000)⟩⟩, ⟨.polynomial 2, [82, 74, 44], ⟨49, true, (80667/200000)⟩⟩, ⟨.polynomial 3, [71, 67, 55], ⟨234, true, (9217/31250)⟩⟩, ⟨.polynomial 4, [73, 62, 51], ⟨123, true, (145373/500000)⟩⟩, ⟨.polynomial 5, [57, 54, 48], ⟨345, true, (293013/1000000)⟩⟩, ⟨.polynomial 5, [14, 58, 55], ⟨457, false, (238929/1000000)⟩⟩, ⟨.polynomial 6, [46, 44, 41], ⟨158, true, (124673/250000)⟩⟩]
def state0 : List Endpoint := [⟨158, true, (124673/250000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨345, true, (293013/1000000)⟩, ⟨123, true, (145373/500000)⟩, ⟨234, true, (9217/31250)⟩, ⟨49, true, (80667/200000)⟩, ⟨45, true, (407133/1000000)⟩, ⟨34, true, (405293/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [45, 44, 41], ⟨589, true, (779/2500)⟩⟩, ⟨.polynomial 7, [9, 46, 42], ⟨579, false, (188543/500000)⟩⟩, ⟨.polynomial 8, [100, 86, 98, 92, 40], ⟨28, true, (30959/250000)⟩⟩, ⟨.polynomial 9, [10, 88, 96, 91, 38], ⟨36, true, (148753/1000000)⟩⟩, ⟨.polynomial 10, [102, 60, 97, 79, 30], ⟨38, true, (3821/31250)⟩⟩, ⟨.polynomial 11, [12, 62, 98, 65, 21], ⟨37, true, (221753/1000000)⟩⟩, ⟨.polynomial 12, [99, 61, 2, 64, 43], ⟨356, true, (246143/1000000)⟩⟩, ⟨.polynomial 13, [68, 64, 67, 65, 23], ⟨137, true, (124871/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (124871/500000)⟩, ⟨356, true, (246143/1000000)⟩, ⟨37, true, (221753/1000000)⟩, ⟨38, true, (3821/31250)⟩, ⟨36, true, (148753/1000000)⟩, ⟨28, true, (30959/250000)⟩, ⟨579, false, (188543/500000)⟩, ⟨589, true, (779/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [82, 68, 80, 10, 35], ⟨457, true, (31073/250000)⟩⟩, ⟨.polynomial 15, [82, 69, 81, 70, 36], ⟨147, true, (225971/1000000)⟩⟩, ⟨.polynomial 16, [82, 69, 81, 70, 37], ⟨479, true, (95063/500000)⟩⟩, ⟨.polynomial 17, [97, 10, 95, 57, 20], ⟨59, true, (6513/40000)⟩⟩, ⟨.polynomial 18, [104, 58, 94, 70, 44], ⟨139, true, (9371/62500)⟩⟩, ⟨.polynomial 19, [86, 59, 77, 66, 33], ⟨149, true, (61459/500000)⟩⟩, ⟨.polynomial 20, [79, 60, 78, 14, 34], ⟨189, true, (7091/50000)⟩⟩, ⟨.polynomial 21, [99, 56, 93, 60, 23], ⟨78, true, (93671/500000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (93671/500000)⟩, ⟨189, true, (7091/50000)⟩, ⟨149, true, (61459/500000)⟩, ⟨139, true, (9371/62500)⟩, ⟨59, true, (6513/40000)⟩, ⟨479, true, (95063/500000)⟩, ⟨147, true, (225971/1000000)⟩, ⟨457, true, (31073/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [100, 57, 94, 61, 45], ⟨589, true, (316699/1000000)⟩⟩, ⟨.polynomial 22, [92, 0, 79, 73, 36], ⟨389, true, (3188/15625)⟩⟩, ⟨.polynomial 23, [86, 59, 80, 63, 26], ⟨278, true, (154997/1000000)⟩⟩, ⟨.polynomial 24, [10, 117, 76, 116, 79, 115, 35], ⟨27, true, (2036/15625)⟩⟩, ⟨.polynomial 25, [75, 25, 63, 27, 7, 108, 54], ⟨369, true, (25137/200000)⟩⟩, ⟨.polynomial 26, [95, 5, 12, 18, 93, 105, 54], ⟨257, true, (249307/1000000)⟩⟩, ⟨.polynomial 27, [67, 93, 63, 96, 5, 94, 44], ⟨579, true, (56651/250000)⟩⟩, ⟨.polynomial 28, [120, 78, 111, 26, 117, 84, 60], ⟨246, true, (172237/1000000)⟩⟩]
def state3 : List Endpoint := [⟨246, true, (172237/1000000)⟩, ⟨579, true, (56651/250000)⟩, ⟨257, true, (249307/1000000)⟩, ⟨369, true, (25137/200000)⟩, ⟨27, true, (2036/15625)⟩, ⟨278, true, (154997/1000000)⟩, ⟨389, true, (3188/15625)⟩, ⟨589, true, (316699/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [118, 16, 105, 27, 4, 79, 61], ⟨267, true, (54581/500000)⟩⟩, ⟨.polynomial 30, [31, 80, 110, 86, 113, 83, 62], ⟨456, true, (50391/200000)⟩⟩, ⟨.polynomial 31, [2, 13, 89, 87, 97, 81, 51], ⟨469, true, (3651/15625)⟩⟩, ⟨.polynomial 32, [96, 14, 90, 85, 94, 82, 52], ⟨569, true, (8093/50000)⟩⟩, ⟨.polynomial 33, [126, 19, 121, 100, 124, 88, 54], ⟨47, true, (139407/1000000)⟩⟩, ⟨.polynomial 34, [85, 112, 113, 84, 24, 77, 67], ⟨168, true, (139701/1000000)⟩⟩, ⟨.polynomial 35, [21, 9, 87, 3, 90, 2, 46], ⟨679, true, (123327/1000000)⟩⟩, ⟨.polynomial 36, [124, 72, 19, 85, 120, 76, 60], ⟨359, true, (78813/250000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (78813/250000)⟩, ⟨679, true, (123327/1000000)⟩, ⟨168, true, (139701/1000000)⟩, ⟨47, true, (139407/1000000)⟩, ⟨569, true, (8093/50000)⟩, ⟨469, true, (3651/15625)⟩, ⟨456, true, (50391/200000)⟩, ⟨267, true, (54581/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨359, true, (78813/250000)⟩, ⟨679, true, (123327/1000000)⟩, ⟨168, true, (139701/1000000)⟩, ⟨47, true, (139407/1000000)⟩, ⟨569, true, (8093/50000)⟩, ⟨456, true, (50391/200000)⟩, ⟨267, true, (54581/500000)⟩, ⟨579, true, (56651/250000)⟩, ⟨257, true, (249307/1000000)⟩, ⟨369, true, (25137/200000)⟩, ⟨278, true, (154997/1000000)⟩, ⟨389, true, (3188/15625)⟩, ⟨78, true, (93671/500000)⟩, ⟨189, true, (7091/50000)⟩, ⟨149, true, (61459/500000)⟩, ⟨139, true, (9371/62500)⟩, ⟨479, true, (95063/500000)⟩, ⟨147, true, (225971/1000000)⟩, ⟨457, true, (31073/250000)⟩, ⟨137, true, (124871/500000)⟩, ⟨356, true, (246143/1000000)⟩, ⟨37, true, (221753/1000000)⟩, ⟨38, true, (3821/31250)⟩, ⟨36, true, (148753/1000000)⟩, ⟨28, true, (30959/250000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨234, true, (9217/31250)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨148, false, (613064914649/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨358, false, (385549278729/1000000000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨249, false, (434441/500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨123, false, (71425232247/125000000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨48, false, (600803/1000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨25, false, (11690346051/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (312692925963/1000000000000)⟩, ⟨156, true, (42482750161/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23022135847/40000000000)⟩, ⟨289, true, (974872127313/2000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨245, true, (1864259717/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (59917627683/200000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 101, 102, 103, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 120, 125, 126, 127, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [71, 60, 62, 67, 15, 61, 32], ⟨178, true, (30439/250000)⟩⟩, ⟨.polynomial 38, [93, 61, 70, 86, 23, 8, 51], ⟨379, true, (194641/1000000)⟩⟩, ⟨.polynomial 39, [29, 62, 74, 76, 83, 13, 32], ⟨237, true, (33263/200000)⟩⟩, ⟨.polynomial 40, [24, 6, 75], ⟨34, true, (5677/12500)⟩⟩, ⟨.polynomial 41, [27, 92, 72], ⟨13, true, (334753/1000000)⟩⟩, ⟨.polynomial 42, [28, 91, 14], ⟨39, true, (183719/500000)⟩⟩, ⟨.polynomial 43, [97, 96, 11], ⟨45, true, (87591/200000)⟩⟩, ⟨.polynomial 44, [10, 19, 72], ⟨48, true, (419749/1000000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (419749/1000000)⟩, ⟨45, true, (87591/200000)⟩, ⟨39, true, (183719/500000)⟩, ⟨13, true, (334753/1000000)⟩, ⟨34, true, (5677/12500)⟩, ⟨237, true, (33263/200000)⟩, ⟨379, true, (194641/1000000)⟩, ⟨178, true, (30439/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [5, 89, 80], ⟨234, true, (70463/200000)⟩⟩, ⟨.polynomial 46, [90, 19, 74], ⟨248, true, (340997/1000000)⟩⟩, ⟨.polynomial 47, [88, 85, 14], ⟨259, true, (17393/50000)⟩⟩, ⟨.polynomial 48, [19, 21, 72], ⟨258, true, (62163/125000)⟩⟩, ⟨.polynomial 49, [18, 87, 13], ⟨279, true, (325489/1000000)⟩⟩, ⟨.polynomial 50, [85, 83, 31], ⟨345, true, (77573/250000)⟩⟩, ⟨.polynomial 51, [86, 12, 30], ⟨349, true, (477767/1000000)⟩⟩, ⟨.polynomial 52, [78, 76, 14], ⟨158, true, (65931/125000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (65931/125000)⟩, ⟨349, true, (477767/1000000)⟩, ⟨345, true, (77573/250000)⟩, ⟨279, true, (325489/1000000)⟩, ⟨258, true, (62163/125000)⟩, ⟨259, true, (17393/50000)⟩, ⟨248, true, (340997/1000000)⟩, ⟨234, true, (70463/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [77, 23, 76], ⟨589, true, (103151/250000)⟩⟩, ⟨.polynomial 54, [8, 51], ⟨236, true, (85481/500000)⟩⟩, ⟨.polynomial 55, [7, 77], ⟨59, true, (188853/1000000)⟩⟩, ⟨.polynomial 56, [10], ⟨123, true, (70463/200000)⟩⟩, ⟨.polynomial 57, [6], ⟨135, false, (172427/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 41, 111, 44, 108, 36, 83], ⟨169, true, (1557/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 90, 110, 45, 15, 8, 88], ⟨456, true, (265347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 91, 111, 46, 112, 92, 7], ⟨568, true, (205603/500000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (205603/500000)⟩, ⟨456, true, (265347/1000000)⟩, ⟨169, true, (1557/15625)⟩, ⟨135, false, (172427/250000)⟩, ⟨123, true, (70463/200000)⟩, ⟨59, true, (188853/1000000)⟩, ⟨236, true, (85481/500000)⟩, ⟨589, true, (103151/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 92, 112, 47, 36, 91, 23], ⟨678, true, (57919/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [79, 2, 115, 116, 21, 117], ⟨36, true, (155927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 3, 116, 117, 18, 115], ⟨68, true, (20439/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [81, 4, 117, 118, 51, 17, 15], ⟨268, true, (210547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [80, 93, 40, 31, 124, 19, 112], ⟨237, true, (173859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,8, true⟩, [76, 101, 110, 0, 113, 71], ⟨278, false, (154891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [77, 102, 111, 1, 113, 16], ⟨457, true, (127517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [78, 103, 112, 2, 111, 16], ⟨479, true, (98949/500000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (98949/500000)⟩, ⟨457, true, (127517/1000000)⟩, ⟨278, false, (154891/500000)⟩, ⟨237, true, (173859/1000000)⟩, ⟨268, true, (210547/1000000)⟩, ⟨68, true, (20439/125000)⟩, ⟨36, true, (155927/1000000)⟩, ⟨678, true, (57919/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [79, 104, 113, 3, 111, 103, 98], ⟨157, true, (158151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [80, 105, 114, 4, 109, 48, 47], ⟨179, true, (12261/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 102, 111, 16, 114, 19, 48], ⟨469, true, (12773/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 103, 112, 17, 24, 35, 97], ⟨569, true, (170653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 104, 113, 18, 23, 34, 2], ⟨679, true, (167353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 105, 114, 19, 111, 48, 50], ⟨689, true, (208197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [82, 47, 113, 20, 132, 33, 125], ⟨16, true, (15791/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [81, 104, 49, 120, 134, 32, 128], ⟨57, true, (6252/15625)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (6252/15625)⟩, ⟨16, true, (15791/125000)⟩, ⟨689, true, (208197/1000000)⟩, ⟨679, true, (167353/1000000)⟩, ⟨569, true, (170653/1000000)⟩, ⟨469, true, (12773/50000)⟩, ⟨179, true, (12261/100000)⟩, ⟨157, true, (158151/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨57, true, (6252/15625)⟩, ⟨16, true, (15791/125000)⟩, ⟨689, true, (208197/1000000)⟩, ⟨679, true, (167353/1000000)⟩, ⟨569, true, (170653/1000000)⟩, ⟨469, true, (12773/50000)⟩, ⟨157, true, (158151/500000)⟩, ⟨479, true, (98949/500000)⟩, ⟨457, true, (127517/1000000)⟩, ⟨278, false, (154891/500000)⟩, ⟨268, true, (210547/1000000)⟩, ⟨68, true, (20439/125000)⟩, ⟨36, true, (155927/1000000)⟩, ⟨678, true, (57919/500000)⟩, ⟨568, true, (205603/500000)⟩, ⟨456, true, (265347/1000000)⟩, ⟨169, true, (1557/15625)⟩, ⟨135, false, (172427/250000)⟩, ⟨123, true, (70463/200000)⟩, ⟨59, true, (188853/1000000)⟩, ⟨236, true, (85481/500000)⟩, ⟨589, true, (103151/250000)⟩, ⟨345, true, (77573/250000)⟩, ⟨259, true, (17393/50000)⟩, ⟨234, true, (70463/200000)⟩, ⟨39, true, (183719/500000)⟩, ⟨379, true, (194641/1000000)⟩, ⟨178, true, (30439/250000)⟩, ⟨168, true, (139701/1000000)⟩, ⟨47, true, (139407/1000000)⟩, ⟨579, true, (56651/250000)⟩, ⟨369, true, (25137/200000)⟩, ⟨278, true, (154997/1000000)⟩, ⟨389, true, (3188/15625)⟩, ⟨78, true, (93671/500000)⟩, ⟨147, true, (225971/1000000)⟩, ⟨137, true, (124871/500000)⟩, ⟨38, true, (3821/31250)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨148, false, (613064914649/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨358, false, (385549278729/1000000000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨249, false, (434441/500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨123, false, (71425232247/125000000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨25, false, (11690346051/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (42482750161/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23022135847/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨245, true, (1864259717/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 29, 31, 34, 38, 39, 42, 43, 47, 49, 50, 51, 52, 57, 59, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 130, 131, 132, 133, 134, 135, 136] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [54, 75, 32, 90, 99, 97, 11], ⟨67, true, (105561/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 75, 87, 88, 25, 23, 84], ⟨346, true, (89383/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [54, 76, 88, 89, 92, 10, 37], ⟨467, true, (116131/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [53, 7, 87, 90, 96, 82, 36], ⟨368, true, (34619/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [53, 32, 14, 90, 27, 77, 25], ⟨569, true, (35481/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [53, 13, 85, 87, 23, 96, 93], ⟨127, true, (427763/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [51, 78, 83, 86, 26, 93, 16], ⟨267, true, (140159/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 34, 82, 42, 31, 25, 100], ⟨237, true, (183837/1000000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (183837/1000000)⟩, ⟨267, true, (140159/1000000)⟩, ⟨127, true, (427763/1000000)⟩, ⟨569, true, (35481/200000)⟩, ⟨368, true, (34619/250000)⟩, ⟨467, true, (116131/1000000)⟩, ⟨346, true, (89383/250000)⟩, ⟨67, true, (105561/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 79, 15, 83, 6, 4, 39], ⟨367, true, (33873/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [49, 80, 39, 81, 107, 46, 34], ⟨37, true, (9719/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [50, 81, 40, 82, 72, 29], ⟨57, false, (546237/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,9, false⟩, [51, 82, 41, 83, 72, 71], ⟨79, false, (331967/500000)⟩⟩, ⟨.polynomial 58, [11, 25], ⟨58, true, (728249/1000000)⟩⟩, ⟨.polynomial 0, [3, 42, 95], ⟨34, true, (237691/500000)⟩⟩, ⟨.polynomial 59, [26, 15, 92], ⟨13, true, (75051/200000)⟩⟩, ⟨.polynomial 1, [112, 111, 30], ⟨45, true, (451347/1000000)⟩⟩]
def state11 : List Endpoint := [⟨45, true, (451347/1000000)⟩, ⟨13, true, (75051/200000)⟩, ⟨34, true, (237691/500000)⟩, ⟨58, true, (728249/1000000)⟩, ⟨79, false, (331967/500000)⟩, ⟨57, false, (546237/1000000)⟩, ⟨37, true, (9719/40000)⟩, ⟨367, true, (33873/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [113, 110, 21], ⟨49, true, (22073/50000)⟩⟩, ⟨.polynomial 60, [18, 28, 45], ⟨18, true, (429541/1000000)⟩⟩, ⟨.polynomial 61, [17, 112, 21], ⟨79, true, (182957/500000)⟩⟩, ⟨.polynomial 62, [30, 113, 21], ⟨89, true, (464709/1000000)⟩⟩, ⟨.polynomial 3, [12, 110, 102], ⟨234, true, (369837/1000000)⟩⟩, ⟨.polynomial 4, [41, 107, 99], ⟨123, true, (178481/500000)⟩⟩, ⟨.polynomial 63, [109, 106, 17], ⟨259, true, (72681/200000)⟩⟩, ⟨.polynomial 64, [16, 107, 26], ⟨279, true, (6258/15625)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (6258/15625)⟩, ⟨259, true, (72681/200000)⟩, ⟨123, true, (178481/500000)⟩, ⟨234, true, (369837/1000000)⟩, ⟨89, true, (464709/1000000)⟩, ⟨79, true, (182957/500000)⟩, ⟨18, true, (429541/1000000)⟩, ⟨49, true, (22073/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [34, 108, 26], ⟨289, true, (7996/15625)⟩⟩, ⟨.polynomial 5, [107, 105, 33], ⟨345, true, (313517/1000000)⟩⟩, ⟨.polynomial 66, [108, 17, 23], ⟨346, true, (5914/15625)⟩⟩, ⟨.polynomial 67, [109, 53, 34], ⟨349, true, (485539/1000000)⟩⟩, ⟨.polynomial 6, [34, 100, 55], ⟨158, true, (265529/500000)⟩⟩, ⟨.polynomial 68, [131, 13, 130, 15, 97], ⟨24, true, (54807/250000)⟩⟩, ⟨.polynomial 8, [132, 17, 131, 67, 98], ⟨28, true, (127867/1000000)⟩⟩, ⟨.polynomial 69, [18, 126, 50, 13, 91], ⟨15, true, (86313/500000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (86313/500000)⟩, ⟨28, true, (127867/1000000)⟩, ⟨24, true, (54807/250000)⟩, ⟨158, true, (265529/500000)⟩, ⟨349, true, (485539/1000000)⟩, ⟨346, true, (5914/15625)⟩, ⟨345, true, (313517/1000000)⟩, ⟨289, true, (7996/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨15, true, (86313/500000)⟩, ⟨28, true, (127867/1000000)⟩, ⟨24, true, (54807/250000)⟩, ⟨158, true, (265529/500000)⟩, ⟨349, true, (485539/1000000)⟩, ⟨346, true, (5914/15625)⟩, ⟨345, true, (313517/1000000)⟩, ⟨289, true, (7996/15625)⟩, ⟨279, true, (6258/15625)⟩, ⟨259, true, (72681/200000)⟩, ⟨123, true, (178481/500000)⟩, ⟨234, true, (369837/1000000)⟩, ⟨89, true, (464709/1000000)⟩, ⟨79, true, (182957/500000)⟩, ⟨18, true, (429541/1000000)⟩, ⟨49, true, (22073/50000)⟩, ⟨45, true, (451347/1000000)⟩, ⟨13, true, (75051/200000)⟩, ⟨34, true, (237691/500000)⟩, ⟨58, true, (728249/1000000)⟩, ⟨79, false, (331967/500000)⟩, ⟨57, false, (546237/1000000)⟩, ⟨237, true, (183837/1000000)⟩, ⟨127, true, (427763/1000000)⟩, ⟨67, true, (105561/1000000)⟩, ⟨57, true, (6252/15625)⟩, ⟨16, true, (15791/125000)⟩, ⟨469, true, (12773/50000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨568, true, (205603/500000)⟩, ⟨456, true, (265347/1000000)⟩, ⟨169, true, (1557/15625)⟩, ⟨135, false, (172427/250000)⟩, ⟨236, true, (85481/500000)⟩, ⟨589, true, (103151/250000)⟩, ⟨178, true, (30439/250000)⟩, ⟨47, true, (139407/1000000)⟩, ⟨78, true, (93671/500000)⟩, ⟨147, true, (225971/1000000)⟩, ⟨137, true, (124871/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨249, false, (434441/500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨123, false, (71425232247/125000000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨25, false, (11690346051/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23022135847/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨245, true, (1864259717/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 31, 32, 33, 37, 38, 41, 46, 47, 48, 49, 52, 53, 59, 61, 66, 67, 68, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [95, 38, 19, 24, 21], ⟨68, true, (172631/1000000)⟩⟩, ⟨.polynomial 71, [12, 82, 11, 7, 49], ⟨235, true, (82579/200000)⟩⟩, ⟨.polynomial 72, [12, 81, 95, 83, 61], ⟨138, true, (141/625)⟩⟩, ⟨.polynomial 73, [9, 81, 8, 84, 51], ⟨356, true, (31277/100000)⟩⟩, ⟨.polynomial 16, [94, 8, 93, 86, 64], ⟨479, true, (199349/1000000)⟩⟩, ⟨.polynomial 17, [5, 40, 24, 79, 49], ⟨59, true, (6011/31250)⟩⟩, ⟨.polynomial 18, [23, 80, 100, 87, 70], ⟨139, true, (6681/40000)⟩⟩, ⟨.polynomial 74, [21, 81, 101, 10, 71], ⟨189, true, (170539/1000000)⟩⟩]
def state14 : List Endpoint := [⟨189, true, (170539/1000000)⟩, ⟨139, true, (6681/40000)⟩, ⟨59, true, (6011/31250)⟩, ⟨479, true, (199349/1000000)⟩, ⟨356, true, (31277/100000)⟩, ⟨138, true, (141/625)⟩, ⟨235, true, (82579/200000)⟩, ⟨68, true, (172631/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [91, 82, 1, 84, 41], ⟨149, true, (25831/200000)⟩⟩, ⟨.polynomial 76, [46, 89, 34, 91, 76], ⟨457, true, (13191/100000)⟩⟩, ⟨.polynomial 77, [11, 89, 29, 103, 62], ⟨38, true, (127517/1000000)⟩⟩, ⟨.polynomial 21, [30, 83, 23, 84, 54], ⟨78, true, (19703/100000)⟩⟩, ⟨.polynomial 22, [105, 47, 19, 91, 64], ⟨389, true, (44679/200000)⟩⟩, ⟨.polynomial 25, [91, 28, 45, 31, 6, 109, 78], ⟨369, true, (146571/1000000)⟩⟩, ⟨.polynomial 78, [25, 40, 97, 112, 24, 110, 70], ⟨36, true, (80117/500000)⟩⟩, ⟨.polynomial 79, [7, 110, 50, 41, 89, 14, 59], ⟨69, true, (116333/1000000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (116333/1000000)⟩, ⟨36, true, (80117/500000)⟩, ⟨369, true, (146571/1000000)⟩, ⟨389, true, (44679/200000)⟩, ⟨78, true, (19703/100000)⟩, ⟨38, true, (127517/1000000)⟩, ⟨457, true, (13191/100000)⟩, ⟨149, true, (25831/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [89, 105, 88, 108, 51, 106, 71], ⟨579, true, (24369/100000)⟩⟩, ⟨.polynomial 80, [23, 40, 93, 39, 98, 107, 65], ⟨257, true, (290423/1000000)⟩⟩, ⟨.polynomial 81, [101, 102, 96, 107, 23, 103, 75], ⟨146, true, (222141/1000000)⟩⟩, ⟨.polynomial 82, [100, 103, 97, 28, 15, 104, 76], ⟨156, true, (89857/500000)⟩⟩, ⟨.polynomial 83, [115, 60, 44, 101, 45, 98, 88], ⟨567, true, (13139/62500)⟩⟩, ⟨.polynomial 32, [108, 14, 105, 102, 30, 99, 79], ⟨569, true, (178379/1000000)⟩⟩, ⟨.polynomial 84, [52, 15, 57, 100, 0, 19, 55], ⟨689, true, (213563/1000000)⟩⟩, ⟨.polynomial 85, [124, 54, 21, 119, 123, 28, 92], ⟨246, true, (211783/1000000)⟩⟩]
def state16 : List Endpoint := [⟨246, true, (211783/1000000)⟩, ⟨689, true, (213563/1000000)⟩, ⟨569, true, (178379/1000000)⟩, ⟨567, true, (13139/62500)⟩, ⟨156, true, (89857/500000)⟩, ⟨146, true, (222141/1000000)⟩, ⟨257, true, (290423/1000000)⟩, ⟨579, true, (24369/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [125, 14, 121, 114, 124, 106, 83], ⟨47, true, (140457/1000000)⟩⟩, ⟨.polynomial 34, [104, 51, 44, 103, 14, 5, 94], ⟨168, true, (7903/50000)⟩⟩, ⟨.polynomial 86, [45, 58, 61, 52, 20, 0, 87], ⟨156, true, (179873/1000000)⟩⟩, ⟨.polynomial 87, [25, 63, 115, 104, 37, 100, 60], ⟨278, true, (17689/100000)⟩⟩, ⟨.polynomial 37, [109, 100, 102, 105, 21, 101, 74], ⟨178, true, (12433/100000)⟩⟩, ⟨.polynomial 38, [126, 101, 108, 42, 18, 12, 92], ⟨379, true, (27501/125000)⟩⟩, ⟨.polynomial 39, [41, 102, 112, 37, 120, 17, 75], ⟨237, true, (93153/500000)⟩⟩, ⟨.polynomial 41, [16, 57, 109], ⟨13, true, (189781/500000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (189781/500000)⟩, ⟨237, true, (93153/500000)⟩, ⟨379, true, (27501/125000)⟩, ⟨178, true, (12433/100000)⟩, ⟨278, true, (17689/100000)⟩, ⟨156, true, (179873/1000000)⟩, ⟨168, true, (7903/50000)⟩, ⟨47, true, (140457/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [17, 16, 18], ⟨39, true, (211569/500000)⟩⟩, ⟨.polynomial 88, [129, 17, 60], ⟨49, true, (464793/1000000)⟩⟩, ⟨.polynomial 89, [129, 58, 13], ⟨57, true, (81757/200000)⟩⟩, ⟨.polynomial 90, [34, 19, 12], ⟨89, true, (502527/1000000)⟩⟩, ⟨.polynomial 45, [5, 126, 118], ⟨234, true, (186153/500000)⟩⟩, ⟨.polynomial 91, [71, 121, 23], ⟨239, true, (410533/1000000)⟩⟩, ⟨.polynomial 46, [128, 10, 113], ⟨248, true, (36289/100000)⟩⟩, ⟨.polynomial 47, [126, 123, 17], ⟨259, true, (364379/1000000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (364379/1000000)⟩, ⟨248, true, (36289/100000)⟩, ⟨239, true, (410533/1000000)⟩, ⟨234, true, (186153/500000)⟩, ⟨89, true, (502527/1000000)⟩, ⟨57, true, (81757/200000)⟩, ⟨49, true, (464793/1000000)⟩, ⟨39, true, (211569/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨259, true, (364379/1000000)⟩, ⟨248, true, (36289/100000)⟩, ⟨239, true, (410533/1000000)⟩, ⟨234, true, (186153/500000)⟩, ⟨89, true, (502527/1000000)⟩, ⟨57, true, (81757/200000)⟩, ⟨49, true, (464793/1000000)⟩, ⟨39, true, (211569/500000)⟩, ⟨13, true, (189781/500000)⟩, ⟨237, true, (93153/500000)⟩, ⟨379, true, (27501/125000)⟩, ⟨178, true, (12433/100000)⟩, ⟨278, true, (17689/100000)⟩, ⟨156, true, (179873/1000000)⟩, ⟨168, true, (7903/50000)⟩, ⟨47, true, (140457/1000000)⟩, ⟨246, true, (211783/1000000)⟩, ⟨567, true, (13139/62500)⟩, ⟨146, true, (222141/1000000)⟩, ⟨257, true, (290423/1000000)⟩, ⟨579, true, (24369/100000)⟩, ⟨69, true, (116333/1000000)⟩, ⟨36, true, (80117/500000)⟩, ⟨369, true, (146571/1000000)⟩, ⟨389, true, (44679/200000)⟩, ⟨78, true, (19703/100000)⟩, ⟨38, true, (127517/1000000)⟩, ⟨457, true, (13191/100000)⟩, ⟨149, true, (25831/200000)⟩, ⟨189, true, (170539/1000000)⟩, ⟨139, true, (6681/40000)⟩, ⟨479, true, (199349/1000000)⟩, ⟨356, true, (31277/100000)⟩, ⟨138, true, (141/625)⟩, ⟨235, true, (82579/200000)⟩, ⟨28, true, (127867/1000000)⟩, ⟨24, true, (54807/250000)⟩, ⟨346, true, (5914/15625)⟩, ⟨279, true, (6258/15625)⟩, ⟨45, true, (451347/1000000)⟩, ⟨58, true, (728249/1000000)⟩, ⟨79, false, (331967/500000)⟩, ⟨57, false, (546237/1000000)⟩, ⟨67, true, (105561/1000000)⟩, ⟨16, true, (15791/125000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨147, true, (225971/1000000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨249, false, (434441/500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨123, false, (71425232247/125000000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨25, false, (11690346051/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 41, 42, 45, 48, 56, 59, 60, 61, 64, 66, 68, 69, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [19, 12, 80], ⟨258, true, (560313/1000000)⟩⟩, ⟨.polynomial 50, [90, 88, 28], ⟨345, true, (31791/100000)⟩⟩, ⟨.polynomial 51, [91, 12, 33], ⟨349, true, (512357/1000000)⟩⟩, ⟨.polynomial 52, [48, 83, 14], ⟨158, true, (8338/15625)⟩⟩, ⟨.polynomial 53, [84, 24, 83], ⟨589, true, (42969/100000)⟩⟩, ⟨.polynomial 55, [5, 83], ⟨59, true, (197821/1000000)⟩⟩, ⟨.polynomial 56, [9], ⟨123, true, (186153/500000)⟩⟩, ⟨.polynomial 57, [5], ⟨135, false, (68209/100000)⟩⟩]
def state19 : List Endpoint := [⟨135, false, (68209/100000)⟩, ⟨123, true, (186153/500000)⟩, ⟨59, true, (197821/1000000)⟩, ⟨589, true, (42969/100000)⟩, ⟨158, true, (8338/15625)⟩, ⟨349, true, (512357/1000000)⟩, ⟨345, true, (31791/100000)⟩, ⟨258, true, (560313/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 40, 108, 30, 107, 38, 89], ⟨169, true, (101643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 94, 53, 31, 48, 7, 92], ⟨456, true, (274893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [85, 95, 54, 32, 16, 7, 38], ⟨469, true, (67121/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 96, 55, 33, 51, 97, 7], ⟨568, true, (26469/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 97, 56, 34, 37, 96, 23], ⟨678, true, (59357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [88, 98, 57, 35, 17, 37, 42], ⟨689, true, (236249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [87, 4, 114, 115, 120, 17, 48], ⟨236, true, (18097/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [88, 5, 115, 116, 50, 16, 14], ⟨268, true, (225859/1000000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (225859/1000000)⟩, ⟨236, true, (18097/100000)⟩, ⟨689, true, (236249/1000000)⟩, ⟨678, true, (59357/500000)⟩, ⟨568, true, (26469/62500)⟩, ⟨469, true, (67121/250000)⟩, ⟨456, true, (274893/1000000)⟩, ⟨169, true, (101643/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [58, 33, 59, 116, 56, 41], ⟨68, true, (4357/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [59, 34, 60, 117, 93, 104], ⟨356, false, (122777/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [60, 35, 61, 118, 44, 104, 102], ⟨368, true, (35557/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [61, 36, 62, 119, 87, 14, 98], ⟨689, false, (449943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 100, 45, 25, 119, 101, 49], ⟨179, true, (811/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [88, 110, 117, 30, 116, 18], ⟨479, true, (40871/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 107, 114, 7, 60, 32, 1], ⟨679, true, (37703/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [87, 46, 113, 8, 127, 31, 122], ⟨16, true, (26501/200000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (26501/200000)⟩, ⟨679, true, (37703/200000)⟩, ⟨479, true, (40871/200000)⟩, ⟨179, true, (811/6250)⟩, ⟨689, false, (449943/1000000)⟩, ⟨368, true, (35557/250000)⟩, ⟨356, false, (122777/250000)⟩, ⟨68, true, (4357/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [86, 106, 36, 120, 129, 63, 64], ⟨57, true, (208717/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [87, 107, 37, 121, 128, 126, 8], ⟨67, true, (2687/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [88, 108, 38, 122, 119, 16, 14], ⟨567, true, (106757/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [88, 16, 117, 43, 124, 118], ⟨126, true, (95121/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [88, 41, 0, 121, 124, 55, 75], ⟨467, true, (116861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [86, 43, 13, 1, 29, 110, 24], ⟨569, true, (189799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [86, 57, 117, 119, 136, 66, 135], ⟨27, true, (80667/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [87, 58, 118, 120, 24, 128, 125], ⟨127, true, (439003/1000000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (439003/1000000)⟩, ⟨27, true, (80667/500000)⟩, ⟨569, true, (189799/1000000)⟩, ⟨467, true, (116861/1000000)⟩, ⟨126, true, (95121/1000000)⟩, ⟨567, true, (106757/500000)⟩, ⟨67, true, (2687/25000)⟩, ⟨57, true, (208717/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, true, (439003/1000000)⟩, ⟨27, true, (80667/500000)⟩, ⟨569, true, (189799/1000000)⟩, ⟨467, true, (116861/1000000)⟩, ⟨567, true, (106757/500000)⟩, ⟨67, true, (2687/25000)⟩, ⟨57, true, (208717/500000)⟩, ⟨16, true, (26501/200000)⟩, ⟨679, true, (37703/200000)⟩, ⟨479, true, (40871/200000)⟩, ⟨179, true, (811/6250)⟩, ⟨689, false, (449943/1000000)⟩, ⟨368, true, (35557/250000)⟩, ⟨356, false, (122777/250000)⟩, ⟨68, true, (4357/25000)⟩, ⟨268, true, (225859/1000000)⟩, ⟨236, true, (18097/100000)⟩, ⟨689, true, (236249/1000000)⟩, ⟨678, true, (59357/500000)⟩, ⟨469, true, (67121/250000)⟩, ⟨456, true, (274893/1000000)⟩, ⟨169, true, (101643/1000000)⟩, ⟨135, false, (68209/100000)⟩, ⟨123, true, (186153/500000)⟩, ⟨59, true, (197821/1000000)⟩, ⟨589, true, (42969/100000)⟩, ⟨158, true, (8338/15625)⟩, ⟨345, true, (31791/100000)⟩, ⟨259, true, (364379/1000000)⟩, ⟨239, true, (410533/1000000)⟩, ⟨89, true, (502527/1000000)⟩, ⟨39, true, (211569/500000)⟩, ⟨379, true, (27501/125000)⟩, ⟨178, true, (12433/100000)⟩, ⟨168, true, (7903/50000)⟩, ⟨47, true, (140457/1000000)⟩, ⟨146, true, (222141/1000000)⟩, ⟨579, true, (24369/100000)⟩, ⟨69, true, (116333/1000000)⟩, ⟨36, true, (80117/500000)⟩, ⟨369, true, (146571/1000000)⟩, ⟨38, true, (127517/1000000)⟩, ⟨139, true, (6681/40000)⟩, ⟨138, true, (141/625)⟩, ⟨235, true, (82579/200000)⟩, ⟨346, true, (5914/15625)⟩, ⟨58, true, (728249/1000000)⟩, ⟨79, false, (331967/500000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨147, true, (225971/1000000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 39, 42, 43, 46, 47, 50, 52, 53, 54, 55, 58, 62, 65, 66, 69, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [55, 79, 9, 82, 45, 12, 40], ⟨367, true, (45699/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 80, 10, 83, 37, 35, 22], ⟨167, true, (142861/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 81, 39, 82, 103, 43, 33], ⟨37, true, (255687/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [56, 82, 40, 83, 74, 27], ⟨57, false, (136189/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [57, 83, 41, 84, 50, 34], ⟨78, true, (50819/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [58, 84, 42, 85, 49, 102, 34], ⟨237, true, (99139/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [59, 85, 43, 86, 68, 34], ⟨257, false, (120713/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 86, 44, 87, 95, 50, 49], ⟨137, true, (51639/200000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (51639/200000)⟩, ⟨257, false, (120713/250000)⟩, ⟨237, true, (99139/500000)⟩, ⟨78, true, (50819/250000)⟩, ⟨57, false, (136189/250000)⟩, ⟨37, true, (255687/1000000)⟩, ⟨167, true, (142861/1000000)⟩, ⟨367, true, (45699/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [13, 26], ⟨58, true, (183261/250000)⟩⟩, ⟨.polynomial 0, [6, 44, 98], ⟨34, true, (61143/125000)⟩⟩, ⟨.polynomial 59, [49, 17, 95], ⟨13, true, (385739/1000000)⟩⟩, ⟨.polynomial 1, [111, 110, 31], ⟨45, true, (460893/1000000)⟩⟩, ⟨.polynomial 2, [112, 50, 31], ⟨49, true, (477817/1000000)⟩⟩, ⟨.polynomial 92, [20, 18, 11], ⟨17, true, (191423/500000)⟩⟩, ⟨.polynomial 60, [21, 28, 48], ⟨18, true, (92969/200000)⟩⟩, ⟨.polynomial 61, [20, 53, 23], ⟨79, true, (51541/125000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (51541/125000)⟩, ⟨18, true, (92969/200000)⟩, ⟨17, true, (191423/500000)⟩, ⟨49, true, (477817/1000000)⟩, ⟨45, true, (460893/1000000)⟩, ⟨13, true, (385739/1000000)⟩, ⟨34, true, (61143/125000)⟩, ⟨58, true, (183261/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [30, 54, 33], ⟨89, true, (263431/500000)⟩⟩, ⟨.polynomial 3, [11, 112, 106], ⟨234, true, (192139/500000)⟩⟩, ⟨.polynomial 63, [110, 108, 20], ⟨259, true, (375799/1000000)⟩⟩, ⟨.polynomial 65, [34, 109, 36], ⟨289, true, (138777/250000)⟩⟩, ⟨.polynomial 93, [109, 12, 70], ⟨134, true, (288583/500000)⟩⟩, ⟨.polynomial 66, [110, 20, 24], ⟨346, true, (392657/1000000)⟩⟩, ⟨.polynomial 67, [111, 54, 31], ⟨349, true, (517363/1000000)⟩⟩, ⟨.polynomial 94, [27, 103, 41], ⟨568, true, (106307/250000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (106307/250000)⟩, ⟨349, true, (517363/1000000)⟩, ⟨346, true, (392657/1000000)⟩, ⟨134, true, (288583/500000)⟩, ⟨289, true, (138777/250000)⟩, ⟨259, true, (375799/1000000)⟩, ⟨234, true, (192139/500000)⟩, ⟨89, true, (263431/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [129, 12, 128, 14, 101], ⟨24, true, (56291/250000)⟩⟩, ⟨.polynomial 8, [130, 16, 129, 66, 102], ⟨28, true, (16283/125000)⟩⟩, ⟨.polynomial 69, [17, 124, 50, 11, 95], ⟨15, true, (185711/1000000)⟩⟩, ⟨.polynomial 70, [126, 22, 18, 32, 23], ⟨68, true, (44833/250000)⟩⟩, ⟨.polynomial 71, [10, 116, 51, 55, 86], ⟨235, true, (431687/1000000)⟩⟩, ⟨.polynomial 72, [52, 115, 126, 117, 96], ⟨138, true, (115973/500000)⟩⟩, ⟨.polynomial 73, [57, 115, 8, 118, 88], ⟨356, true, (161797/500000)⟩⟩, ⟨.polynomial 95, [6, 58, 19, 13, 109], ⟨245, true, (93379/250000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (93379/250000)⟩, ⟨356, true, (161797/500000)⟩, ⟨138, true, (115973/500000)⟩, ⟨235, true, (431687/1000000)⟩, ⟨68, true, (44833/250000)⟩, ⟨15, true, (185711/1000000)⟩, ⟨28, true, (16283/125000)⟩, ⟨24, true, (56291/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [128, 121, 127, 11, 100], ⟨147, true, (7071/31250)⟩⟩, ⟨.polynomial 16, [128, 10, 127, 122, 101], ⟨479, true, (205289/1000000)⟩⟩, ⟨.polynomial 17, [7, 59, 25, 115, 88], ⟨59, true, (51209/250000)⟩⟩, ⟨.polynomial 96, [123, 60, 121, 116, 89], ⟨359, true, (186159/500000)⟩⟩, ⟨.polynomial 18, [25, 117, 134, 124, 108], ⟨139, true, (84443/500000)⟩⟩, ⟨.polynomial 74, [22, 118, 135, 63, 109], ⟨189, true, (177263/1000000)⟩⟩, ⟨.polynomial 75, [17, 119, 1, 121, 60], ⟨149, true, (65699/500000)⟩⟩, ⟨.polynomial 76, [74, 126, 45, 128, 114], ⟨457, true, (68199/500000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (68199/500000)⟩, ⟨149, true, (65699/500000)⟩, ⟨189, true, (177263/1000000)⟩, ⟨139, true, (84443/500000)⟩, ⟨359, true, (186159/500000)⟩, ⟨59, true, (51209/250000)⟩, ⟨479, true, (205289/1000000)⟩, ⟨147, true, (7071/31250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨457, true, (68199/500000)⟩, ⟨149, true, (65699/500000)⟩, ⟨189, true, (177263/1000000)⟩, ⟨139, true, (84443/500000)⟩, ⟨359, true, (186159/500000)⟩, ⟨59, true, (51209/250000)⟩, ⟨479, true, (205289/1000000)⟩, ⟨147, true, (7071/31250)⟩, ⟨245, true, (93379/250000)⟩, ⟨356, true, (161797/500000)⟩, ⟨138, true, (115973/500000)⟩, ⟨235, true, (431687/1000000)⟩, ⟨68, true, (44833/250000)⟩, ⟨28, true, (16283/125000)⟩, ⟨568, true, (106307/250000)⟩, ⟨346, true, (392657/1000000)⟩, ⟨134, true, (288583/500000)⟩, ⟨289, true, (138777/250000)⟩, ⟨259, true, (375799/1000000)⟩, ⟨234, true, (192139/500000)⟩, ⟨89, true, (263431/500000)⟩, ⟨79, true, (51541/125000)⟩, ⟨17, true, (191423/500000)⟩, ⟨49, true, (477817/1000000)⟩, ⟨45, true, (460893/1000000)⟩, ⟨34, true, (61143/125000)⟩, ⟨58, true, (183261/250000)⟩, ⟨137, true, (51639/200000)⟩, ⟨257, false, (120713/250000)⟩, ⟨237, true, (99139/500000)⟩, ⟨57, false, (136189/250000)⟩, ⟨127, true, (439003/1000000)⟩, ⟨27, true, (80667/500000)⟩, ⟨67, true, (2687/25000)⟩, ⟨57, true, (208717/500000)⟩, ⟨16, true, (26501/200000)⟩, ⟨679, true, (37703/200000)⟩, ⟨179, true, (811/6250)⟩, ⟨689, false, (449943/1000000)⟩, ⟨356, false, (122777/250000)⟩, ⟨236, true, (18097/100000)⟩, ⟨689, true, (236249/1000000)⟩, ⟨678, true, (59357/500000)⟩, ⟨469, true, (67121/250000)⟩, ⟨456, true, (274893/1000000)⟩, ⟨169, true, (101643/1000000)⟩, ⟨135, false, (68209/100000)⟩, ⟨123, true, (186153/500000)⟩, ⟨589, true, (42969/100000)⟩, ⟨345, true, (31791/100000)⟩, ⟨178, true, (12433/100000)⟩, ⟨79, false, (331967/500000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨14, false, (4433/6250)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (13924534923/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 36, 40, 41, 45, 46, 47, 48, 50, 51, 53, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 73, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 77, [13, 89, 26, 100, 65], ⟨38, true, (128891/1000000)⟩⟩, ⟨.polynomial 21, [27, 83, 21, 84, 57], ⟨78, true, (208087/1000000)⟩⟩, ⟨.polynomial 22, [102, 50, 19, 91, 67], ⟨389, true, (9611/40000)⟩⟩, ⟨.polynomial 25, [91, 26, 48, 28, 6, 106, 79], ⟨369, true, (154891/1000000)⟩⟩, ⟨.polynomial 78, [23, 39, 20, 109, 51, 107, 72], ⟨36, true, (2612/15625)⟩⟩, ⟨.polynomial 79, [7, 107, 53, 40, 89, 17, 62], ⟨69, true, (31181/250000)⟩⟩, ⟨.polynomial 97, [51, 38, 99, 28, 100, 39, 57], ⟨126, true, (96359/1000000)⟩⟩, ⟨.polynomial 27, [90, 104, 89, 15, 55, 105, 74], ⟨579, true, (61713/250000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (61713/250000)⟩, ⟨126, true, (96359/1000000)⟩, ⟨69, true, (31181/250000)⟩, ⟨36, true, (2612/15625)⟩, ⟨369, true, (154891/1000000)⟩, ⟨389, true, (9611/40000)⟩, ⟨78, true, (208087/1000000)⟩, ⟨38, true, (128891/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 80, [57, 39, 94, 37, 99, 106, 69], ⟨257, true, (75347/250000)⟩⟩, ⟨.polynomial 82, [100, 102, 97, 27, 18, 103, 78], ⟨156, true, (18321/100000)⟩⟩, ⟨.polynomial 83, [112, 37, 43, 101, 44, 98, 89], ⟨567, true, (43263/200000)⟩⟩, ⟨.polynomial 85, [119, 55, 22, 114, 118, 26, 91], ⟨246, true, (55013/250000)⟩⟩, ⟨.polynomial 33, [120, 12, 116, 110, 119, 104, 82], ⟨47, true, (35269/250000)⟩⟩, ⟨.polynomial 34, [102, 48, 39, 101, 12, 3, 93], ⟨168, true, (8083/50000)⟩⟩, ⟨.polynomial 86, [40, 59, 62, 49, 19, 0, 86], ⟨156, true, (2982/15625)⟩⟩, ⟨.polynomial 98, [119, 65, 104, 37, 14, 67, 89], ⟨137, true, (129409/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (129409/500000)⟩, ⟨156, true, (2982/15625)⟩, ⟨168, true, (8083/50000)⟩, ⟨47, true, (35269/250000)⟩, ⟨246, true, (55013/250000)⟩, ⟨567, true, (43263/200000)⟩, ⟨156, true, (18321/100000)⟩, ⟨257, true, (75347/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 99, [100, 28, 117, 30, 21, 2, 54], ⟨15, true, (198553/1000000)⟩⟩, ⟨.polynomial 87, [28, 67, 113, 104, 64, 100, 63], ⟨278, true, (185941/1000000)⟩⟩, ⟨.polynomial 37, [109, 100, 102, 105, 21, 101, 77], ⟨178, true, (12461/100000)⟩⟩, ⟨.polynomial 38, [123, 101, 108, 40, 18, 11, 93], ⟨379, true, (235887/1000000)⟩⟩, ⟨.polynomial 39, [39, 102, 112, 37, 118, 17, 78], ⟨237, true, (99449/500000)⟩⟩, ⟨.polynomial 41, [16, 56, 109], ⟨13, true, (392673/1000000)⟩⟩, ⟨.polynomial 42, [17, 16, 18], ⟨39, true, (446783/1000000)⟩⟩, ⟨.polynomial 88, [126, 17, 66], ⟨49, true, (7597/15625)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (7597/15625)⟩, ⟨39, true, (446783/1000000)⟩, ⟨13, true, (392673/1000000)⟩, ⟨237, true, (99449/500000)⟩, ⟨379, true, (235887/1000000)⟩, ⟨178, true, (12461/100000)⟩, ⟨278, true, (185941/1000000)⟩, ⟨15, true, (198553/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 100, [57, 18, 60], ⟨79, true, (420719/1000000)⟩⟩, ⟨.polynomial 90, [37, 19, 66], ⟨89, true, (108061/200000)⟩⟩, ⟨.polynomial 45, [5, 124, 118], ⟨234, true, (192449/500000)⟩⟩, ⟨.polynomial 91, [67, 120, 23], ⟨239, true, (428861/1000000)⟩⟩, ⟨.polynomial 101, [126, 56, 83], ⟨245, false, (628781/1000000)⟩⟩, ⟨.polynomial 46, [127, 11, 114], ⟨248, true, (371941/1000000)⟩⟩, ⟨.polynomial 48, [21, 12, 113], ⟨258, true, (580329/1000000)⟩⟩, ⟨.polynomial 50, [123, 121, 31], ⟨345, true, (161199/500000)⟩⟩]
def state31 : List Endpoint := [⟨345, true, (161199/500000)⟩, ⟨258, true, (580329/1000000)⟩, ⟨248, true, (371941/1000000)⟩, ⟨245, false, (628781/1000000)⟩, ⟨239, true, (428861/1000000)⟩, ⟨234, true, (192449/500000)⟩, ⟨89, true, (108061/200000)⟩, ⟨79, true, (420719/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨345, true, (161199/500000)⟩, ⟨258, true, (580329/1000000)⟩, ⟨248, true, (371941/1000000)⟩, ⟨245, false, (628781/1000000)⟩, ⟨239, true, (428861/1000000)⟩, ⟨234, true, (192449/500000)⟩, ⟨89, true, (108061/200000)⟩, ⟨79, true, (420719/1000000)⟩, ⟨49, true, (7597/15625)⟩, ⟨39, true, (446783/1000000)⟩, ⟨13, true, (392673/1000000)⟩, ⟨237, true, (99449/500000)⟩, ⟨379, true, (235887/1000000)⟩, ⟨178, true, (12461/100000)⟩, ⟨278, true, (185941/1000000)⟩, ⟨15, true, (198553/1000000)⟩, ⟨137, true, (129409/500000)⟩, ⟨156, true, (2982/15625)⟩, ⟨168, true, (8083/50000)⟩, ⟨47, true, (35269/250000)⟩, ⟨246, true, (55013/250000)⟩, ⟨567, true, (43263/200000)⟩, ⟨579, true, (61713/250000)⟩, ⟨126, true, (96359/1000000)⟩, ⟨69, true, (31181/250000)⟩, ⟨36, true, (2612/15625)⟩, ⟨369, true, (154891/1000000)⟩, ⟨389, true, (9611/40000)⟩, ⟨78, true, (208087/1000000)⟩, ⟨38, true, (128891/1000000)⟩, ⟨457, true, (68199/500000)⟩, ⟨149, true, (65699/500000)⟩, ⟨189, true, (177263/1000000)⟩, ⟨139, true, (84443/500000)⟩, ⟨359, true, (186159/500000)⟩, ⟨59, true, (51209/250000)⟩, ⟨479, true, (205289/1000000)⟩, ⟨147, true, (7071/31250)⟩, ⟨138, true, (115973/500000)⟩, ⟨235, true, (431687/1000000)⟩, ⟨28, true, (16283/125000)⟩, ⟨346, true, (392657/1000000)⟩, ⟨259, true, (375799/1000000)⟩, ⟨45, true, (460893/1000000)⟩, ⟨58, true, (183261/250000)⟩, ⟨57, false, (136189/250000)⟩, ⟨67, true, (2687/25000)⟩, ⟨57, true, (208717/500000)⟩, ⟨16, true, (26501/200000)⟩, ⟨179, true, (811/6250)⟩, ⟨356, false, (122777/250000)⟩, ⟨678, true, (59357/500000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨128, false, (386986459641/500000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨125, false, (1052144181/1562500000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨249, true, (232969717473/400000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 50, 56, 58, 62, 65, 66, 67, 69, 71, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 102, [91, 16, 37], ⟨134, true, (57809/100000)⟩⟩, ⟨.polynomial 51, [92, 13, 37], ⟨349, true, (16693/31250)⟩⟩, ⟨.polynomial 52, [54, 84, 15], ⟨158, true, (66739/125000)⟩⟩, ⟨.polynomial 103, [24, 85, 54], ⟨568, true, (428029/1000000)⟩⟩, ⟨.polynomial 53, [86, 26, 85], ⟨589, true, (108213/250000)⟩⟩, ⟨.polynomial 54, [10, 65], ⟨236, true, (93387/500000)⟩⟩, ⟨.polynomial 104, [40, 56], ⟨569, true, (9679/50000)⟩⟩, ⟨.polynomial 56, [12], ⟨123, true, (192449/500000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (192449/500000)⟩, ⟨569, true, (9679/50000)⟩, ⟨236, true, (93387/500000)⟩, ⟨589, true, (108213/250000)⟩, ⟨568, true, (428029/1000000)⟩, ⟨158, true, (66739/125000)⟩, ⟨349, true, (16693/31250)⟩, ⟨134, true, (57809/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [8], ⟨135, false, (338801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [87, 96, 57, 34, 52, 9, 94], ⟨456, true, (139311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [88, 97, 58, 35, 18, 8, 41], ⟨469, true, (8829/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 98, 59, 36, 39, 97, 24], ⟨678, true, (4839/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 99, 60, 37, 19, 24, 61], ⟨679, true, (50429/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [91, 100, 61, 38, 19, 40, 45], ⟨689, true, (250953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [90, 4, 114, 115, 54, 16, 15], ⟨268, true, (11591/50000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [60, 36, 61, 115, 59, 43], ⟨68, true, (180153/1000000)⟩⟩]
def state33 : List Endpoint := [⟨68, true, (180153/1000000)⟩, ⟨268, true, (11591/50000)⟩, ⟨689, true, (250953/1000000)⟩, ⟨679, true, (50429/250000)⟩, ⟨678, true, (4839/40000)⟩, ⟨469, true, (8829/31250)⟩, ⟨456, true, (139311/500000)⟩, ⟨135, false, (338801/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [61, 37, 62, 116, 95, 105], ⟨356, false, (30467/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [62, 38, 63, 117, 89, 12, 98], ⟨689, false, (443647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [92, 14, 2, 118, 117, 101, 50], ⟨169, true, (12761/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [93, 101, 47, 66, 118, 102, 51], ⟨179, true, (133793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [91, 111, 116, 31, 117, 19], ⟨147, true, (56611/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [92, 112, 117, 32, 116, 19], ⟨479, true, (208427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [91, 48, 114, 16, 126, 32, 121], ⟨16, true, (134313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [90, 107, 37, 119, 128, 66, 67], ⟨57, true, (424677/1000000)⟩⟩]
def state34 : List Endpoint := [⟨57, true, (424677/1000000)⟩, ⟨16, true, (134313/1000000)⟩, ⟨479, true, (208427/1000000)⟩, ⟨147, true, (56611/250000)⟩, ⟨179, true, (133793/1000000)⟩, ⟨169, true, (12761/125000)⟩, ⟨689, false, (443647/1000000)⟩, ⟨356, false, (30467/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [91, 108, 38, 120, 127, 125, 8], ⟨67, true, (54263/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [92, 109, 39, 121, 118, 15, 21], ⟨567, true, (109401/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [92, 43, 49, 119, 122, 56, 5], ⟨467, true, (2941/25000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [91, 20, 119, 120, 125, 115, 54], ⟨368, true, (5761/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [91, 46, 13, 51, 70, 111, 23], ⟨569, true, (194379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [91, 59, 118, 120, 21, 126, 123], ⟨127, true, (446083/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [88, 111, 8, 114, 71, 2, 56], ⟨367, true, (93889/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [87, 112, 53, 113, 133, 60, 40], ⟨37, true, (8141/31250)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (8141/31250)⟩, ⟨367, true, (93889/500000)⟩, ⟨127, true, (446083/1000000)⟩, ⟨569, true, (194379/1000000)⟩, ⟨368, true, (5761/40000)⟩, ⟨467, true, (2941/25000)⟩, ⟨567, true, (109401/500000)⟩, ⟨67, true, (54263/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (8141/31250)⟩, ⟨367, true, (93889/500000)⟩, ⟨127, true, (446083/1000000)⟩, ⟨569, true, (194379/1000000)⟩, ⟨467, true, (2941/25000)⟩, ⟨567, true, (109401/500000)⟩, ⟨67, true, (54263/500000)⟩, ⟨57, true, (424677/1000000)⟩, ⟨16, true, (134313/1000000)⟩, ⟨479, true, (208427/1000000)⟩, ⟨147, true, (56611/250000)⟩, ⟨179, true, (133793/1000000)⟩, ⟨169, true, (12761/125000)⟩, ⟨689, false, (443647/1000000)⟩, ⟨356, false, (30467/62500)⟩, ⟨68, true, (180153/1000000)⟩, ⟨268, true, (11591/50000)⟩, ⟨689, true, (250953/1000000)⟩, ⟨679, true, (50429/250000)⟩, ⟨678, true, (4839/40000)⟩, ⟨469, true, (8829/31250)⟩, ⟨456, true, (139311/500000)⟩, ⟨135, false, (338801/500000)⟩, ⟨123, true, (192449/500000)⟩, ⟨236, true, (93387/500000)⟩, ⟨589, true, (108213/250000)⟩, ⟨158, true, (66739/125000)⟩, ⟨345, true, (161199/500000)⟩, ⟨245, false, (628781/1000000)⟩, ⟨239, true, (428861/1000000)⟩, ⟨89, true, (108061/200000)⟩, ⟨379, true, (235887/1000000)⟩, ⟨178, true, (12461/100000)⟩, ⟨15, true, (198553/1000000)⟩, ⟨156, true, (2982/15625)⟩, ⟨168, true, (8083/50000)⟩, ⟨47, true, (35269/250000)⟩, ⟨246, true, (55013/250000)⟩, ⟨579, true, (61713/250000)⟩, ⟨69, true, (31181/250000)⟩, ⟨36, true, (2612/15625)⟩, ⟨369, true, (154891/1000000)⟩, ⟨38, true, (128891/1000000)⟩, ⟨139, true, (84443/500000)⟩, ⟨59, true, (51209/250000)⟩, ⟨138, true, (115973/500000)⟩, ⟨235, true, (431687/1000000)⟩, ⟨259, true, (375799/1000000)⟩, ⟨58, true, (183261/250000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 35, 36, 38, 44, 45, 47, 49, 50, 51, 52, 54, 56, 57, 58, 61, 65, 67, 70, 71, 74, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [53, 76, 38, 77, 69, 44], ⟨57, false, (543597/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [54, 77, 39, 78, 49, 31], ⟨78, true, (52577/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [55, 78, 40, 79, 48, 94, 31], ⟨237, true, (204409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [56, 79, 41, 80, 64, 50], ⟨257, false, (240483/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 80, 42, 81, 89, 49, 47], ⟨137, true, (65511/250000)⟩⟩, ⟨.polynomial 58, [11, 24], ⟨58, true, (736351/1000000)⟩⟩, ⟨.polynomial 0, [6, 42, 92], ⟨34, true, (123647/250000)⟩⟩, ⟨.polynomial 59, [47, 15, 89], ⟨13, true, (394481/1000000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (394481/1000000)⟩, ⟨34, true, (123647/250000)⟩, ⟨58, true, (736351/1000000)⟩, ⟨137, true, (65511/250000)⟩, ⟨257, false, (240483/500000)⟩, ⟨237, true, (204409/1000000)⟩, ⟨78, true, (52577/250000)⟩, ⟨57, false, (543597/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 1, [103, 102, 29], ⟨45, true, (232311/500000)⟩⟩, ⟨.polynomial 60, [17, 24, 44], ⟨18, true, (238063/500000)⟩⟩, ⟨.polynomial 61, [16, 49, 28], ⟨79, true, (217483/500000)⟩⟩, ⟨.polynomial 62, [26, 50, 28], ⟨89, true, (55583/100000)⟩⟩, ⟨.polynomial 3, [9, 102, 98], ⟨234, true, (390409/1000000)⟩⟩, ⟨.polynomial 105, [37, 100, 54], ⟨239, true, (86933/200000)⟩⟩, ⟨.polynomial 106, [51, 101, 34], ⟨249, true, (29779/50000)⟩⟩, ⟨.polynomial 63, [103, 102, 18], ⟨259, true, (380379/1000000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (380379/1000000)⟩, ⟨249, true, (29779/50000)⟩, ⟨239, true, (86933/200000)⟩, ⟨234, true, (390409/1000000)⟩, ⟨89, true, (55583/100000)⟩, ⟨79, true, (217483/500000)⟩, ⟨18, true, (238063/500000)⟩, ⟨45, true, (232311/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [32, 103, 33], ⟨289, true, (575773/1000000)⟩⟩, ⟨.polynomial 93, [103, 12, 27], ⟨134, true, (36343/62500)⟩⟩, ⟨.polynomial 66, [104, 19, 22], ⟨346, true, (199209/500000)⟩⟩, ⟨.polynomial 67, [105, 50, 28], ⟨349, true, (268657/500000)⟩⟩, ⟨.polynomial 94, [25, 97, 39], ⟨568, true, (432777/1000000)⟩⟩, ⟨.polynomial 68, [121, 12, 120, 14, 95], ⟨24, true, (113753/500000)⟩⟩, ⟨.polynomial 8, [122, 16, 121, 64, 96], ⟨28, true, (131131/1000000)⟩⟩, ⟨.polynomial 70, [117, 21, 17, 29, 22], ⟨68, true, (45747/250000)⟩⟩]
def state38 : List Endpoint := [⟨68, true, (45747/250000)⟩, ⟨28, true, (131131/1000000)⟩, ⟨24, true, (113753/500000)⟩, ⟨568, true, (432777/1000000)⟩, ⟨349, true, (268657/500000)⟩, ⟨346, true, (199209/500000)⟩, ⟨134, true, (36343/62500)⟩, ⟨289, true, (575773/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 71, [11, 109, 47, 51, 82], ⟨235, true, (110879/250000)⟩⟩, ⟨.polynomial 72, [48, 108, 117, 110, 90], ⟨138, true, (118577/500000)⟩⟩, ⟨.polynomial 95, [4, 53, 17, 13, 101], ⟨245, true, (191299/500000)⟩⟩, ⟨.polynomial 15, [118, 113, 117, 9, 93], ⟨147, true, (113539/500000)⟩⟩, ⟨.polynomial 16, [118, 8, 13, 114, 94], ⟨479, true, (211469/1000000)⟩⟩, ⟨.polynomial 17, [62, 54, 23, 107, 83], ⟨59, true, (213769/1000000)⟩⟩, ⟨.polynomial 18, [22, 108, 123, 115, 100], ⟨139, true, (85219/500000)⟩⟩, ⟨.polynomial 74, [21, 109, 124, 57, 101], ⟨189, true, (44829/250000)⟩⟩]
def state39 : List Endpoint := [⟨189, true, (44829/250000)⟩, ⟨139, true, (85219/500000)⟩, ⟨59, true, (213769/1000000)⟩, ⟨479, true, (211469/1000000)⟩, ⟨147, true, (113539/500000)⟩, ⟨245, true, (191299/500000)⟩, ⟨138, true, (118577/500000)⟩, ⟨235, true, (110879/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨189, true, (44829/250000)⟩, ⟨139, true, (85219/500000)⟩, ⟨59, true, (213769/1000000)⟩, ⟨479, true, (211469/1000000)⟩, ⟨147, true, (113539/500000)⟩, ⟨245, true, (191299/500000)⟩, ⟨138, true, (118577/500000)⟩, ⟨235, true, (110879/250000)⟩, ⟨68, true, (45747/250000)⟩, ⟨28, true, (131131/1000000)⟩, ⟨568, true, (432777/1000000)⟩, ⟨346, true, (199209/500000)⟩, ⟨134, true, (36343/62500)⟩, ⟨289, true, (575773/1000000)⟩, ⟨259, true, (380379/1000000)⟩, ⟨249, true, (29779/50000)⟩, ⟨239, true, (86933/200000)⟩, ⟨234, true, (390409/1000000)⟩, ⟨89, true, (55583/100000)⟩, ⟨79, true, (217483/500000)⟩, ⟨45, true, (232311/500000)⟩, ⟨58, true, (736351/1000000)⟩, ⟨137, true, (65511/250000)⟩, ⟨257, false, (240483/500000)⟩, ⟨237, true, (204409/1000000)⟩, ⟨57, false, (543597/1000000)⟩, ⟨127, true, (446083/1000000)⟩, ⟨67, true, (54263/500000)⟩, ⟨57, true, (424677/1000000)⟩, ⟨16, true, (134313/1000000)⟩, ⟨179, true, (133793/1000000)⟩, ⟨169, true, (12761/125000)⟩, ⟨689, false, (443647/1000000)⟩, ⟨356, false, (30467/62500)⟩, ⟨689, true, (250953/1000000)⟩, ⟨679, true, (50429/250000)⟩, ⟨678, true, (4839/40000)⟩, ⟨469, true, (8829/31250)⟩, ⟨456, true, (139311/500000)⟩, ⟨135, false, (338801/500000)⟩, ⟨123, true, (192449/500000)⟩, ⟨236, true, (93387/500000)⟩, ⟨589, true, (108213/250000)⟩, ⟨345, true, (161199/500000)⟩, ⟨245, false, (628781/1000000)⟩, ⟨178, true, (12461/100000)⟩, ⟨156, true, (2982/15625)⟩, ⟨47, true, (35269/250000)⟩, ⟨246, true, (55013/250000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 31, 34, 38, 39, 40, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 64, 66, 68, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 75, [12, 78, 1, 80, 39], ⟨149, true, (133349/1000000)⟩⟩, ⟨.polynomial 76, [48, 85, 29, 87, 73], ⟨457, true, (138321/1000000)⟩⟩, ⟨.polynomial 77, [11, 85, 23, 94, 63], ⟨38, true, (129569/1000000)⟩⟩, ⟨.polynomial 21, [24, 79, 21, 80, 56], ⟨78, true, (106709/500000)⟩⟩, ⟨.polynomial 22, [96, 46, 17, 87, 65], ⟨389, true, (61937/250000)⟩⟩, ⟨.polynomial 107, [22, 99, 48, 102, 12, 100, 49], ⟨36, true, (85513/500000)⟩⟩, ⟨.polynomial 79, [6, 100, 48, 35, 84, 14, 60], ⟨69, true, (63561/500000)⟩⟩, ⟨.polynomial 108, [89, 22, 38, 24, 8, 55, 70], ⟨369, true, (797/5000)⟩⟩]
def state40 : List Endpoint := [⟨369, true, (797/5000)⟩, ⟨69, true, (63561/500000)⟩, ⟨36, true, (85513/500000)⟩, ⟨389, true, (61937/250000)⟩, ⟨78, true, (106709/500000)⟩, ⟨38, true, (129569/1000000)⟩, ⟨457, true, (138321/1000000)⟩, ⟨149, true, (133349/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [85, 23, 84, 13, 50, 98, 70], ⟨579, true, (251377/1000000)⟩⟩, ⟨.polynomial 80, [52, 35, 89, 33, 94, 99, 67], ⟨257, true, (61707/200000)⟩⟩, ⟨.polynomial 83, [104, 32, 37, 95, 38, 92, 83], ⟨567, true, (43831/200000)⟩⟩, ⟨.polynomial 85, [111, 49, 18, 106, 110, 22, 85], ⟨246, true, (223887/1000000)⟩⟩, ⟨.polynomial 33, [112, 10, 108, 102, 111, 98, 77], ⟨47, true, (141341/1000000)⟩⟩, ⟨.polynomial 34, [96, 42, 34, 95, 10, 59, 87], ⟨168, true, (82039/500000)⟩⟩, ⟨.polynomial 86, [35, 45, 56, 43, 16, 0, 81], ⟨156, true, (97643/500000)⟩⟩, ⟨.polynomial 99, [93, 23, 108, 25, 17, 1, 47], ⟨15, true, (10407/50000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (10407/50000)⟩, ⟨156, true, (97643/500000)⟩, ⟨168, true, (82039/500000)⟩, ⟨47, true, (141341/1000000)⟩, ⟨246, true, (223887/1000000)⟩, ⟨567, true, (43831/200000)⟩, ⟨257, true, (61707/200000)⟩, ⟨579, true, (251377/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 87, [23, 61, 105, 97, 56, 93, 55], ⟨278, true, (38251/200000)⟩⟩, ⟨.polynomial 109, [24, 93, 31, 98, 33, 94, 67], ⟨359, true, (377833/1000000)⟩⟩, ⟨.polynomial 37, [103, 94, 96, 99, 19, 95, 74], ⟨178, true, (31211/250000)⟩⟩, ⟨.polynomial 38, [115, 95, 102, 38, 16, 10, 88], ⟨379, true, (122043/500000)⟩⟩, ⟨.polynomial 39, [37, 96, 106, 33, 110, 15, 75], ⟨237, true, (51169/250000)⟩⟩, ⟨.polynomial 41, [15, 50, 103], ⟨13, true, (398339/1000000)⟩⟩, ⟨.polynomial 42, [16, 15, 14], ⟨39, true, (114387/250000)⟩⟩, ⟨.polynomial 88, [118, 16, 60], ⟨49, true, (10053/20000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (10053/20000)⟩, ⟨39, true, (114387/250000)⟩, ⟨13, true, (398339/1000000)⟩, ⟨237, true, (51169/250000)⟩, ⟨379, true, (122043/500000)⟩, ⟨178, true, (31211/250000)⟩, ⟨359, true, (377833/1000000)⟩, ⟨278, true, (38251/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 100, [51, 17, 59], ⟨79, true, (109341/250000)⟩⟩, ⟨.polynomial 90, [33, 18, 59], ⟨89, true, (561063/1000000)⟩⟩, ⟨.polynomial 45, [5, 116, 112], ⟨234, true, (97669/250000)⟩⟩, ⟨.polynomial 91, [68, 114, 19], ⟨239, true, (219587/500000)⟩⟩, ⟨.polynomial 101, [118, 51, 80], ⟨245, false, (125379/200000)⟩⟩, ⟨.polynomial 110, [17, 116, 66], ⟨249, true, (119883/200000)⟩⟩, ⟨.polynomial 46, [120, 13, 109], ⟨248, true, (75451/200000)⟩⟩, ⟨.polynomial 48, [21, 14, 108], ⟨258, true, (59279/100000)⟩⟩]
def state43 : List Endpoint := [⟨258, true, (59279/100000)⟩, ⟨248, true, (75451/200000)⟩, ⟨249, true, (119883/200000)⟩, ⟨245, false, (125379/200000)⟩, ⟨239, true, (219587/500000)⟩, ⟨234, true, (97669/250000)⟩, ⟨89, true, (561063/1000000)⟩, ⟨79, true, (109341/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [118, 116, 30], ⟨345, true, (324321/1000000)⟩⟩, ⟨.polynomial 102, [119, 55, 37], ⟨134, true, (291061/500000)⟩⟩, ⟨.polynomial 51, [120, 14, 37], ⟨349, true, (109711/200000)⟩⟩, ⟨.polynomial 52, [84, 112, 16], ⟨158, true, (267073/500000)⟩⟩, ⟨.polynomial 103, [25, 113, 72], ⟨568, true, (43313/100000)⟩⟩, ⟨.polynomial 53, [114, 28, 113], ⟨589, true, (437377/1000000)⟩⟩, ⟨.polynomial 54, [11, 95], ⟨236, true, (189577/1000000)⟩⟩, ⟨.polynomial 104, [21, 72], ⟨569, true, (19779/100000)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (19779/100000)⟩, ⟨236, true, (189577/1000000)⟩, ⟨589, true, (437377/1000000)⟩, ⟨568, true, (43313/100000)⟩, ⟨158, true, (267073/500000)⟩, ⟨349, true, (109711/200000)⟩, ⟨134, true, (291061/500000)⟩, ⟨345, true, (324321/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨569, true, (19779/100000)⟩, ⟨236, true, (189577/1000000)⟩, ⟨589, true, (437377/1000000)⟩, ⟨568, true, (43313/100000)⟩, ⟨158, true, (267073/500000)⟩, ⟨349, true, (109711/200000)⟩, ⟨134, true, (291061/500000)⟩, ⟨345, true, (324321/1000000)⟩, ⟨258, true, (59279/100000)⟩, ⟨248, true, (75451/200000)⟩, ⟨249, true, (119883/200000)⟩, ⟨245, false, (125379/200000)⟩, ⟨239, true, (219587/500000)⟩, ⟨234, true, (97669/250000)⟩, ⟨89, true, (561063/1000000)⟩, ⟨79, true, (109341/250000)⟩, ⟨49, true, (10053/20000)⟩, ⟨39, true, (114387/250000)⟩, ⟨13, true, (398339/1000000)⟩, ⟨237, true, (51169/250000)⟩, ⟨379, true, (122043/500000)⟩, ⟨178, true, (31211/250000)⟩, ⟨278, true, (38251/200000)⟩, ⟨15, true, (10407/50000)⟩, ⟨156, true, (97643/500000)⟩, ⟨168, true, (82039/500000)⟩, ⟨47, true, (141341/1000000)⟩, ⟨246, true, (223887/1000000)⟩, ⟨567, true, (43831/200000)⟩, ⟨257, true, (61707/200000)⟩, ⟨579, true, (251377/1000000)⟩, ⟨369, true, (797/5000)⟩, ⟨69, true, (63561/500000)⟩, ⟨36, true, (85513/500000)⟩, ⟨389, true, (61937/250000)⟩, ⟨78, true, (106709/500000)⟩, ⟨38, true, (129569/1000000)⟩, ⟨457, true, (138321/1000000)⟩, ⟨149, true, (133349/1000000)⟩, ⟨189, true, (44829/250000)⟩, ⟨139, true, (85219/500000)⟩, ⟨59, true, (213769/1000000)⟩, ⟨138, true, (118577/500000)⟩, ⟨235, true, (110879/250000)⟩, ⟨28, true, (131131/1000000)⟩, ⟨346, true, (199209/500000)⟩, ⟨289, true, (575773/1000000)⟩, ⟨259, true, (380379/1000000)⟩, ⟨45, true, (232311/500000)⟩, ⟨58, true, (736351/1000000)⟩, ⟨57, false, (543597/1000000)⟩, ⟨67, true, (54263/500000)⟩, ⟨57, true, (424677/1000000)⟩, ⟨16, true, (134313/1000000)⟩, ⟨179, true, (133793/1000000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 49, 51, 53, 54, 60, 61, 65, 67, 68, 69, 70, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [13], ⟨123, true, (97669/250000)⟩⟩, ⟨.polynomial 57, [8], ⟨135, false, (675679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 90, 55, 35, 50, 9, 88], ⟨456, true, (70007/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [82, 91, 56, 36, 19, 8, 41], ⟨469, true, (291033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 92, 57, 37, 39, 91, 25], ⟨678, true, (61063/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 93, 58, 38, 20, 25, 59], ⟨679, true, (209117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 94, 59, 39, 20, 40, 45], ⟨689, true, (257523/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [84, 4, 107, 108, 51, 16, 15], ⟨268, true, (117521/500000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (117521/500000)⟩, ⟨689, true, (257523/1000000)⟩, ⟨679, true, (209117/1000000)⟩, ⟨678, true, (61063/500000)⟩, ⟨469, true, (291033/1000000)⟩, ⟨456, true, (70007/250000)⟩, ⟨135, false, (675679/1000000)⟩, ⟨123, true, (97669/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [58, 36, 59, 108, 57, 43], ⟨68, true, (1147/6250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [59, 37, 60, 109, 89, 99], ⟨356, false, (485281/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [60, 38, 61, 110, 83, 12, 92], ⟨689, false, (1373/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [86, 14, 2, 111, 110, 95, 50], ⟨169, true, (102309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 95, 47, 64, 111, 96, 51], ⟨179, true, (16939/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [85, 105, 109, 32, 110, 19], ⟨147, true, (227197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [86, 106, 110, 33, 24, 19], ⟨479, true, (214283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [85, 46, 108, 16, 119, 33, 114], ⟨16, true, (67547/500000)⟩⟩]
def state46 : List Endpoint := [⟨16, true, (67547/500000)⟩, ⟨479, true, (214283/1000000)⟩, ⟨147, true, (227197/1000000)⟩, ⟨179, true, (16939/125000)⟩, ⟨169, true, (102309/1000000)⟩, ⟨689, false, (1373/3125)⟩, ⟨356, false, (485281/1000000)⟩, ⟨68, true, (1147/6250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [84, 101, 38, 112, 121, 64, 65], ⟨57, true, (107121/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [85, 102, 39, 113, 120, 118, 8], ⟨67, true, (54563/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [86, 103, 40, 114, 112, 15, 21], ⟨567, true, (55529/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [85, 19, 112, 113, 117, 108, 53], ⟨368, true, (145169/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [86, 20, 113, 114, 116, 57, 5], ⟨467, true, (118507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [86, 58, 111, 113, 20, 118, 116], ⟨127, true, (112333/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [83, 104, 7, 107, 28, 64, 62], ⟨137, true, (265769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [84, 105, 8, 108, 68, 3, 54], ⟨367, true, (190267/1000000)⟩⟩]
def state47 : List Endpoint := [⟨367, true, (190267/1000000)⟩, ⟨137, true, (265769/1000000)⟩, ⟨127, true, (112333/250000)⟩, ⟨467, true, (118507/1000000)⟩, ⟨368, true, (145169/1000000)⟩, ⟨567, true, (55529/250000)⟩, ⟨67, true, (54563/500000)⟩, ⟨57, true, (107121/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [83, 106, 54, 107, 126, 60, 41], ⟨37, true, (32843/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [84, 107, 55, 108, 100, 66], ⟨57, false, (271061/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [85, 108, 56, 109, 75, 40], ⟨78, true, (107141/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [86, 109, 57, 110, 70, 125, 39], ⟨237, true, (104033/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [87, 110, 58, 111, 95, 75], ⟨257, false, (480209/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [88, 111, 59, 112, 37, 75], ⟨278, true, (193001/1000000)⟩⟩, ⟨.polynomial 58, [12, 25], ⟨58, true, (369051/500000)⟩⟩, ⟨.polynomial 0, [6, 57, 123], ⟨34, true, (99417/200000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (99417/200000)⟩, ⟨58, true, (369051/500000)⟩, ⟨278, true, (193001/1000000)⟩, ⟨257, false, (480209/1000000)⟩, ⟨237, true, (104033/500000)⟩, ⟨78, true, (107141/500000)⟩, ⟨57, false, (271061/500000)⟩, ⟨37, true, (32843/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨34, true, (99417/200000)⟩, ⟨58, true, (369051/500000)⟩, ⟨278, true, (193001/1000000)⟩, ⟨257, false, (480209/1000000)⟩, ⟨237, true, (104033/500000)⟩, ⟨78, true, (107141/500000)⟩, ⟨57, false, (271061/500000)⟩, ⟨367, true, (190267/1000000)⟩, ⟨137, true, (265769/1000000)⟩, ⟨127, true, (112333/250000)⟩, ⟨467, true, (118507/1000000)⟩, ⟨567, true, (55529/250000)⟩, ⟨67, true, (54563/500000)⟩, ⟨57, true, (107121/250000)⟩, ⟨16, true, (67547/500000)⟩, ⟨479, true, (214283/1000000)⟩, ⟨147, true, (227197/1000000)⟩, ⟨179, true, (16939/125000)⟩, ⟨169, true, (102309/1000000)⟩, ⟨689, false, (1373/3125)⟩, ⟨356, false, (485281/1000000)⟩, ⟨68, true, (1147/6250)⟩, ⟨268, true, (117521/500000)⟩, ⟨689, true, (257523/1000000)⟩, ⟨679, true, (209117/1000000)⟩, ⟨678, true, (61063/500000)⟩, ⟨469, true, (291033/1000000)⟩, ⟨456, true, (70007/250000)⟩, ⟨135, false, (675679/1000000)⟩, ⟨123, true, (97669/250000)⟩, ⟨569, true, (19779/100000)⟩, ⟨236, true, (189577/1000000)⟩, ⟨589, true, (437377/1000000)⟩, ⟨158, true, (267073/500000)⟩, ⟨345, true, (324321/1000000)⟩, ⟨245, false, (125379/200000)⟩, ⟨379, true, (122043/500000)⟩, ⟨15, true, (10407/50000)⟩, ⟨156, true, (97643/500000)⟩, ⟨168, true, (82039/500000)⟩, ⟨47, true, (141341/1000000)⟩, ⟨246, true, (223887/1000000)⟩, ⟨257, true, (61707/200000)⟩, ⟨369, true, (797/5000)⟩, ⟨69, true, (63561/500000)⟩, ⟨36, true, (85513/500000)⟩, ⟨38, true, (129569/1000000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 39, 43, 52, 55, 56, 57, 58, 59, 61, 63, 64, 65, 68, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [45, 14, 80], ⟨13, true, (4989/12500)⟩⟩, ⟨.polynomial 1, [94, 93, 28], ⟨45, true, (116507/250000)⟩⟩, ⟨.polynomial 60, [16, 23, 41], ⟨18, true, (120673/250000)⟩⟩, ⟨.polynomial 61, [15, 47, 27], ⟨79, true, (89073/200000)⟩⟩, ⟨.polynomial 62, [25, 48, 27], ⟨89, true, (113633/200000)⟩⟩, ⟨.polynomial 3, [9, 93, 89], ⟨234, true, (197033/500000)⟩⟩, ⟨.polynomial 105, [37, 91, 49], ⟨239, true, (441977/1000000)⟩⟩, ⟨.polynomial 106, [48, 92, 33], ⟨249, true, (7599/12500)⟩⟩]
def state49 : List Endpoint := [⟨249, true, (7599/12500)⟩, ⟨239, true, (441977/1000000)⟩, ⟨234, true, (197033/500000)⟩, ⟨89, true, (113633/200000)⟩, ⟨79, true, (89073/200000)⟩, ⟨18, true, (120673/250000)⟩, ⟨45, true, (116507/250000)⟩, ⟨13, true, (4989/12500)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 111, [50, 10, 83], ⟨258, true, (74317/125000)⟩⟩, ⟨.polynomial 63, [95, 94, 39], ⟨259, true, (38379/100000)⟩⟩, ⟨.polynomial 65, [32, 95, 33], ⟨289, true, (117113/200000)⟩⟩, ⟨.polynomial 93, [95, 19, 27], ⟨134, true, (292983/500000)⟩⟩, ⟨.polynomial 66, [96, 19, 22], ⟨346, true, (200887/500000)⟩⟩, ⟨.polynomial 67, [97, 49, 28], ⟨349, true, (551369/1000000)⟩⟩, ⟨.polynomial 94, [25, 89, 39], ⟨568, true, (218621/500000)⟩⟩, ⟨.polynomial 68, [113, 13, 112, 15, 87], ⟨24, true, (45709/200000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (45709/200000)⟩, ⟨568, true, (218621/500000)⟩, ⟨349, true, (551369/1000000)⟩, ⟨346, true, (200887/500000)⟩, ⟨134, true, (292983/500000)⟩, ⟨289, true, (117113/200000)⟩, ⟨259, true, (38379/100000)⟩, ⟨258, true, (74317/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 8, [114, 17, 113, 62, 88], ⟨28, true, (131573/1000000)⟩⟩, ⟨.polynomial 70, [109, 22, 18, 29, 23], ⟨68, true, (37067/200000)⟩⟩, ⟨.polynomial 71, [12, 101, 47, 52, 74], ⟨235, true, (449537/1000000)⟩⟩, ⟨.polynomial 72, [48, 100, 109, 102, 82], ⟨138, true, (29943/125000)⟩⟩, ⟨.polynomial 95, [4, 54, 18, 14, 93], ⟨245, true, (77429/200000)⟩⟩, ⟨.polynomial 15, [110, 105, 109, 9, 85], ⟨147, true, (113957/500000)⟩⟩, ⟨.polynomial 16, [110, 8, 14, 106, 86], ⟨479, true, (54099/250000)⟩⟩, ⟨.polynomial 17, [60, 55, 24, 99, 75], ⟨59, true, (221043/1000000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (221043/1000000)⟩, ⟨479, true, (54099/250000)⟩, ⟨147, true, (113957/500000)⟩, ⟨245, true, (77429/200000)⟩, ⟨138, true, (29943/125000)⟩, ⟨235, true, (449537/1000000)⟩, ⟨68, true, (37067/200000)⟩, ⟨28, true, (131573/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [23, 100, 115, 107, 92], ⟨139, true, (85631/500000)⟩⟩, ⟨.polynomial 74, [22, 101, 116, 58, 93], ⟨189, true, (180523/1000000)⟩⟩, ⟨.polynomial 75, [14, 102, 1, 104, 54], ⟨149, true, (26921/200000)⟩⟩, ⟨.polynomial 76, [67, 109, 40, 111, 97], ⟨457, true, (34829/250000)⟩⟩, ⟨.polynomial 77, [11, 109, 29, 118, 87], ⟨38, true, (64961/500000)⟩⟩, ⟨.polynomial 21, [30, 103, 24, 104, 80], ⟨78, true, (3371/15625)⟩⟩, ⟨.polynomial 22, [120, 62, 19, 111, 89], ⟨389, true, (62909/250000)⟩⟩, ⟨.polynomial 23, [22, 105, 20, 106, 82], ⟨278, true, (194907/1000000)⟩⟩]
def state52 : List Endpoint := [⟨278, true, (194907/1000000)⟩, ⟨389, true, (62909/250000)⟩, ⟨78, true, (3371/15625)⟩, ⟨38, true, (64961/500000)⟩, ⟨457, true, (34829/250000)⟩, ⟨149, true, (26921/200000)⟩, ⟨189, true, (180523/1000000)⟩, ⟨139, true, (85631/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 107, [26, 124, 66, 127, 13, 125, 67], ⟨36, true, (173261/1000000)⟩⟩, ⟨.polynomial 79, [7, 125, 65, 47, 109, 15, 85], ⟨69, true, (64447/500000)⟩⟩, ⟨.polynomial 108, [114, 26, 52, 28, 9, 75, 95], ⟨369, true, (162337/1000000)⟩⟩, ⟨.polynomial 27, [110, 27, 109, 14, 67, 123, 95], ⟨579, true, (31899/125000)⟩⟩, ⟨.polynomial 80, [70, 45, 114, 40, 119, 124, 92], ⟨257, true, (155997/500000)⟩⟩, ⟨.polynomial 85, [135, 64, 18, 130, 134, 24, 109], ⟨246, true, (22593/100000)⟩⟩, ⟨.polynomial 33, [136, 10, 132, 126, 135, 122, 101], ⟨47, true, (70739/500000)⟩⟩, ⟨.polynomial 34, [120, 53, 40, 119, 10, 77, 111], ⟨168, true, (33073/200000)⟩⟩]
def state53 : List Endpoint := [⟨168, true, (33073/200000)⟩, ⟨47, true, (70739/500000)⟩, ⟨246, true, (22593/100000)⟩, ⟨257, true, (155997/500000)⟩, ⟨579, true, (31899/125000)⟩, ⟨369, true, (162337/1000000)⟩, ⟨69, true, (64447/500000)⟩, ⟨36, true, (173261/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨168, true, (33073/200000)⟩, ⟨47, true, (70739/500000)⟩, ⟨246, true, (22593/100000)⟩, ⟨257, true, (155997/500000)⟩, ⟨579, true, (31899/125000)⟩, ⟨369, true, (162337/1000000)⟩, ⟨69, true, (64447/500000)⟩, ⟨36, true, (173261/1000000)⟩, ⟨278, true, (194907/1000000)⟩, ⟨389, true, (62909/250000)⟩, ⟨78, true, (3371/15625)⟩, ⟨38, true, (64961/500000)⟩, ⟨457, true, (34829/250000)⟩, ⟨149, true, (26921/200000)⟩, ⟨189, true, (180523/1000000)⟩, ⟨139, true, (85631/500000)⟩, ⟨59, true, (221043/1000000)⟩, ⟨479, true, (54099/250000)⟩, ⟨147, true, (113957/500000)⟩, ⟨138, true, (29943/125000)⟩, ⟨235, true, (449537/1000000)⟩, ⟨68, true, (37067/200000)⟩, ⟨28, true, (131573/1000000)⟩, ⟨568, true, (218621/500000)⟩, ⟨346, true, (200887/500000)⟩, ⟨289, true, (117113/200000)⟩, ⟨259, true, (38379/100000)⟩, ⟨239, true, (441977/1000000)⟩, ⟨234, true, (197033/500000)⟩, ⟨79, true, (89073/200000)⟩, ⟨45, true, (116507/250000)⟩, ⟨58, true, (369051/500000)⟩, ⟨257, false, (480209/1000000)⟩, ⟨237, true, (104033/500000)⟩, ⟨57, false, (271061/500000)⟩, ⟨137, true, (265769/1000000)⟩, ⟨567, true, (55529/250000)⟩, ⟨67, true, (54563/500000)⟩, ⟨57, true, (107121/250000)⟩, ⟨16, true, (67547/500000)⟩, ⟨179, true, (16939/125000)⟩, ⟨169, true, (102309/1000000)⟩, ⟨689, false, (1373/3125)⟩, ⟨356, false, (485281/1000000)⟩, ⟨689, true, (257523/1000000)⟩, ⟨679, true, (209117/1000000)⟩, ⟨469, true, (291033/1000000)⟩, ⟨236, true, (189577/1000000)⟩, ⟨589, true, (437377/1000000)⟩, ⟨157, true, (158151/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨45, false, (1013536599/1600000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 33, 34, 36, 38, 41, 43, 44, 46, 48, 51, 52, 53, 54, 57, 58, 59, 60, 63, 64, 66, 71, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 86, [31, 41, 48, 39, 16, 0, 67], ⟨156, true, (198497/1000000)⟩⟩, ⟨.polynomial 99, [79, 22, 94, 24, 17, 1, 43], ⟨15, true, (214977/1000000)⟩⟩, ⟨.polynomial 109, [22, 78, 28, 83, 29, 79, 52], ⟨359, true, (19143/50000)⟩⟩, ⟨.polynomial 37, [88, 79, 81, 84, 18, 80, 59], ⟨178, true, (15621/125000)⟩⟩, ⟨.polynomial 38, [100, 80, 87, 33, 15, 8, 73], ⟨379, true, (248129/1000000)⟩⟩, ⟨.polynomial 41, [12, 44, 87], ⟨13, true, (80271/200000)⟩⟩, ⟨.polynomial 42, [13, 12, 11], ⟨39, true, (116123/250000)⟩⟩, ⟨.polynomial 88, [102, 13, 53], ⟨49, true, (512927/1000000)⟩⟩]
def state54 : List Endpoint := [⟨49, true, (512927/1000000)⟩, ⟨39, true, (116123/250000)⟩, ⟨13, true, (80271/200000)⟩, ⟨379, true, (248129/1000000)⟩, ⟨178, true, (15621/125000)⟩, ⟨359, true, (19143/50000)⟩, ⟨15, true, (214977/1000000)⟩, ⟨156, true, (198497/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 100, [45, 14, 53], ⟨79, true, (447137/1000000)⟩⟩, ⟨.polynomial 90, [30, 15, 53], ⟨89, true, (71469/125000)⟩⟩, ⟨.polynomial 91, [57, 97, 15], ⟨239, true, (222457/500000)⟩⟩, ⟨.polynomial 101, [101, 43, 63], ⟨245, false, (313069/500000)⟩⟩, ⟨.polynomial 110, [14, 99, 58], ⟨249, true, (609963/1000000)⟩⟩, ⟨.polynomial 46, [103, 21, 92], ⟨248, true, (380907/1000000)⟩⟩, ⟨.polynomial 48, [17, 22, 91], ⟨258, true, (599901/1000000)⟩⟩, ⟨.polynomial 50, [101, 99, 27], ⟨345, true, (81329/250000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (81329/250000)⟩, ⟨258, true, (599901/1000000)⟩, ⟨248, true, (380907/1000000)⟩, ⟨249, true, (609963/1000000)⟩, ⟨245, false, (313069/500000)⟩, ⟨239, true, (222457/500000)⟩, ⟨89, true, (71469/125000)⟩, ⟨79, true, (447137/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 102, [102, 51, 34], ⟨134, true, (586683/1000000)⟩⟩, ⟨.polynomial 51, [103, 12, 34], ⟨349, true, (22301/40000)⟩⟩, ⟨.polynomial 52, [67, 95, 14], ⟨158, true, (53427/100000)⟩⟩, ⟨.polynomial 53, [96, 23, 95], ⟨589, true, (55149/125000)⟩⟩, ⟨.polynomial 54, [48, 77], ⟨236, true, (95611/500000)⟩⟩, ⟨.polynomial 104, [18, 64], ⟨569, true, (100621/500000)⟩⟩, ⟨.polynomial 56, [50], ⟨123, true, (197033/500000)⟩⟩, ⟨.polynomial 57, [7], ⟨135, false, (168671/250000)⟩⟩]
def state56 : List Endpoint := [⟨135, false, (168671/250000)⟩, ⟨123, true, (197033/500000)⟩, ⟨569, true, (100621/500000)⟩, ⟨236, true, (95611/500000)⟩, ⟨589, true, (55149/125000)⟩, ⟨158, true, (53427/100000)⟩, ⟨349, true, (22301/40000)⟩, ⟨134, true, (586683/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [97, 106, 63, 31, 54, 8, 104], ⟨456, true, (70161/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [98, 107, 64, 32, 17, 7, 38], ⟨469, true, (74037/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [99, 108, 65, 33, 36, 107, 22], ⟨678, true, (122667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [100, 109, 66, 34, 18, 22, 67], ⟨679, true, (212847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [101, 110, 67, 35, 18, 37, 42], ⟨689, true, (261001/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [100, 4, 123, 124, 51, 15, 14], ⟨268, true, (118467/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [64, 66, 67, 124, 61, 40], ⟨68, true, (92793/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [65, 67, 68, 125, 105, 115], ⟨356, false, (483553/1000000)⟩⟩]
def state57 : List Endpoint := [⟨356, false, (483553/1000000)⟩, ⟨68, true, (92793/500000)⟩, ⟨268, true, (118467/500000)⟩, ⟨689, true, (261001/1000000)⟩, ⟨679, true, (212847/1000000)⟩, ⟨678, true, (122667/1000000)⟩, ⟨469, true, (74037/250000)⟩, ⟨456, true, (70161/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [66, 68, 69, 126, 99, 12, 108], ⟨689, false, (436003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [102, 56, 2, 127, 126, 111, 47], ⟨169, true, (2561/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [103, 111, 44, 72, 127, 112, 48], ⟨179, true, (136493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [101, 121, 125, 68, 126, 18], ⟨147, true, (14253/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [102, 122, 126, 69, 23, 18], ⟨479, true, (108963/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [101, 42, 124, 16, 135, 31, 130], ⟨16, true, (13551/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [100, 117, 46, 128, 137, 68, 69], ⟨57, true, (430619/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [101, 118, 47, 129, 136, 134, 8], ⟨67, true, (54747/500000)⟩⟩]
def state58 : List Endpoint := [⟨67, true, (54747/500000)⟩, ⟨57, true, (430619/1000000)⟩, ⟨16, true, (13551/100000)⟩, ⟨479, true, (108963/500000)⟩, ⟨147, true, (14253/62500)⟩, ⟨179, true, (136493/1000000)⟩, ⟨169, true, (2561/25000)⟩, ⟨689, false, (436003/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨67, true, (54747/500000)⟩, ⟨57, true, (430619/1000000)⟩, ⟨16, true, (13551/100000)⟩, ⟨479, true, (108963/500000)⟩, ⟨147, true, (14253/62500)⟩, ⟨179, true, (136493/1000000)⟩, ⟨169, true, (2561/25000)⟩, ⟨689, false, (436003/1000000)⟩, ⟨356, false, (483553/1000000)⟩, ⟨68, true, (92793/500000)⟩, ⟨268, true, (118467/500000)⟩, ⟨689, true, (261001/1000000)⟩, ⟨679, true, (212847/1000000)⟩, ⟨678, true, (122667/1000000)⟩, ⟨469, true, (74037/250000)⟩, ⟨456, true, (70161/250000)⟩, ⟨135, false, (168671/250000)⟩, ⟨123, true, (197033/500000)⟩, ⟨569, true, (100621/500000)⟩, ⟨236, true, (95611/500000)⟩, ⟨589, true, (55149/125000)⟩, ⟨158, true, (53427/100000)⟩, ⟨134, true, (586683/1000000)⟩, ⟨345, true, (81329/250000)⟩, ⟨258, true, (599901/1000000)⟩, ⟨245, false, (313069/500000)⟩, ⟨239, true, (222457/500000)⟩, ⟨89, true, (71469/125000)⟩, ⟨39, true, (116123/250000)⟩, ⟨379, true, (248129/1000000)⟩, ⟨15, true, (214977/1000000)⟩, ⟨156, true, (198497/1000000)⟩, ⟨168, true, (33073/200000)⟩, ⟨47, true, (70739/500000)⟩, ⟨246, true, (22593/100000)⟩, ⟨257, true, (155997/500000)⟩, ⟨579, true, (31899/125000)⟩, ⟨369, true, (162337/1000000)⟩, ⟨69, true, (64447/500000)⟩, ⟨36, true, (173261/1000000)⟩, ⟨278, true, (194907/1000000)⟩, ⟨389, true, (62909/250000)⟩, ⟨38, true, (64961/500000)⟩, ⟨457, true, (34829/250000)⟩, ⟨139, true, (85631/500000)⟩, ⟨59, true, (221043/1000000)⟩, ⟨138, true, (29943/125000)⟩, ⟨235, true, (449537/1000000)⟩, ⟨568, true, (218621/500000)⟩, ⟨346, true, (200887/500000)⟩, ⟨289, true, (117113/200000)⟩, ⟨259, true, (38379/100000)⟩, ⟨58, true, (369051/500000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 33, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 55, 56, 59, 60, 63, 64, 65, 66, 71, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [65, 81, 40, 92, 90, 15, 48], ⟨567, true, (224387/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [64, 19, 90, 91, 95, 86, 42], ⟨368, true, (36441/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [65, 20, 91, 92, 94, 45, 5], ⟨467, true, (119217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [65, 46, 89, 91, 20, 96, 94], ⟨127, true, (225619/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [62, 82, 7, 85, 26, 50, 48], ⟨137, true, (134141/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [63, 83, 8, 86, 54, 3, 42], ⟨367, true, (191723/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [62, 84, 42, 85, 104, 48, 34], ⟨37, true, (264127/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [63, 85, 43, 86, 79, 52], ⟨57, false, (540921/1000000)⟩⟩]
def state59 : List Endpoint := [⟨57, false, (540921/1000000)⟩, ⟨37, true, (264127/1000000)⟩, ⟨367, true, (191723/1000000)⟩, ⟨137, true, (134141/500000)⟩, ⟨127, true, (225619/500000)⟩, ⟨467, true, (119217/1000000)⟩, ⟨368, true, (36441/250000)⟩, ⟨567, true, (224387/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [64, 86, 44, 87, 60, 35], ⟨78, true, (216337/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [65, 87, 45, 88, 56, 103, 35], ⟨237, true, (26251/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [66, 88, 46, 89, 74, 61], ⟨257, false, (239823/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [67, 89, 47, 90, 35, 61], ⟨278, true, (195793/1000000)⟩⟩, ⟨.polynomial 0, [5, 45, 100], ⟨34, true, (99721/200000)⟩⟩, ⟨.polynomial 59, [52, 15, 97], ⟨13, true, (401771/1000000)⟩⟩, ⟨.polynomial 1, [111, 110, 29], ⟨45, true, (116661/250000)⟩⟩, ⟨.polynomial 112, [16, 6, 94], ⟨58, true, (184989/250000)⟩⟩]
def state60 : List Endpoint := [⟨58, true, (184989/250000)⟩, ⟨45, true, (116661/250000)⟩, ⟨13, true, (401771/1000000)⟩, ⟨34, true, (99721/200000)⟩, ⟨278, true, (195793/1000000)⟩, ⟨257, false, (239823/500000)⟩, ⟨237, true, (26251/125000)⟩, ⟨78, true, (216337/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [18, 25, 48], ⟨18, true, (486461/1000000)⟩⟩, ⟨.polynomial 61, [17, 55, 29], ⟨79, true, (90247/200000)⟩⟩, ⟨.polynomial 3, [8, 110, 106], ⟨234, true, (49501/125000)⟩⟩, ⟨.polynomial 105, [38, 108, 56], ⟨239, true, (446559/1000000)⟩⟩, ⟨.polynomial 106, [54, 109, 34], ⟨249, true, (307539/500000)⟩⟩, ⟨.polynomial 111, [56, 9, 100], ⟨258, true, (600787/1000000)⟩⟩, ⟨.polynomial 63, [112, 111, 40], ⟨259, true, (193621/500000)⟩⟩, ⟨.polynomial 65, [33, 112, 34], ⟨289, true, (118187/200000)⟩⟩]
def state61 : List Endpoint := [⟨289, true, (118187/200000)⟩, ⟨259, true, (193621/500000)⟩, ⟨258, true, (600787/1000000)⟩, ⟨249, true, (307539/500000)⟩, ⟨239, true, (446559/1000000)⟩, ⟨234, true, (49501/125000)⟩, ⟨79, true, (90247/200000)⟩, ⟨18, true, (486461/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 93, [112, 19, 28], ⟨134, true, (58933/100000)⟩⟩, ⟨.polynomial 66, [113, 19, 22], ⟨346, true, (20197/50000)⟩⟩, ⟨.polynomial 67, [114, 55, 29], ⟨349, true, (111811/200000)⟩⟩, ⟨.polynomial 94, [26, 106, 40], ⟨568, true, (220027/500000)⟩⟩, ⟨.polynomial 68, [130, 13, 129, 15, 104], ⟨24, true, (229149/1000000)⟩⟩, ⟨.polynomial 8, [131, 13, 130, 71, 105], ⟨28, true, (131913/1000000)⟩⟩, ⟨.polynomial 70, [126, 21, 14, 30, 22], ⟨68, true, (186977/1000000)⟩⟩, ⟨.polynomial 71, [12, 118, 48, 54, 92], ⟨235, true, (113217/250000)⟩⟩]
def state62 : List Endpoint := [⟨235, true, (113217/250000)⟩, ⟨68, true, (186977/1000000)⟩, ⟨28, true, (131913/1000000)⟩, ⟨24, true, (229149/1000000)⟩, ⟨568, true, (220027/500000)⟩, ⟨349, true, (111811/200000)⟩, ⟨346, true, (20197/50000)⟩, ⟨134, true, (58933/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨235, true, (113217/250000)⟩, ⟨68, true, (186977/1000000)⟩, ⟨28, true, (131913/1000000)⟩, ⟨24, true, (229149/1000000)⟩, ⟨568, true, (220027/500000)⟩, ⟨349, true, (111811/200000)⟩, ⟨346, true, (20197/50000)⟩, ⟨134, true, (58933/100000)⟩, ⟨289, true, (118187/200000)⟩, ⟨259, true, (193621/500000)⟩, ⟨258, true, (600787/1000000)⟩, ⟨249, true, (307539/500000)⟩, ⟨239, true, (446559/1000000)⟩, ⟨234, true, (49501/125000)⟩, ⟨79, true, (90247/200000)⟩, ⟨18, true, (486461/1000000)⟩, ⟨58, true, (184989/250000)⟩, ⟨45, true, (116661/250000)⟩, ⟨13, true, (401771/1000000)⟩, ⟨257, false, (239823/500000)⟩, ⟨237, true, (26251/125000)⟩, ⟨57, false, (540921/1000000)⟩, ⟨137, true, (134141/500000)⟩, ⟨127, true, (225619/500000)⟩, ⟨567, true, (224387/1000000)⟩, ⟨67, true, (54747/500000)⟩, ⟨57, true, (430619/1000000)⟩, ⟨16, true, (13551/100000)⟩, ⟨179, true, (136493/1000000)⟩, ⟨169, true, (2561/25000)⟩, ⟨689, false, (436003/1000000)⟩, ⟨356, false, (483553/1000000)⟩, ⟨689, true, (261001/1000000)⟩, ⟨679, true, (212847/1000000)⟩, ⟨469, true, (74037/250000)⟩, ⟨456, true, (70161/250000)⟩, ⟨135, false, (168671/250000)⟩, ⟨123, true, (197033/500000)⟩, ⟨236, true, (95611/500000)⟩, ⟨589, true, (55149/125000)⟩, ⟨158, true, (53427/100000)⟩, ⟨345, true, (81329/250000)⟩, ⟨245, false, (313069/500000)⟩, ⟨15, true, (214977/1000000)⟩, ⟨156, true, (198497/1000000)⟩, ⟨47, true, (70739/500000)⟩, ⟨246, true, (22593/100000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 27, 28, 31, 32, 33, 34, 37, 38, 39, 40, 43, 44, 46, 47, 48, 49, 51, 52, 53, 55, 57, 62, 63, 65, 66, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 72, [37, 79, 88, 81, 62], ⟨138, true, (120473/500000)⟩⟩, ⟨.polynomial 95, [4, 42, 18, 14, 72], ⟨245, true, (97377/250000)⟩⟩, ⟨.polynomial 15, [89, 84, 88, 9, 65], ⟨147, true, (114271/500000)⟩⟩, ⟨.polynomial 16, [89, 8, 14, 85, 66], ⟨479, true, (219167/1000000)⟩⟩, ⟨.polynomial 17, [47, 43, 20, 78, 55], ⟨59, true, (56639/250000)⟩⟩, ⟨.polynomial 18, [23, 79, 94, 86, 72], ⟨139, true, (42933/250000)⟩⟩, ⟨.polynomial 74, [21, 80, 95, 46, 73], ⟨189, true, (90607/500000)⟩⟩, ⟨.polynomial 75, [14, 81, 1, 83, 43], ⟨149, true, (27083/200000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (27083/200000)⟩, ⟨189, true, (90607/500000)⟩, ⟨139, true, (42933/250000)⟩, ⟨59, true, (56639/250000)⟩, ⟨479, true, (219167/1000000)⟩, ⟨147, true, (114271/500000)⟩, ⟨245, true, (97377/250000)⟩, ⟨138, true, (120473/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 76, [53, 88, 34, 90, 76], ⟨457, true, (4371/31250)⟩⟩, ⟨.polynomial 113, [35, 81, 23, 82, 57], ⟨78, true, (217489/1000000)⟩⟩, ⟨.polynomial 77, [12, 89, 26, 98, 68], ⟨38, true, (130251/1000000)⟩⟩, ⟨.polynomial 22, [99, 50, 19, 90, 69], ⟨389, true, (253921/1000000)⟩⟩, ⟨.polynomial 23, [22, 84, 20, 85, 62], ⟨278, true, (98413/500000)⟩⟩, ⟨.polynomial 107, [26, 103, 54, 106, 13, 104, 55], ⟨36, true, (87201/500000)⟩⟩, ⟨.polynomial 79, [7, 104, 53, 41, 88, 15, 65], ⟨69, true, (65081/500000)⟩⟩, ⟨.polynomial 108, [93, 26, 44, 28, 9, 61, 75], ⟨369, true, (32797/200000)⟩⟩]
def state64 : List Endpoint := [⟨369, true, (32797/200000)⟩, ⟨69, true, (65081/500000)⟩, ⟨36, true, (87201/500000)⟩, ⟨278, true, (98413/500000)⟩, ⟨389, true, (253921/1000000)⟩, ⟨38, true, (130251/1000000)⟩, ⟨78, true, (217489/1000000)⟩, ⟨457, true, (4371/31250)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 27, [89, 27, 88, 14, 55, 102, 75], ⟨579, true, (257567/1000000)⟩⟩, ⟨.polynomial 80, [58, 40, 93, 37, 98, 103, 72], ⟨257, true, (156949/500000)⟩⟩, ⟨.polynomial 85, [114, 53, 18, 109, 113, 24, 88], ⟨246, true, (227149/1000000)⟩⟩, ⟨.polynomial 33, [115, 10, 111, 105, 114, 101, 81], ⟨47, true, (28311/200000)⟩⟩, ⟨.polynomial 34, [99, 47, 36, 98, 9, 64, 90], ⟨168, true, (166333/1000000)⟩⟩, ⟨.polynomial 86, [37, 50, 60, 48, 16, 0, 85], ⟨156, true, (25119/125000)⟩⟩, ⟨.polynomial 99, [96, 23, 111, 26, 17, 1, 52], ⟨15, true, (13761/62500)⟩⟩, ⟨.polynomial 109, [23, 95, 32, 100, 35, 96, 70], ⟨359, true, (12071/31250)⟩⟩]
def state65 : List Endpoint := [⟨359, true, (12071/31250)⟩, ⟨15, true, (13761/62500)⟩, ⟨156, true, (25119/125000)⟩, ⟨168, true, (166333/1000000)⟩, ⟨47, true, (28311/200000)⟩, ⟨246, true, (227149/1000000)⟩, ⟨257, true, (156949/500000)⟩, ⟨579, true, (257567/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 37, [105, 96, 98, 101, 18, 97, 77], ⟨178, true, (125039/1000000)⟩⟩, ⟨.polynomial 38, [117, 97, 104, 39, 14, 8, 91], ⟨379, true, (62621/250000)⟩⟩, ⟨.polynomial 41, [12, 53, 104], ⟨13, true, (12591/31250)⟩⟩, ⟨.polynomial 42, [13, 12, 11], ⟨39, true, (468549/1000000)⟩⟩, ⟨.polynomial 88, [119, 13, 62], ⟨49, true, (51931/100000)⟩⟩, ⟨.polynomial 114, [55, 19, 102], ⟨58, true, (185277/250000)⟩⟩, ⟨.polynomial 100, [55, 15, 63], ⟨79, true, (452503/1000000)⟩⟩, ⟨.polynomial 90, [32, 16, 63], ⟨89, true, (28907/50000)⟩⟩]
def state66 : List Endpoint := [⟨89, true, (28907/50000)⟩, ⟨79, true, (452503/1000000)⟩, ⟨58, true, (185277/250000)⟩, ⟨49, true, (51931/100000)⟩, ⟨39, true, (468549/1000000)⟩, ⟨13, true, (12591/31250)⟩, ⟨379, true, (62621/250000)⟩, ⟨178, true, (125039/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 91, [70, 115, 16], ⟨239, true, (448207/1000000)⟩⟩, ⟨.polynomial 101, [119, 52, 82], ⟨245, false, (25023/40000)⟩⟩, ⟨.polynomial 110, [15, 117, 68], ⟨249, true, (616297/1000000)⟩⟩, ⟨.polynomial 48, [17, 22, 108], ⟨258, true, (150931/250000)⟩⟩, ⟨.polynomial 50, [118, 116, 27], ⟨345, true, (20367/62500)⟩⟩, ⟨.polynomial 102, [119, 59, 34], ⟨134, true, (9216/15625)⟩⟩, ⟨.polynomial 51, [120, 12, 34], ⟨349, true, (562651/1000000)⟩⟩, ⟨.polynomial 53, [112, 22, 111], ⟨589, true, (443567/1000000)⟩⟩]
def state67 : List Endpoint := [⟨589, true, (443567/1000000)⟩, ⟨349, true, (562651/1000000)⟩, ⟨134, true, (9216/15625)⟩, ⟨345, true, (20367/62500)⟩, ⟨258, true, (150931/250000)⟩, ⟨249, true, (616297/1000000)⟩, ⟨245, false, (25023/40000)⟩, ⟨239, true, (448207/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨589, true, (443567/1000000)⟩, ⟨349, true, (562651/1000000)⟩, ⟨134, true, (9216/15625)⟩, ⟨345, true, (20367/62500)⟩, ⟨258, true, (150931/250000)⟩, ⟨249, true, (616297/1000000)⟩, ⟨245, false, (25023/40000)⟩, ⟨239, true, (448207/1000000)⟩, ⟨89, true, (28907/50000)⟩, ⟨79, true, (452503/1000000)⟩, ⟨58, true, (185277/250000)⟩, ⟨49, true, (51931/100000)⟩, ⟨39, true, (468549/1000000)⟩, ⟨13, true, (12591/31250)⟩, ⟨379, true, (62621/250000)⟩, ⟨178, true, (125039/1000000)⟩, ⟨359, true, (12071/31250)⟩, ⟨15, true, (13761/62500)⟩, ⟨156, true, (25119/125000)⟩, ⟨47, true, (28311/200000)⟩, ⟨246, true, (227149/1000000)⟩, ⟨257, true, (156949/500000)⟩, ⟨579, true, (257567/1000000)⟩, ⟨369, true, (32797/200000)⟩, ⟨69, true, (65081/500000)⟩, ⟨36, true, (87201/500000)⟩, ⟨278, true, (98413/500000)⟩, ⟨389, true, (253921/1000000)⟩, ⟨38, true, (130251/1000000)⟩, ⟨78, true, (217489/1000000)⟩, ⟨457, true, (4371/31250)⟩, ⟨149, true, (27083/200000)⟩, ⟨189, true, (90607/500000)⟩, ⟨139, true, (42933/250000)⟩, ⟨59, true, (56639/250000)⟩, ⟨138, true, (120473/500000)⟩, ⟨235, true, (113217/250000)⟩, ⟨28, true, (131913/1000000)⟩, ⟨568, true, (220027/500000)⟩, ⟨346, true, (20197/50000)⟩, ⟨289, true, (118187/200000)⟩, ⟨259, true, (193621/500000)⟩, ⟨234, true, (49501/125000)⟩, ⟨45, true, (116661/250000)⟩, ⟨237, true, (26251/125000)⟩, ⟨57, false, (540921/1000000)⟩, ⟨567, true, (224387/1000000)⟩, ⟨67, true, (54747/500000)⟩, ⟨57, true, (430619/1000000)⟩, ⟨16, true, (13551/100000)⟩, ⟨179, true, (136493/1000000)⟩, ⟨356, false, (483553/1000000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨89, false, (107781/125000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 42, 44, 46, 48, 49, 53, 57, 60, 61, 64, 65, 66, 67, 68, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [42, 59], ⟨236, true, (38433/200000)⟩⟩, ⟨.polynomial 104, [17, 52], ⟨569, true, (25461/125000)⟩⟩, ⟨.polynomial 56, [44], ⟨123, true, (49501/125000)⟩⟩, ⟨.polynomial 57, [6], ⟨135, false, (42133/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 87, 53, 29, 47, 7, 85], ⟨456, true, (140479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [79, 88, 54, 30, 16, 6, 36], ⟨469, true, (74799/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 89, 55, 31, 35, 88, 21], ⟨678, true, (30759/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 90, 56, 32, 16, 21, 57], ⟨679, true, (214949/1000000)⟩⟩]
def state68 : List Endpoint := [⟨679, true, (214949/1000000)⟩, ⟨678, true, (30759/250000)⟩, ⟨469, true, (74799/250000)⟩, ⟨456, true, (140479/500000)⟩, ⟨135, false, (42133/62500)⟩, ⟨123, true, (49501/125000)⟩, ⟨569, true, (25461/125000)⟩, ⟨236, true, (38433/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 91, 57, 33, 16, 35, 40], ⟨689, true, (263049/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [54, 55, 56, 104, 19, 38], ⟨68, true, (11713/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [55, 56, 57, 105, 47, 14, 36], ⟨268, true, (119289/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [56, 57, 58, 106, 86, 96], ⟨356, false, (120579/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [57, 58, 59, 107, 81, 12, 89], ⟨689, false, (433689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 51, 3, 108, 107, 92, 45], ⟨169, true, (51257/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 92, 43, 62, 108, 93, 46], ⟨179, true, (27411/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [83, 102, 106, 59, 107, 17], ⟨147, true, (114317/500000)⟩⟩]
def state69 : List Endpoint := [⟨147, true, (114317/500000)⟩, ⟨179, true, (27411/200000)⟩, ⟨169, true, (51257/500000)⟩, ⟨689, false, (433689/1000000)⟩, ⟨356, false, (120579/250000)⟩, ⟨268, true, (119289/500000)⟩, ⟨68, true, (11713/62500)⟩, ⟨689, true, (263049/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [84, 103, 107, 60, 21, 17], ⟨479, true, (44013/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [83, 40, 105, 16, 116, 30, 111], ⟨16, true, (33931/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [82, 98, 44, 109, 118, 61, 28], ⟨57, true, (216037/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [83, 99, 45, 110, 117, 115, 9], ⟨67, true, (54909/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [84, 100, 46, 111, 109, 15, 58], ⟨567, true, (7053/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [83, 19, 109, 110, 114, 105, 48], ⟨368, true, (73057/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [84, 20, 110, 111, 113, 52, 5], ⟨467, true, (11963/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [84, 53, 108, 110, 20, 115, 113], ⟨127, true, (45233/100000)⟩⟩]
def state70 : List Endpoint := [⟨127, true, (45233/100000)⟩, ⟨467, true, (11963/100000)⟩, ⟨368, true, (73057/500000)⟩, ⟨567, true, (7053/31250)⟩, ⟨67, true, (54909/500000)⟩, ⟨57, true, (216037/500000)⟩, ⟨16, true, (33931/250000)⟩, ⟨479, true, (44013/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [81, 101, 7, 104, 26, 59, 57], ⟨137, true, (269839/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [82, 102, 8, 105, 64, 3, 48], ⟨367, true, (96299/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [81, 103, 48, 104, 123, 54, 38], ⟨37, true, (132509/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [82, 104, 49, 105, 98, 61], ⟨57, false, (54001/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [83, 105, 50, 106, 38, 36], ⟨78, true, (6809/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [84, 106, 51, 107, 65, 122, 36], ⟨237, true, (105551/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [85, 107, 52, 108, 93, 71], ⟨257, false, (119769/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [86, 108, 53, 109, 35, 71], ⟨278, true, (197311/1000000)⟩⟩]
def state71 : List Endpoint := [⟨278, true, (197311/1000000)⟩, ⟨257, false, (119769/250000)⟩, ⟨237, true, (105551/500000)⟩, ⟨78, true, (6809/31250)⟩, ⟨57, false, (54001/100000)⟩, ⟨37, true, (132509/500000)⟩, ⟨367, true, (96299/500000)⟩, ⟨137, true, (269839/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨278, true, (197311/1000000)⟩, ⟨257, false, (119769/250000)⟩, ⟨237, true, (105551/500000)⟩, ⟨78, true, (6809/31250)⟩, ⟨57, false, (54001/100000)⟩, ⟨37, true, (132509/500000)⟩, ⟨367, true, (96299/500000)⟩, ⟨137, true, (269839/1000000)⟩, ⟨127, true, (45233/100000)⟩, ⟨467, true, (11963/100000)⟩, ⟨567, true, (7053/31250)⟩, ⟨67, true, (54909/500000)⟩, ⟨57, true, (216037/500000)⟩, ⟨16, true, (33931/250000)⟩, ⟨479, true, (44013/200000)⟩, ⟨147, true, (114317/500000)⟩, ⟨179, true, (27411/200000)⟩, ⟨169, true, (51257/500000)⟩, ⟨689, false, (433689/1000000)⟩, ⟨356, false, (120579/250000)⟩, ⟨268, true, (119289/500000)⟩, ⟨68, true, (11713/62500)⟩, ⟨689, true, (263049/1000000)⟩, ⟨679, true, (214949/1000000)⟩, ⟨678, true, (30759/250000)⟩, ⟨469, true, (74799/250000)⟩, ⟨456, true, (140479/500000)⟩, ⟨135, false, (42133/62500)⟩, ⟨123, true, (49501/125000)⟩, ⟨569, true, (25461/125000)⟩, ⟨236, true, (38433/200000)⟩, ⟨589, true, (443567/1000000)⟩, ⟨345, true, (20367/62500)⟩, ⟨245, false, (25023/40000)⟩, ⟨379, true, (62621/250000)⟩, ⟨15, true, (13761/62500)⟩, ⟨156, true, (25119/125000)⟩, ⟨47, true, (28311/200000)⟩, ⟨246, true, (227149/1000000)⟩, ⟨257, true, (156949/500000)⟩, ⟨369, true, (32797/200000)⟩, ⟨69, true, (65081/500000)⟩, ⟨36, true, (87201/500000)⟩, ⟨38, true, (130251/1000000)⟩, ⟨278, false, (154891/500000)⟩, ⟨579, false, (188543/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 38, 46, 49, 50, 51, 52, 53, 55, 56, 57, 60, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 0, [5, 37, 78], ⟨34, true, (499573/1000000)⟩⟩, ⟨.polynomial 59, [43, 14, 75], ⟨13, true, (201563/500000)⟩⟩, ⟨.polynomial 1, [89, 88, 28], ⟨45, true, (233479/500000)⟩⟩, ⟨.polynomial 112, [15, 6, 72], ⟨58, true, (371481/500000)⟩⟩, ⟨.polynomial 61, [15, 45, 27], ⟨79, true, (454929/1000000)⟩⟩, ⟨.polynomial 62, [26, 46, 27], ⟨89, true, (580619/1000000)⟩⟩, ⟨.polynomial 3, [8, 88, 84], ⟨234, true, (198551/500000)⟩⟩, ⟨.polynomial 105, [37, 86, 47], ⟨239, true, (8983/20000)⟩⟩]
def state72 : List Endpoint := [⟨239, true, (8983/20000)⟩, ⟨234, true, (198551/500000)⟩, ⟨89, true, (580619/1000000)⟩, ⟨79, true, (454929/1000000)⟩, ⟨58, true, (371481/500000)⟩, ⟨45, true, (233479/500000)⟩, ⟨13, true, (201563/500000)⟩, ⟨34, true, (499573/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 106, [46, 87, 33], ⟨249, true, (123869/200000)⟩⟩, ⟨.polynomial 111, [48, 9, 78], ⟨258, true, (604209/1000000)⟩⟩, ⟨.polynomial 63, [90, 89, 39], ⟨259, true, (48711/125000)⟩⟩, ⟨.polynomial 65, [31, 90, 33], ⟨289, true, (594627/1000000)⟩⟩, ⟨.polynomial 93, [90, 19, 27], ⟨134, true, (591473/1000000)⟩⟩, ⟨.polynomial 66, [91, 19, 22], ⟨346, true, (101307/250000)⟩⟩, ⟨.polynomial 67, [92, 48, 28], ⟨349, true, (563549/1000000)⟩⟩, ⟨.polynomial 94, [25, 84, 39], ⟨568, true, (110433/250000)⟩⟩]
def state73 : List Endpoint := [⟨568, true, (110433/250000)⟩, ⟨349, true, (563549/1000000)⟩, ⟨346, true, (101307/250000)⟩, ⟨134, true, (591473/1000000)⟩, ⟨289, true, (594627/1000000)⟩, ⟨259, true, (48711/125000)⟩, ⟨258, true, (604209/1000000)⟩, ⟨249, true, (123869/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 68, [108, 13, 107, 15, 82], ⟨24, true, (9181/40000)⟩⟩, ⟨.polynomial 8, [109, 13, 108, 60, 83], ⟨28, true, (6619/50000)⟩⟩, ⟨.polynomial 70, [104, 21, 14, 29, 22], ⟨68, true, (37723/200000)⟩⟩, ⟨.polynomial 71, [12, 96, 47, 51, 71], ⟨235, true, (454759/1000000)⟩⟩, ⟨.polynomial 72, [48, 95, 104, 97, 79], ⟨138, true, (241749/1000000)⟩⟩, ⟨.polynomial 95, [4, 53, 18, 14, 88], ⟨245, true, (390837/1000000)⟩⟩, ⟨.polynomial 15, [105, 100, 104, 9, 82], ⟨147, true, (114471/500000)⟩⟩, ⟨.polynomial 16, [105, 8, 14, 101, 83], ⟨479, true, (110401/500000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (110401/500000)⟩, ⟨147, true, (114471/500000)⟩, ⟨245, true, (390837/1000000)⟩, ⟨138, true, (241749/1000000)⟩, ⟨235, true, (454759/1000000)⟩, ⟨68, true, (37723/200000)⟩, ⟨28, true, (6619/50000)⟩, ⟨24, true, (9181/40000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 17, [59, 55, 20, 94, 72], ⟨59, true, (230843/1000000)⟩⟩, ⟨.polynomial 18, [23, 95, 110, 102, 88], ⟨139, true, (171973/1000000)⟩⟩, ⟨.polynomial 75, [13, 96, 0, 98, 53], ⟨149, true, (135899/1000000)⟩⟩, ⟨.polynomial 76, [64, 103, 39, 105, 91], ⟨457, true, (70123/500000)⟩⟩, ⟨.polynomial 113, [40, 96, 23, 97, 73], ⟨78, true, (218759/1000000)⟩⟩, ⟨.polynomial 77, [11, 104, 25, 113, 84], ⟨38, true, (130757/1000000)⟩⟩, ⟨.polynomial 22, [114, 61, 18, 105, 85], ⟨389, true, (31933/125000)⟩⟩, ⟨.polynomial 23, [21, 99, 19, 100, 78], ⟨278, true, (198001/1000000)⟩⟩]
def state75 : List Endpoint := [⟨278, true, (198001/1000000)⟩, ⟨389, true, (31933/125000)⟩, ⟨38, true, (130757/1000000)⟩, ⟨78, true, (218759/1000000)⟩, ⟨457, true, (70123/500000)⟩, ⟨149, true, (135899/1000000)⟩, ⟨139, true, (171973/1000000)⟩, ⟨59, true, (230843/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 115, [117, 63, 26, 102, 93], ⟨189, true, (5683/31250)⟩⟩, ⟨.polynomial 107, [26, 119, 65, 122, 13, 120, 66], ⟨36, true, (35017/200000)⟩⟩, ⟨.polynomial 79, [1, 120, 65, 47, 104, 15, 82], ⟨69, true, (16379/125000)⟩⟩, ⟨.polynomial 108, [109, 26, 52, 28, 9, 73, 92], ⟨369, true, (164949/1000000)⟩⟩, ⟨.polynomial 27, [105, 27, 104, 14, 67, 118, 92], ⟨579, true, (258987/1000000)⟩⟩, ⟨.polynomial 80, [69, 45, 109, 39, 114, 119, 89], ⟨257, true, (157489/500000)⟩⟩, ⟨.polynomial 85, [130, 64, 18, 125, 129, 24, 104], ⟨246, true, (113929/500000)⟩⟩, ⟨.polynomial 33, [131, 11, 127, 121, 130, 117, 98], ⟨47, true, (141607/1000000)⟩⟩]
def state76 : List Endpoint := [⟨47, true, (141607/1000000)⟩, ⟨246, true, (113929/500000)⟩, ⟨257, true, (157489/500000)⟩, ⟨579, true, (258987/1000000)⟩, ⟨369, true, (164949/1000000)⟩, ⟨69, true, (16379/125000)⟩, ⟨36, true, (35017/200000)⟩, ⟨189, true, (5683/31250)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨47, true, (141607/1000000)⟩, ⟨246, true, (113929/500000)⟩, ⟨257, true, (157489/500000)⟩, ⟨579, true, (258987/1000000)⟩, ⟨369, true, (164949/1000000)⟩, ⟨69, true, (16379/125000)⟩, ⟨36, true, (35017/200000)⟩, ⟨189, true, (5683/31250)⟩, ⟨278, true, (198001/1000000)⟩, ⟨389, true, (31933/125000)⟩, ⟨38, true, (130757/1000000)⟩, ⟨78, true, (218759/1000000)⟩, ⟨457, true, (70123/500000)⟩, ⟨149, true, (135899/1000000)⟩, ⟨139, true, (171973/1000000)⟩, ⟨59, true, (230843/1000000)⟩, ⟨479, true, (110401/500000)⟩, ⟨147, true, (114471/500000)⟩, ⟨138, true, (241749/1000000)⟩, ⟨235, true, (454759/1000000)⟩, ⟨68, true, (37723/200000)⟩, ⟨28, true, (6619/50000)⟩, ⟨568, true, (110433/250000)⟩, ⟨346, true, (101307/250000)⟩, ⟨289, true, (594627/1000000)⟩, ⟨259, true, (48711/125000)⟩, ⟨239, true, (8983/20000)⟩, ⟨234, true, (198551/500000)⟩, ⟨79, true, (454929/1000000)⟩, ⟨58, true, (371481/500000)⟩, ⟨45, true, (233479/500000)⟩, ⟨257, false, (119769/250000)⟩, ⟨237, true, (105551/500000)⟩, ⟨57, false, (54001/100000)⟩, ⟨137, true, (269839/1000000)⟩, ⟨567, true, (7053/31250)⟩, ⟨67, true, (54909/500000)⟩, ⟨57, true, (216037/500000)⟩, ⟨16, true, (33931/250000)⟩, ⟨179, true, (27411/200000)⟩, ⟨689, false, (433689/1000000)⟩, ⟨356, false, (120579/250000)⟩, ⟨689, true, (263049/1000000)⟩, ⟨679, true, (214949/1000000)⟩, ⟨469, true, (74799/250000)⟩, ⟨236, true, (38433/200000)⟩, ⟨156, true, (25119/125000)⟩, ⟨278, false, (154891/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨359, false, (38596129267/62500000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 28, 29, 32, 33, 35, 36, 37, 41, 42, 44, 47, 50, 51, 52, 53, 56, 58, 59, 62, 63, 65, 70, 76, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 34, [77, 38, 29, 76, 10, 46, 68], ⟨168, true, (20911/125000)⟩⟩, ⟨.polynomial 99, [73, 21, 88, 23, 16, 0, 41], ⟨15, true, (112107/500000)⟩⟩, ⟨.polynomial 109, [21, 72, 27, 77, 28, 73, 49], ⟨359, true, (6068/15625)⟩⟩, ⟨.polynomial 37, [82, 73, 75, 78, 17, 74, 55], ⟨178, true, (5003/40000)⟩⟩, ⟨.polynomial 38, [94, 74, 81, 32, 14, 7, 68], ⟨379, true, (126023/500000)⟩⟩, ⟨.polynomial 41, [11, 43, 81], ⟨13, true, (403809/1000000)⟩⟩, ⟨.polynomial 42, [12, 11, 10], ⟨39, true, (235533/500000)⟩⟩, ⟨.polynomial 88, [96, 12, 51], ⟨49, true, (130807/250000)⟩⟩]
def state77 : List Endpoint := [⟨49, true, (130807/250000)⟩, ⟨39, true, (235533/500000)⟩, ⟨13, true, (403809/1000000)⟩, ⟨379, true, (126023/500000)⟩, ⟨178, true, (5003/40000)⟩, ⟨359, true, (6068/15625)⟩, ⟨15, true, (112107/500000)⟩, ⟨168, true, (20911/125000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 114, [45, 19, 79], ⟨58, true, (743833/1000000)⟩⟩, ⟨.polynomial 100, [45, 14, 52], ⟨79, true, (455799/1000000)⟩⟩, ⟨.polynomial 90, [30, 15, 52], ⟨89, true, (72837/125000)⟩⟩, ⟨.polynomial 91, [56, 92, 15], ⟨239, true, (225057/500000)⟩⟩, ⟨.polynomial 101, [96, 43, 60], ⟨245, false, (125001/200000)⟩⟩, ⟨.polynomial 110, [14, 94, 57], ⟨249, true, (310027/500000)⟩⟩, ⟨.polynomial 48, [16, 22, 85], ⟨258, true, (605979/1000000)⟩⟩, ⟨.polynomial 50, [95, 93, 27], ⟨345, true, (163123/500000)⟩⟩]
def state78 : List Endpoint := [⟨345, true, (163123/500000)⟩, ⟨258, true, (605979/1000000)⟩, ⟨249, true, (310027/500000)⟩, ⟨245, false, (125001/200000)⟩, ⟨239, true, (225057/500000)⟩, ⟨89, true, (72837/125000)⟩, ⟨79, true, (455799/1000000)⟩, ⟨58, true, (743833/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 102, [96, 50, 33], ⟨134, true, (591781/1000000)⟩⟩, ⟨.polynomial 51, [97, 12, 33], ⟨349, true, (70731/125000)⟩⟩, ⟨.polynomial 53, [89, 21, 88], ⟨589, true, (444987/1000000)⟩⟩, ⟨.polynomial 54, [46, 72], ⟨236, true, (24087/125000)⟩⟩, ⟨.polynomial 104, [17, 61], ⟨569, true, (102627/500000)⟩⟩, ⟨.polynomial 56, [48], ⟨123, true, (198551/500000)⟩⟩, ⟨.polynomial 57, [6], ⟨135, false, (336877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [90, 99, 61, 29, 53, 7, 97], ⟨456, true, (14057/50000)⟩⟩]
def state79 : List Endpoint := [⟨456, true, (14057/50000)⟩, ⟨135, false, (336877/500000)⟩, ⟨123, true, (198551/500000)⟩, ⟨569, true, (102627/500000)⟩, ⟨236, true, (24087/125000)⟩, ⟨589, true, (444987/1000000)⟩, ⟨349, true, (70731/125000)⟩, ⟨134, true, (591781/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [91, 100, 62, 30, 16, 6, 37], ⟨469, true, (301043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 101, 63, 31, 36, 100, 21], ⟨678, true, (30823/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 102, 64, 32, 16, 21, 65], ⟨679, true, (54059/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [94, 103, 65, 33, 16, 36, 34], ⟨689, true, (264569/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [61, 63, 64, 116, 19, 39], ⟨68, true, (94471/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [62, 64, 65, 117, 50, 14, 37], ⟨268, true, (239993/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [63, 65, 66, 118, 40, 107, 105], ⟨368, true, (29321/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [95, 53, 2, 119, 118, 103, 38], ⟨169, true, (102583/1000000)⟩⟩]
def state80 : List Endpoint := [⟨169, true, (102583/1000000)⟩, ⟨368, true, (29321/200000)⟩, ⟨268, true, (239993/1000000)⟩, ⟨68, true, (94471/500000)⟩, ⟨689, true, (264569/1000000)⟩, ⟨679, true, (54059/250000)⟩, ⟨678, true, (30823/250000)⟩, ⟨469, true, (301043/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨169, true, (102583/1000000)⟩, ⟨368, true, (29321/200000)⟩, ⟨268, true, (239993/1000000)⟩, ⟨68, true, (94471/500000)⟩, ⟨689, true, (264569/1000000)⟩, ⟨679, true, (54059/250000)⟩, ⟨678, true, (30823/250000)⟩, ⟨469, true, (301043/1000000)⟩, ⟨456, true, (14057/50000)⟩, ⟨135, false, (336877/500000)⟩, ⟨123, true, (198551/500000)⟩, ⟨569, true, (102627/500000)⟩, ⟨236, true, (24087/125000)⟩, ⟨589, true, (444987/1000000)⟩, ⟨349, true, (70731/125000)⟩, ⟨134, true, (591781/1000000)⟩, ⟨345, true, (163123/500000)⟩, ⟨258, true, (605979/1000000)⟩, ⟨249, true, (310027/500000)⟩, ⟨245, false, (125001/200000)⟩, ⟨239, true, (225057/500000)⟩, ⟨89, true, (72837/125000)⟩, ⟨58, true, (743833/1000000)⟩, ⟨39, true, (235533/500000)⟩, ⟨13, true, (403809/1000000)⟩, ⟨379, true, (126023/500000)⟩, ⟨15, true, (112107/500000)⟩, ⟨47, true, (141607/1000000)⟩, ⟨246, true, (113929/500000)⟩, ⟨257, true, (157489/500000)⟩, ⟨579, true, (258987/1000000)⟩, ⟨369, true, (164949/1000000)⟩, ⟨69, true, (16379/125000)⟩, ⟨36, true, (35017/200000)⟩, ⟨278, true, (198001/1000000)⟩, ⟨38, true, (130757/1000000)⟩, ⟨457, true, (70123/500000)⟩, ⟨139, true, (171973/1000000)⟩, ⟨59, true, (230843/1000000)⟩, ⟨138, true, (241749/1000000)⟩, ⟨235, true, (454759/1000000)⟩, ⟨568, true, (110433/250000)⟩, ⟨346, true, (101307/250000)⟩, ⟨289, true, (594627/1000000)⟩, ⟨259, true, (48711/125000)⟩, ⟨45, true, (233479/500000)⟩, ⟨237, true, (105551/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨259, false, (607437/1000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 46, 47, 50, 51, 54, 55, 56, 57, 62, 64, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [60, 77, 81, 46, 82, 15], ⟨147, true, (229/1000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [61, 78, 82, 47, 19, 15], ⟨479, true, (55341/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 33, 80, 14, 91, 26, 86], ⟨16, true, (16981/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [59, 74, 37, 84, 93, 48, 25], ⟨57, true, (433101/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [60, 75, 38, 85, 92, 90, 7], ⟨67, true, (27523/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [61, 76, 39, 86, 84, 13, 46], ⟨567, true, (226487/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,7, true⟩, [60, 17, 84, 85, 87, 42, 4], ⟨467, true, (59943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 43, 82, 84, 17, 89, 87], ⟨127, true, (90589/200000)⟩⟩]
def state81 : List Endpoint := [⟨127, true, (90589/200000)⟩, ⟨467, true, (59943/500000)⟩, ⟨567, true, (226487/1000000)⟩, ⟨67, true, (27523/250000)⟩, ⟨57, true, (433101/1000000)⟩, ⟨16, true, (16981/125000)⟩, ⟨479, true, (55341/250000)⟩, ⟨147, true, (229/1000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [58, 76, 6, 79, 23, 47, 45], ⟨137, true, (135379/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [59, 77, 7, 80, 51, 10, 40], ⟨367, true, (193303/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 78, 40, 79, 97, 45, 33], ⟨37, true, (66443/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [59, 79, 41, 80, 73, 49], ⟨57, false, (269651/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [60, 80, 42, 81, 34, 33], ⟨78, true, (219091/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [61, 81, 43, 82, 53, 96, 33], ⟨237, true, (21173/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,5, false⟩, [62, 82, 44, 83, 69, 58], ⟨257, false, (29917/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [63, 83, 45, 84, 32, 58], ⟨278, true, (198293/1000000)⟩⟩]
def state82 : List Endpoint := [⟨278, true, (198293/1000000)⟩, ⟨257, false, (29917/62500)⟩, ⟨237, true, (21173/100000)⟩, ⟨78, true, (219091/1000000)⟩, ⟨57, false, (269651/500000)⟩, ⟨37, true, (66443/250000)⟩, ⟨367, true, (193303/1000000)⟩, ⟨137, true, (135379/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 0, [5, 43, 93], ⟨34, true, (500379/1000000)⟩⟩, ⟨.polynomial 59, [50, 14, 90], ⟨13, true, (403933/1000000)⟩⟩, ⟨.polynomial 1, [104, 103, 26], ⟨45, true, (23357/50000)⟩⟩, ⟨.polynomial 112, [15, 6, 88], ⟨58, true, (93149/125000)⟩⟩, ⟨.polynomial 61, [15, 52, 25], ⟨79, true, (5717/12500)⟩⟩, ⟨.polynomial 62, [24, 53, 25], ⟨89, true, (584543/1000000)⟩⟩, ⟨.polynomial 3, [8, 103, 99], ⟨234, true, (39773/100000)⟩⟩, ⟨.polynomial 106, [51, 101, 30], ⟨249, true, (621901/1000000)⟩⟩]
def state83 : List Endpoint := [⟨249, true, (621901/1000000)⟩, ⟨234, true, (39773/100000)⟩, ⟨89, true, (584543/1000000)⟩, ⟨79, true, (5717/12500)⟩, ⟨58, true, (93149/125000)⟩, ⟨45, true, (23357/50000)⟩, ⟨13, true, (403933/1000000)⟩, ⟨34, true, (500379/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 111, [53, 8, 93], ⟨258, true, (606271/1000000)⟩⟩, ⟨.polynomial 65, [27, 103, 29], ⟨289, true, (298781/500000)⟩⟩, ⟨.polynomial 93, [103, 17, 25], ⟨134, true, (296379/500000)⟩⟩, ⟨.polynomial 66, [104, 17, 20], ⟨346, true, (406189/1000000)⟩⟩, ⟨.polynomial 67, [105, 53, 26], ⟨349, true, (56641/100000)⟩⟩, ⟨.polynomial 94, [23, 98, 35], ⟨568, true, (442779/1000000)⟩⟩, ⟨.polynomial 68, [121, 11, 120, 13, 96], ⟨24, true, (229829/1000000)⟩⟩, ⟨.polynomial 8, [122, 11, 121, 66, 97], ⟨28, true, (132817/1000000)⟩⟩]
def state84 : List Endpoint := [⟨28, true, (132817/1000000)⟩, ⟨24, true, (229829/1000000)⟩, ⟨568, true, (442779/1000000)⟩, ⟨349, true, (56641/100000)⟩, ⟨346, true, (406189/1000000)⟩, ⟨134, true, (296379/500000)⟩, ⟨289, true, (298781/500000)⟩, ⟨258, true, (606271/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨28, true, (132817/1000000)⟩, ⟨24, true, (229829/1000000)⟩, ⟨568, true, (442779/1000000)⟩, ⟨349, true, (56641/100000)⟩, ⟨346, true, (406189/1000000)⟩, ⟨134, true, (296379/500000)⟩, ⟨289, true, (298781/500000)⟩, ⟨258, true, (606271/1000000)⟩, ⟨249, true, (621901/1000000)⟩, ⟨234, true, (39773/100000)⟩, ⟨89, true, (584543/1000000)⟩, ⟨79, true, (5717/12500)⟩, ⟨58, true, (93149/125000)⟩, ⟨45, true, (23357/50000)⟩, ⟨13, true, (403933/1000000)⟩, ⟨257, false, (29917/62500)⟩, ⟨237, true, (21173/100000)⟩, ⟨78, true, (219091/1000000)⟩, ⟨57, false, (269651/500000)⟩, ⟨127, true, (90589/200000)⟩, ⟨567, true, (226487/1000000)⟩, ⟨67, true, (27523/250000)⟩, ⟨57, true, (433101/1000000)⟩, ⟨16, true, (16981/125000)⟩, ⟨169, true, (102583/1000000)⟩, ⟨689, true, (264569/1000000)⟩, ⟨469, true, (301043/1000000)⟩, ⟨456, true, (14057/50000)⟩, ⟨135, false, (336877/500000)⟩, ⟨123, true, (198551/500000)⟩, ⟨236, true, (24087/125000)⟩, ⟨589, true, (444987/1000000)⟩, ⟨345, true, (163123/500000)⟩, ⟨245, false, (125001/200000)⟩, ⟨15, true, (112107/500000)⟩, ⟨47, true, (141607/1000000)⟩, ⟨246, true, (113929/500000)⟩, ⟨457, false, (238929/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨235, false, (674593/1000000)⟩, ⟨234, false, (99644806623/200000000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨37, false, (19019170807/50000000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 24, 26, 27, 28, 29, 32, 36, 39, 40, 41, 42, 44, 45, 48, 51, 58, 59, 60, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 70, [74, 17, 12, 21, 18], ⟨68, true, (189903/1000000)⟩⟩, ⟨.polynomial 71, [10, 66, 30, 33, 43], ⟨235, true, (91173/200000)⟩⟩, ⟨.polynomial 95, [3, 34, 15, 11, 58], ⟨245, true, (24479/62500)⟩⟩, ⟨.polynomial 16, [73, 6, 11, 69, 52], ⟨479, true, (221813/1000000)⟩⟩, ⟨.polynomial 17, [38, 35, 16, 63, 43], ⟨59, true, (4681/20000)⟩⟩, ⟨.polynomial 18, [19, 64, 78, 70, 57], ⟨139, true, (43029/250000)⟩⟩, ⟨.polynomial 75, [11, 65, 0, 67, 34], ⟨149, true, (136197/1000000)⟩⟩, ⟨.polynomial 76, [42, 71, 29, 73, 60], ⟨457, true, (14051/100000)⟩⟩]
def state85 : List Endpoint := [⟨457, true, (14051/100000)⟩, ⟨149, true, (136197/1000000)⟩, ⟨139, true, (43029/250000)⟩, ⟨59, true, (4681/20000)⟩, ⟨479, true, (221813/1000000)⟩, ⟨245, true, (24479/62500)⟩, ⟨235, true, (91173/200000)⟩, ⟨68, true, (189903/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 77, [8, 71, 20, 80, 52], ⟨38, true, (131163/1000000)⟩⟩, ⟨.polynomial 116, [0, 40, 19, 72, 60], ⟨389, true, (4013/15625)⟩⟩, ⟨.polynomial 21, [22, 67, 20, 68, 48], ⟨78, true, (10981/50000)⟩⟩, ⟨.polynomial 23, [18, 68, 17, 69, 49], ⟨278, true, (99413/500000)⟩⟩, ⟨.polynomial 115, [85, 43, 22, 71, 62], ⟨189, true, (36561/200000)⟩⟩, ⟨.polynomial 107, [22, 87, 45, 90, 11, 88, 46], ⟨36, true, (87779/500000)⟩⟩, ⟨.polynomial 79, [1, 88, 45, 37, 73, 13, 53], ⟨69, true, (131663/1000000)⟩⟩, ⟨.polynomial 108, [77, 23, 39, 24, 9, 51, 61], ⟨369, true, (16553/100000)⟩⟩]
def state86 : List Endpoint := [⟨369, true, (16553/100000)⟩, ⟨69, true, (131663/1000000)⟩, ⟨36, true, (87779/500000)⟩, ⟨189, true, (36561/200000)⟩, ⟨278, true, (99413/500000)⟩, ⟨78, true, (10981/50000)⟩, ⟨389, true, (4013/15625)⟩, ⟨38, true, (131163/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 27, [74, 24, 73, 13, 47, 86, 61], ⟨579, true, (259843/1000000)⟩⟩, ⟨.polynomial 80, [49, 36, 78, 33, 82, 87, 59], ⟨257, true, (157813/500000)⟩⟩, ⟨.polynomial 85, [98, 45, 16, 93, 97, 22, 73], ⟨246, true, (45669/200000)⟩⟩, ⟨.polynomial 33, [99, 11, 95, 89, 98, 85, 67], ⟨47, true, (141643/1000000)⟩⟩, ⟨.polynomial 38, [96, 77, 83, 31, 11, 3, 71], ⟨379, true, (50617/200000)⟩⟩, ⟨.polynomial 41, [7, 44, 83], ⟨13, true, (202203/500000)⟩⟩, ⟨.polynomial 42, [8, 7, 6], ⟨39, true, (472751/1000000)⟩⟩, ⟨.polynomial 88, [98, 8, 49], ⟨49, true, (262853/500000)⟩⟩]
def state87 : List Endpoint := [⟨49, true, (262853/500000)⟩, ⟨39, true, (472751/1000000)⟩, ⟨13, true, (202203/500000)⟩, ⟨379, true, (50617/200000)⟩, ⟨47, true, (141643/1000000)⟩, ⟨246, true, (45669/200000)⟩, ⟨257, true, (157813/500000)⟩, ⟨579, true, (259843/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 114, [46, 13, 82], ⟨58, true, (745721/1000000)⟩⟩, ⟨.polynomial 90, [24, 10, 50], ⟨89, true, (117227/200000)⟩⟩, ⟨.polynomial 91, [56, 93, 10], ⟨239, true, (225613/500000)⟩⟩, ⟨.polynomial 101, [97, 42, 64], ⟨245, false, (624601/1000000)⟩⟩, ⟨.polynomial 48, [10, 16, 86], ⟨258, true, (151863/250000)⟩⟩, ⟨.polynomial 50, [95, 93, 21], ⟨345, true, (32651/100000)⟩⟩, ⟨.polynomial 51, [96, 9, 26], ⟨349, true, (283949/500000)⟩⟩, ⟨.polynomial 53, [89, 14, 88], ⟨589, true, (445843/1000000)⟩⟩]
def state88 : List Endpoint := [⟨589, true, (445843/1000000)⟩, ⟨349, true, (283949/500000)⟩, ⟨345, true, (32651/100000)⟩, ⟨258, true, (151863/250000)⟩, ⟨245, false, (624601/1000000)⟩, ⟨239, true, (225613/500000)⟩, ⟨89, true, (117227/200000)⟩, ⟨58, true, (745721/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨589, true, (445843/1000000)⟩, ⟨349, true, (283949/500000)⟩, ⟨345, true, (32651/100000)⟩, ⟨258, true, (151863/250000)⟩, ⟨245, false, (624601/1000000)⟩, ⟨239, true, (225613/500000)⟩, ⟨89, true, (117227/200000)⟩, ⟨58, true, (745721/1000000)⟩, ⟨49, true, (262853/500000)⟩, ⟨39, true, (472751/1000000)⟩, ⟨13, true, (202203/500000)⟩, ⟨47, true, (141643/1000000)⟩, ⟨246, true, (45669/200000)⟩, ⟨257, true, (157813/500000)⟩, ⟨579, true, (259843/1000000)⟩, ⟨369, true, (16553/100000)⟩, ⟨69, true, (131663/1000000)⟩, ⟨36, true, (87779/500000)⟩, ⟨189, true, (36561/200000)⟩, ⟨278, true, (99413/500000)⟩, ⟨78, true, (10981/50000)⟩, ⟨389, true, (4013/15625)⟩, ⟨38, true, (131163/1000000)⟩, ⟨457, true, (14051/100000)⟩, ⟨149, true, (136197/1000000)⟩, ⟨59, true, (4681/20000)⟩, ⟨235, true, (91173/200000)⟩, ⟨28, true, (132817/1000000)⟩, ⟨568, true, (442779/1000000)⟩, ⟨289, true, (298781/500000)⟩, ⟨234, true, (39773/100000)⟩, ⟨45, true, (23357/50000)⟩, ⟨57, false, (269651/500000)⟩, ⟨567, true, (226487/1000000)⟩, ⟨67, true, (27523/250000)⟩, ⟨16, true, (16981/125000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨346, false, (16455723471/31250000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨345, false, (84985769649/200000000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨239, false, (674593/1000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207165798159/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (5080241199/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (607927068247/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 32, 34, 38, 41, 45, 50, 52, 53, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 54, [30, 39], ⟨236, true, (193/1000)⟩⟩, ⟨.polynomial 56, [31], ⟨123, true, (39773/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 59, 37, 19, 33, 4, 58], ⟨456, true, (281257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 60, 38, 20, 11, 4, 27], ⟨469, true, (151103/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [53, 61, 39, 21, 10, 25, 22], ⟨689, true, (133019/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [37, 38, 39, 74, 12, 25], ⟨68, true, (95051/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [38, 39, 40, 75, 33, 9, 25], ⟨268, true, (24109/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [54, 35, 1, 76, 75, 61, 25], ⟨169, true, (51343/500000)⟩⟩]
def state89 : List Endpoint := [⟨169, true, (51343/500000)⟩, ⟨268, true, (24109/100000)⟩, ⟨68, true, (95051/500000)⟩, ⟨689, true, (133019/500000)⟩, ⟨469, true, (151103/500000)⟩, ⟨456, true, (281257/1000000)⟩, ⟨123, true, (39773/100000)⟩, ⟨236, true, (193/1000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 23, 70, 7, 81, 18, 76], ⟨16, true, (13593/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [52, 64, 28, 74, 83, 40, 16], ⟨57, true, (108451/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [53, 65, 29, 75, 82, 80, 4], ⟨67, true, (55149/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [54, 66, 30, 76, 74, 8, 39], ⟨567, true, (45403/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [53, 35, 71, 73, 10, 78, 76], ⟨127, true, (226649/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [49, 65, 27, 66, 84, 35, 22], ⟨37, true, (266323/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [50, 66, 28, 67, 61, 39], ⟨57, false, (134693/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [51, 67, 29, 68, 22, 21], ⟨78, true, (219971/1000000)⟩⟩]
def state90 : List Endpoint := [⟨78, true, (219971/1000000)⟩, ⟨57, false, (134693/250000)⟩, ⟨37, true, (266323/1000000)⟩, ⟨127, true, (226649/500000)⟩, ⟨567, true, (45403/200000)⟩, ⟨67, true, (55149/500000)⟩, ⟨57, true, (108451/250000)⟩, ⟨16, true, (13593/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [52, 68, 30, 69, 42, 83, 21], ⟨237, true, (3314/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,8, false⟩, [53, 69, 31, 70, 20, 46], ⟨278, true, (199021/1000000)⟩⟩, ⟨.polynomial 0, [4, 29, 79], ⟨34, true, (250483/500000)⟩⟩, ⟨.polynomial 59, [36, 10, 76], ⟨13, true, (50561/125000)⟩⟩, ⟨.polynomial 1, [90, 89, 17], ⟨45, true, (467257/1000000)⟩⟩, ⟨.polynomial 112, [11, 5, 74], ⟨58, true, (29871/40000)⟩⟩, ⟨.polynomial 62, [16, 38, 17], ⟨89, true, (587803/1000000)⟩⟩, ⟨.polynomial 3, [6, 88, 84], ⟨234, true, (24881/62500)⟩⟩]
def state91 : List Endpoint := [⟨234, true, (24881/62500)⟩, ⟨89, true, (587803/1000000)⟩, ⟨58, true, (29871/40000)⟩, ⟨45, true, (467257/1000000)⟩, ⟨13, true, (50561/125000)⟩, ⟨34, true, (250483/500000)⟩, ⟨278, true, (199021/1000000)⟩, ⟨237, true, (3314/15625)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨234, true, (24881/62500)⟩, ⟨89, true, (587803/1000000)⟩, ⟨58, true, (29871/40000)⟩, ⟨45, true, (467257/1000000)⟩, ⟨13, true, (50561/125000)⟩, ⟨34, true, (250483/500000)⟩, ⟨278, true, (199021/1000000)⟩, ⟨237, true, (3314/15625)⟩, ⟨78, true, (219971/1000000)⟩, ⟨57, false, (134693/250000)⟩, ⟨127, true, (226649/500000)⟩, ⟨567, true, (45403/200000)⟩, ⟨67, true, (55149/500000)⟩, ⟨57, true, (108451/250000)⟩, ⟨16, true, (13593/100000)⟩, ⟨169, true, (51343/500000)⟩, ⟨268, true, (24109/100000)⟩, ⟨689, true, (133019/500000)⟩, ⟨469, true, (151103/500000)⟩, ⟨123, true, (39773/100000)⟩, ⟨236, true, (193/1000)⟩, ⟨589, true, (445843/1000000)⟩, ⟨345, true, (32651/100000)⟩, ⟨245, false, (624601/1000000)⟩, ⟨246, true, (45669/200000)⟩, ⟨257, true, (157813/500000)⟩, ⟨38, true, (131163/1000000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨158, false, (2889551989/4000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨134, false, (388809543189/500000000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨124, false, (416404356357/500000000000)⟩, ⟨59, false, (65470167297/125000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨15, false, (654802863/1250000000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨34, false, (166453882467/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (212861080579/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (70693914839/125000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 28, 36, 37, 46, 60, 61, 62, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 94, 96, 98, 99] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 106, [24, 50, 18], ⟨249, true, (623551/1000000)⟩⟩, ⟨.polynomial 111, [26, 7, 42], ⟨258, true, (607647/1000000)⟩⟩, ⟨.polynomial 65, [18, 52, 19], ⟨289, true, (9377/15625)⟩⟩, ⟨.polynomial 68, [61, 6, 60, 8, 41], ⟨24, true, (7189/31250)⟩⟩, ⟨.polynomial 8, [62, 6, 61, 30, 42], ⟨28, true, (16643/125000)⟩⟩, ⟨.polynomial 70, [59, 13, 7, 17, 14], ⟨68, true, (3817/20000)⟩⟩, ⟨.polynomial 71, [6, 54, 25, 28, 36], ⟨235, true, (45653/100000)⟩⟩, ⟨.polynomial 95, [3, 29, 10, 7, 46], ⟨245, true, (392189/1000000)⟩⟩]
def state92 : List Endpoint := [⟨245, true, (392189/1000000)⟩, ⟨235, true, (45653/100000)⟩, ⟨68, true, (3817/20000)⟩, ⟨28, true, (16643/125000)⟩, ⟨24, true, (7189/31250)⟩, ⟨289, true, (9377/15625)⟩, ⟨258, true, (607647/1000000)⟩, ⟨249, true, (623551/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 18, [12, 50, 61, 56, 44], ⟨139, true, (34443/200000)⟩⟩, ⟨.polynomial 77, [4, 55, 11, 61, 40], ⟨38, true, (131457/1000000)⟩⟩, ⟨.polynomial 116, [0, 31, 11, 56, 45], ⟨389, true, (258169/1000000)⟩⟩, ⟨.polynomial 21, [13, 51, 12, 52, 38], ⟨78, true, (11021/50000)⟩⟩, ⟨.polynomial 23, [10, 52, 9, 53, 39], ⟨278, true, (199477/1000000)⟩⟩, ⟨.polynomial 115, [66, 34, 14, 55, 47], ⟨189, true, (11471/62500)⟩⟩, ⟨.polynomial 107, [14, 68, 36, 70, 7, 69, 37], ⟨36, true, (35173/200000)⟩⟩, ⟨.polynomial 79, [1, 69, 36, 29, 57, 9, 43], ⟨69, true, (132091/1000000)⟩⟩]
def state93 : List Endpoint := [⟨69, true, (132091/1000000)⟩, ⟨36, true, (35173/200000)⟩, ⟨189, true, (11471/62500)⟩, ⟨278, true, (199477/1000000)⟩, ⟨78, true, (11021/50000)⟩, ⟨389, true, (258169/1000000)⟩, ⟨38, true, (131457/1000000)⟩, ⟨139, true, (34443/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 108, [61, 15, 31, 16, 7, 40, 49], ⟨369, true, (10371/62500)⟩⟩, ⟨.polynomial 27, [58, 16, 57, 9, 38, 68, 49], ⟨579, true, (260383/1000000)⟩⟩, ⟨.polynomial 80, [40, 28, 62, 25, 66, 69, 48], ⟨257, true, (79007/250000)⟩⟩, ⟨.polynomial 114, [32, 7, 60], ⟨58, true, (93403/125000)⟩⟩, ⟨.polynomial 90, [14, 4, 37], ⟨89, true, (588979/1000000)⟩⟩, ⟨.polynomial 91, [41, 71, 4], ⟨239, true, (14123/31250)⟩⟩, ⟨.polynomial 48, [3, 9, 63], ⟨258, true, (121701/200000)⟩⟩, ⟨.polynomial 53, [64, 5, 63], ⟨589, true, (446383/1000000)⟩⟩]
def state94 : List Endpoint := [⟨589, true, (446383/1000000)⟩, ⟨258, true, (121701/200000)⟩, ⟨239, true, (14123/31250)⟩, ⟨89, true, (588979/1000000)⟩, ⟨58, true, (93403/125000)⟩, ⟨257, true, (79007/250000)⟩, ⟨579, true, (260383/1000000)⟩, ⟨369, true, (10371/62500)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨589, true, (446383/1000000)⟩, ⟨258, true, (121701/200000)⟩, ⟨239, true, (14123/31250)⟩, ⟨89, true, (588979/1000000)⟩, ⟨58, true, (93403/125000)⟩, ⟨579, true, (260383/1000000)⟩, ⟨69, true, (132091/1000000)⟩, ⟨36, true, (35173/200000)⟩, ⟨189, true, (11471/62500)⟩, ⟨278, true, (199477/1000000)⟩, ⟨78, true, (11021/50000)⟩, ⟨389, true, (258169/1000000)⟩, ⟨38, true, (131457/1000000)⟩, ⟨235, true, (45653/100000)⟩, ⟨28, true, (16643/125000)⟩, ⟨45, true, (467257/1000000)⟩, ⟨57, false, (134693/250000)⟩, ⟨567, true, (45403/200000)⟩, ⟨67, true, (55149/500000)⟩, ⟨16, true, (13593/100000)⟩, ⟨589, false, (140771450929/250000000000)⟩, ⟨489, false, (551579870711/1000000000000)⟩, ⟨258, false, (101360896029/125000000000)⟩, ⟨248, false, (261013456123/500000000000)⟩, ⟨58, false, (107781/125000)⟩, ⟨13, false, (3571716863/6250000000)⟩, ⟨35, false, (24889378959/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 17, 19, 27, 33, 35, 36, 38, 51, 53, 55, 56, 59, 61, 62, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [25, 31, 19, 7, 3, 11, 8], ⟨689, true, (66817/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [17, 18, 19, 39, 5, 11], ⟨68, true, (9551/50000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [18, 19, 20, 40, 16, 3, 11], ⟨268, true, (24191/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [26, 33, 12, 39, 43, 18, 7], ⟨57, true, (434351/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [24, 31, 9, 32, 8, 7], ⟨78, true, (220689/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [25, 32, 10, 33, 18, 42, 7], ⟨237, true, (212323/1000000)⟩⟩, ⟨.polynomial 112, [2, 1, 34], ⟨58, true, (18701/25000)⟩⟩, ⟨.polynomial 62, [5, 13, 6], ⟨89, true, (590379/1000000)⟩⟩]
def state95 : List Endpoint := [⟨89, true, (590379/1000000)⟩, ⟨58, true, (18701/25000)⟩, ⟨237, true, (212323/1000000)⟩, ⟨78, true, (220689/1000000)⟩, ⟨57, true, (434351/1000000)⟩, ⟨268, true, (24191/100000)⟩, ⟨68, true, (9551/50000)⟩, ⟨689, true, (66817/250000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 3, [2, 44, 42], ⟨234, true, (398323/1000000)⟩⟩, ⟨.polynomial 65, [6, 44, 8], ⟨289, true, (301089/500000)⟩⟩, ⟨.polynomial 8, [51, 3, 50, 22, 36], ⟨28, true, (26679/200000)⟩⟩, ⟨.polynomial 77, [0, 43, 4, 48, 33], ⟨38, true, (131689/1000000)⟩⟩, ⟨.polynomial 116, [0, 12, 4, 44, 36], ⟨389, true, (51841/200000)⟩⟩, ⟨.polynomial 39, [4, 40, 47, 3, 49, 0, 34], ⟨237, true, (106197/500000)⟩⟩, ⟨.polynomial 45, [0, 50, 48], ⟨234, true, (199197/500000)⟩⟩]
def state96 : List Endpoint := [⟨234, true, (199197/500000)⟩, ⟨237, true, (106197/500000)⟩, ⟨389, true, (51841/200000)⟩, ⟨38, true, (131689/1000000)⟩, ⟨28, true, (26679/200000)⟩, ⟨289, true, (301089/500000)⟩, ⟨234, true, (398323/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [((3252412547/4411625000),[]), (-1,[6]), (-1,[7])]
def factor3 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor4 : Polynomial := [(1,[4]),(-1,[3])]
def factor5 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-199197/500000),[])]
def factor9 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[0]), ((-17219/125000),[])]
def factor17 : Polynomial := [(1,[1]), ((-65559/500000),[])]
def factor18 : Polynomial := [(1,[3]), ((-552127/1000000),[])]
def factor19 : Polynomial := [(-1,[4]), ((147711/200000),[])]
def factor20 : Polynomial := [(-1,[6]), ((98819/250000),[])]
def factor21 : Polynomial := [(-1,[9]), ((470843/1000000),[])]
def factor22 : Polynomial := [(1,[11]), ((-17219/125000),[])]
def factor23 : Polynomial := [(1,[12]), ((-65559/500000),[])]
def factor24 : Polynomial := [(1,[2]), ((-319943/500000),[])]
def factor25 : Polynomial := [(-1,[3]), ((147711/200000),[])]
def factor26 : Polynomial := [(-1,[2]), ((805711/1000000),[])]
def factor27 : Polynomial := [(1,[6]), ((-223587/1000000),[])]
def factor28 : Polynomial := [(-1,[8]), ((12633/15625),[])]
def factor29 : Polynomial := [(-1,[5]), ((105879/125000),[])]
def factor30 : Polynomial := [(1,[4]), ((-552127/1000000),[])]
def factor31 : Polynomial := [(1,[13]), ((-212397/250000),[])]
def factor32 : Polynomial := [(1,[5]), ((-336351/500000),[])]
def factor33 : Polynomial := [(-1,[10]), (1,[])]
def factor34 : Polynomial := [(1,[9]), ((-66541/200000),[])]
def factor35 : Polynomial := [(-1,[13]), (1,[])]
def factor36 : Polynomial := [(-1,[12]), ((125907/400000),[])]
def factor37 : Polynomial := [(-1,[11]), ((289831/1000000),[])]
def factor38 : Polynomial := [(1,[7]), ((-63977/200000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38], [(12,[16, 17]), (53,[17, 18]), (31,[16, 19]), (1,[16, 20]), (42,[17, 21]), (3,[17, 22]), (12,[16, 23]), (100,[24, 25]), (24,[26, 21]), (3,[26, 22]), (1,[18, 27]), (47,[25, 28]), (9,[19, 29]), (64,[30, 22]), (9,[19, 31]), (7,[32, 27]), (21,[29, 23]), (28,[28, 22]), (28,[21, 33]), (36,[28, 31]), (36,[34, 23]), (36,[33, 35]), (35,[22, 36]), (1,[37, 23]), (3,[0]), (12,[1]), (20,[2, 25]), (7,[3, 26]), (11,[4]), (20,[4, 38]), (12,[5]), (20,[6]), (20,[7]), (11,[8]), (42,[9]), (89,[10]), (64,[11]), (7,[12]), (9,[13]), (64,[14]), (36,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hh : h ≤ ((105879/125000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((105879/125000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨25, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (199197/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((199197/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (17219/125000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (65559/500000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (552127/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (147711/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (98819/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (470843/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (17219/125000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (65559/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (319943/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (147711/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (805711/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (223587/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (12633/15625) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (105879/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (552127/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (212397/250000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (336351/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (66541/200000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (125907/400000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (289831/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (63977/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  exact weighted_false p hbox hs hstate96


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(125907/400000),true⟩)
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
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmpmml
