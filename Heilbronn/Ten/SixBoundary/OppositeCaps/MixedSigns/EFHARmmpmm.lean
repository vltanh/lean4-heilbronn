module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHABoundsR

/-! The scalar contradiction of the HA/EF route Rmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmpmm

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

open MixedSigns.EF_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,0,7) true, Bracket.fact (9,2,7) true, Bracket.fact (0,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (5,6,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,7,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-175250553007/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1259093588947/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-24300434239731/690250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((24777170417303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5148990955479/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb23 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (5,6,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: tb15
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 5, .hull 6, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf23 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb24 := (Bracket.fact (0,5,7) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb25 := (Bracket.fact (9,2,7) true) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  have hf25 : SFact.Holds W (Bracket.fact (9,0,7) true) := by
    apply Bracket.fact_intro (9,0,7) true
    change 0 < sarea (W 9) (W 0) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,0,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,0,7) false) :: tb25
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,0,7) false hp,ht25⟩
    have hl := p.domain.triangle_checked (t := (0,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
          [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb26 := (Bracket.fact (9,0,7) true) :: tb25
  have ht26 : AllHold (SFact.Holds W) tb26 :=
    List.forall_mem_cons.mpr ⟨hf25,ht25⟩
  exact ht26

def seeds : List Endpoint := [⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (175250553007/1000000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (380453649991/552200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((380453649991/552200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (12481837343/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((12481837343/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((371374867742899/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (5604117/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((5604117/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (41418991531/189818750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-41418991531/189818750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (175250553007/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-175250553007/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,9) 6
def clause : Clause := [[(1,[19]), (-1,[16]), (-1,[169]), (-1,[69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (1,[179, 45]), (-1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(-1,[125, 69]), (-1,[159, 26]), (1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (-1,[136, 29]), (-1,[126, 39]), (1,[236, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (-1,[168, 29]), (1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 6 9
def clause : Clause := [[(1,[36, 129]), (-1,[369, 12]), (-1,[69, 123]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (-1,[127, 349]), (1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (-1,[79, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(1,[367, 149]), (-1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 0 2 5 1
def clause : Clause := [[(-1,[25, 169]), (-1,[125, 69]), (1,[15, 269]), (-1,[12, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,2,3,6,9⟩
def clause : Clause := [[(1,[123, 169]), (-1,[126, 139]), (-1,[129, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(1,[46, 129]), (-1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(1,[68, 129]), (-1,[689, 12]), (-1,[89, 126]), (-1,[69, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 8 0 3 1 9
def clause : Clause := [[(-1,[13, 789]), (1,[139, 78]), (-1,[19, 378]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (-1,[56]), (1,[26]), (1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(-1,[16]), (-1,[69]), (1,[19]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,3,1,8)
def clause : Clause := [[(-1,[123]), (1,[128]), (1,[238]), (-1,[138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C97

namespace C98
def terms : SignedPoly := earSupportTerms (3,0,1,7,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,2,1,9⟩
def clause : Clause := [[(-1,[25, 159]), (-1,[15, 259]), (1,[59, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(1,[67, 129]), (-1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(1,[139, 789]), (-1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [[(-1,[136, 189]), (-1,[138, 169]), (1,[139, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(1,[123, 167]), (-1,[126, 137]), (-1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨2,0,5,1,6⟩
def clause : Clause := [[(-1,[25, 126]), (-1,[12, 256]), (1,[26, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(1,[26]), (-1,[69]), (-1,[29]), (1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.1
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C97.terms (by
      have h := p.upper_area.2
      norm_num [C97.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 0 1 7 4 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,7) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 72, 48], ⟨39, true, (289/800)⟩⟩, ⟨.polynomial 1, [18, 77, 74], ⟨169, false, (247407/1000000)⟩⟩, ⟨.polynomial 2, [6, 50, 31], ⟨137, false, (63/125)⟩⟩, ⟨.polynomial 3, [6, 49, 46], ⟨157, false, (372179/1000000)⟩⟩, ⟨.polynomial 4, [94, 78, 93, 81, 23], ⟨29, true, (131047/1000000)⟩⟩, ⟨.polynomial 5, [75, 59, 74, 60, 10], ⟨234, true, (48577/500000)⟩⟩, ⟨.polynomial 5, [76, 60, 75, 61, 22], ⟨138, true, (101571/1000000)⟩⟩, ⟨.polynomial 6, [93, 52, 88, 61, 14], ⟨48, true, (1736/15625)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (1736/15625)⟩, ⟨138, true, (101571/1000000)⟩, ⟨234, true, (48577/500000)⟩, ⟨29, true, (131047/1000000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨137, false, (63/125)⟩, ⟨169, false, (247407/1000000)⟩, ⟨39, true, (289/800)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 53, 62, 55, 15], ⟨148, true, (14253/100000)⟩⟩, ⟨.polynomial 8, [89, 72, 88, 74, 34], ⟨157, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [66, 48, 62, 54, 13], ⟨359, true, (108827/1000000)⟩⟩, ⟨.polynomial 10, [100, 49, 85, 76, 19], ⟨15, true, (351427/1000000)⟩⟩, ⟨.polynomial 10, [101, 50, 86, 77, 31], ⟨129, true, (153241/500000)⟩⟩, ⟨.polynomial 11, [97, 56, 88, 68, 10], ⟨14, true, (296061/1000000)⟩⟩, ⟨.polynomial 11, [98, 57, 89, 69, 34], ⟨137, true, (198163/1000000)⟩⟩, ⟨.polynomial 12, [82, 65, 76, 70, 29], ⟨146, true, (130489/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (130489/1000000)⟩, ⟨137, true, (198163/1000000)⟩, ⟨14, true, (296061/1000000)⟩, ⟨129, true, (153241/500000)⟩, ⟨15, true, (351427/1000000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨157, true, (131143/1000000)⟩, ⟨148, true, (14253/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [81, 66, 77, 68, 30], ⟨156, true, (172429/1000000)⟩⟩, ⟨.polynomial 14, [93, 44, 90, 48, 15], ⟨68, true, (69917/500000)⟩⟩, ⟨.polynomial 15, [97, 78, 93, 81, 14], ⟨27, true, (17429/125000)⟩⟩, ⟨.polynomial 16, [14, 57, 93, 81, 27], ⟨59, true, (39103/250000)⟩⟩, ⟨.polynomial 17, [63, 98, 60, 8, 11, 99, 41], ⟨178, true, (104181/1000000)⟩⟩, ⟨.polynomial 18, [64, 1, 60, 9, 63, 100, 42], ⟨179, true, (26513/250000)⟩⟩, ⟨.polynomial 19, [87, 95, 60, 110, 84, 98, 30], ⟨56, true, (172239/1000000)⟩⟩, ⟨.polynomial 20, [61, 4, 10, 102, 85, 98, 33], ⟨79, true, (2843/20000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (2843/20000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨179, true, (26513/250000)⟩, ⟨178, true, (104181/1000000)⟩, ⟨59, true, (39103/250000)⟩, ⟨27, true, (17429/125000)⟩, ⟨68, true, (69917/500000)⟩, ⟨156, true, (172429/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [94, 97, 74, 19, 85, 23, 41], ⟨236, true, (2586/15625)⟩⟩, ⟨.polynomial 22, [86, 96, 56, 20, 84, 98, 42], ⟨268, true, (29571/200000)⟩⟩, ⟨.polynomial 23, [75, 115, 99, 96, 25, 87, 34], ⟨36, true, (9283/62500)⟩⟩, ⟨.polynomial 24, [13, 75, 70, 26, 102, 80, 31], ⟨47, true, (176823/1000000)⟩⟩, ⟨.polynomial 25, [95, 76, 71, 96, 88, 81, 32], ⟨247, true, (95549/500000)⟩⟩, ⟨.polynomial 26, [76, 77, 19, 82, 72, 18, 33], ⟨457, true, (5859/62500)⟩⟩, ⟨.polynomial 27, [120, 73, 93, 16, 109, 97, 33], ⟨27, true, (17649/100000)⟩⟩, ⟨.polynomial 28, [79, 17, 7, 86, 30, 74, 32], ⟨37, true, (120143/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (120143/500000)⟩, ⟨27, true, (17649/100000)⟩, ⟨457, true, (5859/62500)⟩, ⟨247, true, (95549/500000)⟩, ⟨47, true, (176823/1000000)⟩, ⟨36, true, (9283/62500)⟩, ⟨268, true, (29571/200000)⟩, ⟨236, true, (2586/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [58, 18, 103, 75, 8, 23, 33], ⟨78, true, (14297/100000)⟩⟩, ⟨.polynomial 30, [81, 100, 91, 88, 101, 76, 34], ⟨237, true, (217281/1000000)⟩⟩, ⟨.polynomial 31, [98, 77, 71, 101, 97, 18, 37], ⟨267, true, (18613/125000)⟩⟩, ⟨.polynomial 32, [61, 102, 92, 78, 93, 26, 36], ⟨278, true, (40829/250000)⟩⟩, ⟨.polynomial 33, [70, 91, 84, 83, 25, 79, 37], ⟨357, true, (149593/1000000)⟩⟩, ⟨.polynomial 34, [65, 92, 85, 21, 86, 80, 38], ⟨367, true, (153499/1000000)⟩⟩, ⟨.polynomial 35, [64, 22, 65, 81, 66, 29, 39], ⟨678, true, (49767/500000)⟩⟩, ⟨.polynomial 36, [129, 69, 104, 112, 128, 75, 58], ⟨269, true, (150211/1000000)⟩⟩]
def state4 : List Endpoint := [⟨269, true, (150211/1000000)⟩, ⟨678, true, (49767/500000)⟩, ⟨367, true, (153499/1000000)⟩, ⟨357, true, (149593/1000000)⟩, ⟨278, true, (40829/250000)⟩, ⟨267, true, (18613/125000)⟩, ⟨237, true, (217281/1000000)⟩, ⟨78, true, (14297/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨269, true, (150211/1000000)⟩, ⟨678, true, (49767/500000)⟩, ⟨367, true, (153499/1000000)⟩, ⟨357, true, (149593/1000000)⟩, ⟨278, true, (40829/250000)⟩, ⟨267, true, (18613/125000)⟩, ⟨237, true, (217281/1000000)⟩, ⟨78, true, (14297/100000)⟩, ⟨37, true, (120143/500000)⟩, ⟨27, true, (17649/100000)⟩, ⟨457, true, (5859/62500)⟩, ⟨247, true, (95549/500000)⟩, ⟨47, true, (176823/1000000)⟩, ⟨36, true, (9283/62500)⟩, ⟨268, true, (29571/200000)⟩, ⟨236, true, (2586/15625)⟩, ⟨79, true, (2843/20000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨179, true, (26513/250000)⟩, ⟨178, true, (104181/1000000)⟩, ⟨59, true, (39103/250000)⟩, ⟨68, true, (69917/500000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨137, true, (198163/1000000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨157, true, (131143/1000000)⟩, ⟨148, true, (14253/100000)⟩, ⟨48, true, (1736/15625)⟩, ⟨138, true, (101571/1000000)⟩, ⟨234, true, (48577/500000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 29, 30, 31, 32, 33, 34, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 83, 84, 85, 88, 90, 91, 92, 93, 94, 95, 96, 98, 101, 102, 103, 105, 106, 109, 113, 114, 115, 116, 119, 122, 125, 126, 127, 128, 129, 131] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [9, 88, 80], ⟨25, true, (36249/100000)⟩⟩, ⟨.polynomial 38, [9, 17, 70], ⟨39, true, (118859/250000)⟩⟩, ⟨.polynomial 39, [14, 90, 12], ⟨45, true, (363567/1000000)⟩⟩, ⟨.polynomial 40, [20, 90, 25], ⟨15, true, (109417/250000)⟩⟩, ⟨.polynomial 41, [91, 25, 61], ⟨18, true, (162917/500000)⟩⟩, ⟨.polynomial 42, [12, 21, 59], ⟨89, true, (9453/25000)⟩⟩, ⟨.polynomial 43, [21, 84, 76], ⟨123, true, (21969/62500)⟩⟩, ⟨.polynomial 44, [13, 84, 76], ⟨239, true, (403281/1000000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (403281/1000000)⟩, ⟨123, true, (21969/62500)⟩, ⟨89, true, (9453/25000)⟩, ⟨18, true, (162917/500000)⟩, ⟨15, true, (109417/250000)⟩, ⟨45, true, (363567/1000000)⟩, ⟨39, true, (118859/250000)⟩, ⟨25, true, (36249/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [47, 86, 30], ⟨256, false, (573901/1000000)⟩⟩, ⟨.polynomial 46, [87, 14, 67], ⟨127, true, (41863/125000)⟩⟩, ⟨.polynomial 47, [88, 24, 67], ⟨128, true, (66771/200000)⟩⟩, ⟨.polynomial 48, [89, 11, 67], ⟨129, true, (336211/1000000)⟩⟩, ⟨.polynomial 49, [16, 89, 66], ⟨289, true, (87329/250000)⟩⟩, ⟨.polynomial 50, [16, 15, 75], ⟨356, true, (99023/250000)⟩⟩, ⟨.polynomial 51, [37, 83, 32], ⟨139, true, (79443/200000)⟩⟩, ⟨.polynomial 52, [25, 81, 40], ⟨145, true, (317887/1000000)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (317887/1000000)⟩, ⟨139, true, (79443/200000)⟩, ⟨356, true, (99023/250000)⟩, ⟨289, true, (87329/250000)⟩, ⟨129, true, (336211/1000000)⟩, ⟨128, true, (66771/200000)⟩, ⟨127, true, (41863/125000)⟩, ⟨256, false, (573901/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [41, 77, 35], ⟨158, true, (82081/250000)⟩⟩, ⟨.polynomial 54, [18, 72, 71], ⟨689, true, (142767/500000)⟩⟩, ⟨.polynomial 55, [104, 64], ⟨79, true, (80399/500000)⟩⟩, ⟨.polynomial 56, [15], ⟨13, true, (109417/250000)⟩⟩, ⟨.polynomial 57, [4], ⟨134, false, (682113/1000000)⟩⟩, ⟨.polynomial 58, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 59, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 60, [], ⟨12, false, (249/1000)⟩⟩]
def state7 : List Endpoint := [⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (682113/1000000)⟩, ⟨13, true, (109417/250000)⟩, ⟨79, true, (80399/500000)⟩, ⟨689, true, (142767/500000)⟩, ⟨158, true, (82081/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [77, 104, 112, 33, 115, 53, 100], ⟨347, true, (4029/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [78, 105, 113, 34, 21, 106], ⟨157, true, (152529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 29, 114, 34, 111, 11, 89], ⟨179, true, (157023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [78, 97, 114, 40, 5, 3], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [79, 98, 115, 41, 48, 52, 91], ⟨569, true, (20833/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,9, true⟩, [80, 99, 116, 42, 114, 14], ⟨169, true, (47643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [80, 99, 11, 38, 124, 73, 67], ⟨127, false, (69049/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [81, 100, 12, 39, 28, 107, 98], ⟨457, true, (128823/1000000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (128823/1000000)⟩, ⟨127, false, (69049/125000)⟩, ⟨169, true, (47643/500000)⟩, ⟨569, true, (20833/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (157023/1000000)⟩, ⟨157, true, (152529/1000000)⟩, ⟨347, true, (4029/31250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,9, true⟩, [81, 0, 120, 44, 116, 97, 3], ⟨679, true, (12093/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [79, 3, 117, 120, 13, 31], ⟨36, true, (195933/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [80, 4, 118, 121, 129, 27, 26], ⟨236, true, (215049/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [81, 5, 119, 122, 34, 116, 114], ⟨256, true, (77281/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [82, 6, 120, 123, 45, 26, 113], ⟨267, true, (163263/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [83, 7, 121, 124, 129, 26, 24], ⟨268, true, (99841/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 3,4, false⟩, [84, 8, 122, 125, 129, 113, 111], ⟨346, true, (35051/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [85, 9, 123, 126, 127, 13, 99], ⟨567, true, (105773/1000000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (105773/1000000)⟩, ⟨346, true, (35051/125000)⟩, ⟨268, true, (99841/500000)⟩, ⟨267, true, (163263/1000000)⟩, ⟨256, true, (77281/200000)⟩, ⟨236, true, (215049/1000000)⟩, ⟨36, true, (195933/1000000)⟩, ⟨679, true, (12093/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨567, true, (105773/1000000)⟩, ⟨346, true, (35051/125000)⟩, ⟨268, true, (99841/500000)⟩, ⟨267, true, (163263/1000000)⟩, ⟨256, true, (77281/200000)⟩, ⟨236, true, (215049/1000000)⟩, ⟨36, true, (195933/1000000)⟩, ⟨679, true, (12093/100000)⟩, ⟨127, false, (69049/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (157023/1000000)⟩, ⟨157, true, (152529/1000000)⟩, ⟨347, true, (4029/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (682113/1000000)⟩, ⟨13, true, (109417/250000)⟩, ⟨79, true, (80399/500000)⟩, ⟨689, true, (142767/500000)⟩, ⟨158, true, (82081/250000)⟩, ⟨145, true, (317887/1000000)⟩, ⟨139, true, (79443/200000)⟩, ⟨356, true, (99023/250000)⟩, ⟨289, true, (87329/250000)⟩, ⟨129, true, (336211/1000000)⟩, ⟨128, true, (66771/200000)⟩, ⟨127, true, (41863/125000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨239, true, (403281/1000000)⟩, ⟨89, true, (9453/25000)⟩, ⟨18, true, (162917/500000)⟩, ⟨15, true, (109417/250000)⟩, ⟨25, true, (36249/100000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨357, true, (149593/1000000)⟩, ⟨237, true, (217281/1000000)⟩, ⟨247, true, (95549/500000)⟩, ⟨47, true, (176823/1000000)⟩, ⟨59, true, (39103/250000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨137, true, (198163/1000000)⟩, ⟨148, true, (14253/100000)⟩, ⟨48, true, (1736/15625)⟩, ⟨138, true, (101571/1000000)⟩, ⟨234, true, (48577/500000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 39, 40, 43, 46, 51, 52, 60, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 97, 98, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [59, 79, 87, 5, 45, 56], ⟨246, false, (615789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [60, 80, 88, 6, 62, 17], ⟨346, false, (582879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [61, 81, 89, 7, 39, 14, 77], ⟨467, true, (22377/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [62, 82, 90, 8, 28, 25], ⟨169, true, (25837/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,6, true⟩, [62, 82, 90, 40, 104, 10, 97], ⟨67, true, (105713/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [60, 45, 92, 9, 97, 85, 49], ⟨368, true, (19389/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [61, 46, 93, 10, 97, 83, 48], ⟨468, true, (57901/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 18, 34, 96, 52, 92, 91], ⟨347, true, (72929/500000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (72929/500000)⟩, ⟨468, true, (57901/500000)⟩, ⟨368, true, (19389/200000)⟩, ⟨67, true, (105713/1000000)⟩, ⟨169, true, (25837/250000)⟩, ⟨467, true, (22377/200000)⟩, ⟨346, false, (582879/1000000)⟩, ⟨246, false, (615789/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 5,1, false⟩, [36, 8, 11, 97, 98, 48], ⟨157, true, (155849/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [17, 79, 12, 96, 97, 82, 81], ⟨569, true, (62157/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 1, 51, 45, 93, 87, 52], ⟨478, true, (101453/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [61, 21, 89, 52, 96, 32, 87], ⟨457, true, (130253/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [62, 22, 90, 53, 92, 32, 83], ⟨578, true, (124717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 4, 88, 1, 111, 110, 30], ⟨37, true, (2881/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [63, 5, 89, 2, 98, 95], ⟨137, true, (21161/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [64, 6, 90, 3, 16, 38, 94], ⟨367, true, (7833/40000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (7833/40000)⟩, ⟨137, true, (21161/100000)⟩, ⟨37, true, (2881/8000)⟩, ⟨578, true, (124717/1000000)⟩, ⟨457, true, (130253/1000000)⟩, ⟨478, true, (101453/1000000)⟩, ⟨569, true, (62157/500000)⟩, ⟨157, true, (155849/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [65, 7, 91, 4, 99, 96, 60], ⟨378, true, (19/200)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [65, 17, 14, 5, 74, 16], ⟨247, false, (107277/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 28, 92, 93, 61, 49, 48], ⟨78, true, (197967/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [66, 29, 93, 94, 110, 45, 43], ⟨278, true, (45661/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [67, 30, 94, 95, 13, 89, 39], ⟨678, true, (134657/1000000)⟩⟩, ⟨.polynomial 61, [21, 91], ⟨125, true, (705623/1000000)⟩⟩, ⟨.polynomial 62, [8, 117, 57], ⟨35, true, (301359/500000)⟩⟩, ⟨.polynomial 0, [9, 41, 101], ⟨39, true, (613923/1000000)⟩⟩]
def state12 : List Endpoint := [⟨39, true, (613923/1000000)⟩, ⟨35, true, (301359/500000)⟩, ⟨125, true, (705623/1000000)⟩, ⟨678, true, (134657/1000000)⟩, ⟨278, true, (45661/250000)⟩, ⟨78, true, (197967/1000000)⟩, ⟨247, false, (107277/200000)⟩, ⟨378, true, (19/200)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨39, true, (613923/1000000)⟩, ⟨35, true, (301359/500000)⟩, ⟨125, true, (705623/1000000)⟩, ⟨678, true, (134657/1000000)⟩, ⟨278, true, (45661/250000)⟩, ⟨78, true, (197967/1000000)⟩, ⟨247, false, (107277/200000)⟩, ⟨378, true, (19/200)⟩, ⟨367, true, (7833/40000)⟩, ⟨137, true, (21161/100000)⟩, ⟨37, true, (2881/8000)⟩, ⟨578, true, (124717/1000000)⟩, ⟨457, true, (130253/1000000)⟩, ⟨478, true, (101453/1000000)⟩, ⟨569, true, (62157/500000)⟩, ⟨157, true, (155849/1000000)⟩, ⟨347, true, (72929/500000)⟩, ⟨368, true, (19389/200000)⟩, ⟨67, true, (105713/1000000)⟩, ⟨169, true, (25837/250000)⟩, ⟨467, true, (22377/200000)⟩, ⟨346, false, (582879/1000000)⟩, ⟨567, true, (105773/1000000)⟩, ⟨268, true, (99841/500000)⟩, ⟨267, true, (163263/1000000)⟩, ⟨256, true, (77281/200000)⟩, ⟨236, true, (215049/1000000)⟩, ⟨679, true, (12093/100000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (157023/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (682113/1000000)⟩, ⟨13, true, (109417/250000)⟩, ⟨79, true, (80399/500000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨239, true, (403281/1000000)⟩, ⟨15, true, (109417/250000)⟩, ⟨25, true, (36249/100000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨47, true, (176823/1000000)⟩, ⟨59, true, (39103/250000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 31, 33, 34, 37, 38, 39, 40, 41, 42, 52, 53, 56, 57, 58, 62, 63, 70, 71, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [41, 87, 12], ⟨45, true, (100019/250000)⟩⟩, ⟨.polynomial 64, [42, 36, 69], ⟨49, true, (430621/1000000)⟩⟩, ⟨.polynomial 65, [89, 7, 13], ⟨58, true, (103921/250000)⟩⟩, ⟨.polynomial 66, [89, 21, 67], ⟨17, true, (291713/1000000)⟩⟩, ⟨.polynomial 1, [90, 89, 23], ⟨19, true, (72337/250000)⟩⟩, ⟨.polynomial 67, [10, 40, 67], ⟨89, true, (90353/200000)⟩⟩, ⟨.polynomial 68, [32, 86, 79], ⟨123, true, (401049/1000000)⟩⟩, ⟨.polynomial 69, [87, 31, 71], ⟨127, true, (349263/1000000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (349263/1000000)⟩, ⟨123, true, (401049/1000000)⟩, ⟨89, true, (90353/200000)⟩, ⟨19, true, (72337/250000)⟩, ⟨17, true, (291713/1000000)⟩, ⟨58, true, (103921/250000)⟩, ⟨49, true, (430621/1000000)⟩, ⟨45, true, (100019/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [88, 31, 71], ⟨128, true, (192841/500000)⟩⟩, ⟨.polynomial 71, [89, 49, 28], ⟨129, true, (346559/1000000)⟩⟩, ⟨.polynomial 72, [14, 89, 72], ⟨289, true, (92161/250000)⟩⟩, ⟨.polynomial 2, [20, 83, 40], ⟨139, true, (461633/1000000)⟩⟩, ⟨.polynomial 73, [20, 84, 39], ⟨369, true, (81951/200000)⟩⟩, ⟨.polynomial 3, [25, 82, 28], ⟨145, true, (189551/500000)⟩⟩, ⟨.polynomial 74, [34, 82, 41], ⟨469, true, (65163/200000)⟩⟩, ⟨.polynomial 75, [18, 42, 77], ⟨689, true, (348587/1000000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (348587/1000000)⟩, ⟨469, true, (65163/200000)⟩, ⟨145, true, (189551/500000)⟩, ⟨369, true, (81951/200000)⟩, ⟨139, true, (461633/1000000)⟩, ⟨289, true, (92161/250000)⟩, ⟨129, true, (346559/1000000)⟩, ⟨128, true, (192841/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [55, 11, 108, 58, 74], ⟨29, true, (1131/6250)⟩⟩, ⟨.polynomial 5, [10, 93, 101, 94, 72], ⟨138, true, (118769/1000000)⟩⟩, ⟨.polynomial 76, [96, 0, 94, 92, 51], ⟨358, true, (2343/25000)⟩⟩, ⟨.polynomial 77, [95, 6, 94, 36, 40], ⟨389, true, (101669/1000000)⟩⟩, ⟨.polynomial 6, [109, 91, 19, 96, 68], ⟨48, true, (27009/200000)⟩⟩, ⟨.polynomial 7, [98, 92, 97, 7, 69], ⟨148, true, (40581/250000)⟩⟩, ⟨.polynomial 78, [56, 8, 60, 99, 69], ⟨14, true, (409919/1000000)⟩⟩, ⟨.polynomial 79, [16, 9, 25, 100, 70], ⟨124, true, (10583/20000)⟩⟩]
def state15 : List Endpoint := [⟨124, true, (10583/20000)⟩, ⟨14, true, (409919/1000000)⟩, ⟨148, true, (40581/250000)⟩, ⟨48, true, (27009/200000)⟩, ⟨389, true, (101669/1000000)⟩, ⟨358, true, (2343/25000)⟩, ⟨138, true, (118769/1000000)⟩, ⟨29, true, (1131/6250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [0, 97, 104, 101, 77], ⟨146, true, (6841/50000)⟩⟩, ⟨.polynomial 13, [27, 98, 105, 99, 78], ⟨156, true, (87033/500000)⟩⟩, ⟨.polynomial 80, [106, 14, 16, 99, 79], ⟨169, true, (113883/1000000)⟩⟩, ⟨.polynomial 81, [102, 94, 15, 97, 71], ⟨359, true, (122581/1000000)⟩⟩, ⟨.polynomial 82, [105, 115, 97, 29, 44, 66, 87], ⟨137, true, (233303/1000000)⟩⟩, ⟨.polynomial 17, [98, 26, 42, 67, 7, 116, 88], ⟨178, true, (142257/1000000)⟩⟩, ⟨.polynomial 19, [32, 115, 97, 121, 111, 116, 79], ⟨56, true, (174117/1000000)⟩⟩, ⟨.polynomial 21, [24, 116, 104, 14, 111, 31, 87], ⟨236, true, (128311/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (128311/500000)⟩, ⟨56, true, (174117/1000000)⟩, ⟨178, true, (142257/1000000)⟩, ⟨137, true, (233303/1000000)⟩, ⟨359, true, (122581/1000000)⟩, ⟨169, true, (113883/1000000)⟩, ⟨156, true, (87033/500000)⟩, ⟨146, true, (6841/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [112, 26, 95, 15, 23, 117, 88], ⟨268, true, (218529/1000000)⟩⟩, ⟨.polynomial 23, [20, 125, 118, 26, 33, 113, 82], ⟨36, true, (230201/1000000)⟩⟩, ⟨.polynomial 83, [19, 126, 119, 10, 32, 114, 83], ⟨46, true, (207719/1000000)⟩⟩, ⟨.polynomial 84, [19, 127, 29, 115, 120, 26, 84], ⟨68, true, (95817/500000)⟩⟩, ⟨.polynomial 85, [114, 116, 22, 4, 113, 61, 83], ⟨246, true, (318877/1000000)⟩⟩, ⟨.polynomial 24, [14, 109, 106, 37, 33, 112, 83], ⟨47, true, (115123/500000)⟩⟩, ⟨.polynomial 25, [14, 110, 107, 75, 30, 113, 84], ⟨247, true, (1889/8000)⟩⟩, ⟨.polynomial 27, [78, 108, 121, 16, 126, 15, 84], ⟨27, true, (27107/125000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (27107/125000)⟩, ⟨247, true, (1889/8000)⟩, ⟨47, true, (115123/500000)⟩, ⟨246, true, (318877/1000000)⟩, ⟨68, true, (95817/500000)⟩, ⟨46, true, (207719/1000000)⟩, ⟨36, true, (230201/1000000)⟩, ⟨268, true, (218529/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (27107/125000)⟩, ⟨247, true, (1889/8000)⟩, ⟨47, true, (115123/500000)⟩, ⟨246, true, (318877/1000000)⟩, ⟨68, true, (95817/500000)⟩, ⟨46, true, (207719/1000000)⟩, ⟨36, true, (230201/1000000)⟩, ⟨268, true, (218529/1000000)⟩, ⟨236, true, (128311/500000)⟩, ⟨56, true, (174117/1000000)⟩, ⟨178, true, (142257/1000000)⟩, ⟨137, true, (233303/1000000)⟩, ⟨359, true, (122581/1000000)⟩, ⟨169, true, (113883/1000000)⟩, ⟨156, true, (87033/500000)⟩, ⟨146, true, (6841/50000)⟩, ⟨124, true, (10583/20000)⟩, ⟨148, true, (40581/250000)⟩, ⟨48, true, (27009/200000)⟩, ⟨389, true, (101669/1000000)⟩, ⟨358, true, (2343/25000)⟩, ⟨138, true, (118769/1000000)⟩, ⟨689, true, (348587/1000000)⟩, ⟨145, true, (189551/500000)⟩, ⟨369, true, (81951/200000)⟩, ⟨139, true, (461633/1000000)⟩, ⟨289, true, (92161/250000)⟩, ⟨19, true, (72337/250000)⟩, ⟨17, true, (291713/1000000)⟩, ⟨39, true, (613923/1000000)⟩, ⟨125, true, (705623/1000000)⟩, ⟨247, false, (107277/200000)⟩, ⟨378, true, (19/200)⟩, ⟨37, true, (2881/8000)⟩, ⟨578, true, (124717/1000000)⟩, ⟨457, true, (130253/1000000)⟩, ⟨569, true, (62157/500000)⟩, ⟨347, true, (72929/500000)⟩, ⟨567, true, (105773/1000000)⟩, ⟨256, true, (77281/200000)⟩, ⟨679, true, (12093/100000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (157023/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨13, true, (109417/250000)⟩, ⟨79, true, (80399/500000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨239, true, (403281/1000000)⟩, ⟨25, true, (36249/100000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 35, 36, 40, 42, 46, 47, 50, 51, 52, 54, 56, 62, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [77, 16, 83, 81, 49, 74, 52], ⟨237, true, (247791/1000000)⟩⟩, ⟨.polynomial 31, [40, 75, 39, 17, 87, 16, 54], ⟨267, true, (23431/125000)⟩⟩, ⟨.polynomial 32, [70, 18, 28, 76, 85, 19, 54], ⟨278, true, (191149/1000000)⟩⟩, ⟨.polynomial 33, [75, 84, 80, 26, 15, 77, 55], ⟨357, true, (170123/1000000)⟩⟩, ⟨.polynomial 34, [44, 85, 81, 19, 28, 78, 56], ⟨367, true, (101071/500000)⟩⟩, ⟨.polynomial 86, [51, 77, 30, 96, 32, 1, 71], ⟨157, true, (39573/250000)⟩⟩, ⟨.polynomial 36, [56, 19, 36, 95, 102, 42, 70], ⟨269, true, (22437/125000)⟩⟩, ⟨.polynomial 87, [53, 75, 34, 39, 36, 17, 61], ⟨78, true, (1127/5000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (1127/5000)⟩, ⟨269, true, (22437/125000)⟩, ⟨157, true, (39573/250000)⟩, ⟨367, true, (101071/500000)⟩, ⟨357, true, (170123/1000000)⟩, ⟨278, true, (191149/1000000)⟩, ⟨267, true, (23431/125000)⟩, ⟨237, true, (247791/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 88, [90, 50, 31, 85, 89, 80, 63], ⟨479, true, (109229/1000000)⟩⟩, ⟨.polynomial 89, [50, 18, 57], ⟨25, false, (306849/500000)⟩⟩, ⟨.polynomial 37, [10, 101, 96], ⟨25, true, (50357/125000)⟩⟩, ⟨.polynomial 90, [44, 102, 7], ⟨35, true, (38953/62500)⟩⟩, ⟨.polynomial 40, [21, 102, 26], ⟨15, true, (441183/1000000)⟩⟩, ⟨.polynomial 41, [103, 17, 82], ⟨18, true, (188817/500000)⟩⟩, ⟨.polynomial 91, [104, 103, 27], ⟨19, true, (299883/1000000)⟩⟩, ⟨.polynomial 42, [7, 62, 83], ⟨89, true, (239599/500000)⟩⟩]
def state19 : List Endpoint := [⟨89, true, (239599/500000)⟩, ⟨19, true, (299883/1000000)⟩, ⟨18, true, (188817/500000)⟩, ⟨15, true, (441183/1000000)⟩, ⟨35, true, (38953/62500)⟩, ⟨25, true, (50357/125000)⟩, ⟨25, false, (306849/500000)⟩, ⟨479, true, (109229/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [24, 100, 94], ⟨123, true, (221311/500000)⟩⟩, ⟨.polynomial 92, [0, 61, 74], ⟨138, false, (161427/250000)⟩⟩, ⟨.polynomial 44, [17, 101, 95], ⟨239, true, (433791/1000000)⟩⟩, ⟨.polynomial 93, [22, 103, 34], ⟨124, true, (548697/1000000)⟩⟩, ⟨.polynomial 46, [104, 18, 90], ⟨127, true, (46681/125000)⟩⟩, ⟨.polynomial 47, [105, 28, 90], ⟨128, true, (404529/1000000)⟩⟩, ⟨.polynomial 48, [106, 15, 35], ⟨129, true, (386379/1000000)⟩⟩, ⟨.polynomial 49, [20, 106, 91], ⟨289, true, (377149/1000000)⟩⟩]
def state20 : List Endpoint := [⟨289, true, (377149/1000000)⟩, ⟨129, true, (386379/1000000)⟩, ⟨128, true, (404529/1000000)⟩, ⟨127, true, (46681/125000)⟩, ⟨124, true, (548697/1000000)⟩, ⟨239, true, (433791/1000000)⟩, ⟨138, false, (161427/250000)⟩, ⟨123, true, (221311/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 94, [20, 35, 18], ⟨135, true, (280859/500000)⟩⟩, ⟨.polynomial 50, [21, 20, 63], ⟨356, true, (239019/500000)⟩⟩, ⟨.polynomial 51, [37, 103, 68], ⟨139, true, (241663/500000)⟩⟩, ⟨.polynomial 95, [22, 104, 67], ⟨369, true, (52009/125000)⟩⟩, ⟨.polynomial 52, [63, 102, 22], ⟨145, true, (76309/200000)⟩⟩, ⟨.polynomial 53, [23, 63, 39], ⟨158, true, (212633/500000)⟩⟩, ⟨.polynomial 55, [58, 92], ⟨79, true, (269/1600)⟩⟩, ⟨.polynomial 96, [30, 62], ⟨234, true, (117867/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (117867/1000000)⟩, ⟨79, true, (269/1600)⟩, ⟨158, true, (212633/500000)⟩, ⟨145, true, (76309/200000)⟩, ⟨369, true, (52009/125000)⟩, ⟨139, true, (241663/500000)⟩, ⟨356, true, (239019/500000)⟩, ⟨135, true, (280859/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [19], ⟨13, true, (441183/1000000)⟩⟩, ⟨.polynomial 57, [4], ⟨134, false, (123691/200000)⟩⟩, ⟨.polynomial 97, [9], ⟨345, false, (219141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [25, 121, 126, 35, 22, 65], ⟨157, true, (173787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [103, 32, 127, 69, 21, 9, 109], ⟨179, true, (17457/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [104, 33, 128, 70, 126, 9, 73], ⟨679, true, (28029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [104, 115, 7, 71, 104], ⟨37, false, (115641/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [105, 116, 8, 72, 135, 99, 95], ⟨127, false, (540341/1000000)⟩⟩]
def state22 : List Endpoint := [⟨127, false, (540341/1000000)⟩, ⟨37, false, (115641/200000)⟩, ⟨679, true, (28029/200000)⟩, ⟨179, true, (17457/100000)⟩, ⟨157, true, (173787/1000000)⟩, ⟨345, false, (219141/500000)⟩, ⟨134, false, (123691/200000)⟩, ⟨13, true, (441183/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, false, (540341/1000000)⟩, ⟨37, false, (115641/200000)⟩, ⟨679, true, (28029/200000)⟩, ⟨179, true, (17457/100000)⟩, ⟨157, true, (173787/1000000)⟩, ⟨345, false, (219141/500000)⟩, ⟨134, false, (123691/200000)⟩, ⟨13, true, (441183/1000000)⟩, ⟨234, true, (117867/1000000)⟩, ⟨79, true, (269/1600)⟩, ⟨158, true, (212633/500000)⟩, ⟨145, true, (76309/200000)⟩, ⟨139, true, (241663/500000)⟩, ⟨356, true, (239019/500000)⟩, ⟨135, true, (280859/500000)⟩, ⟨289, true, (377149/1000000)⟩, ⟨129, true, (386379/1000000)⟩, ⟨128, true, (404529/1000000)⟩, ⟨127, true, (46681/125000)⟩, ⟨124, true, (548697/1000000)⟩, ⟨239, true, (433791/1000000)⟩, ⟨138, false, (161427/250000)⟩, ⟨123, true, (221311/500000)⟩, ⟨89, true, (239599/500000)⟩, ⟨18, true, (188817/500000)⟩, ⟨35, true, (38953/62500)⟩, ⟨25, true, (50357/125000)⟩, ⟨25, false, (306849/500000)⟩, ⟨479, true, (109229/1000000)⟩, ⟨269, true, (22437/125000)⟩, ⟨367, true, (101071/500000)⟩, ⟨357, true, (170123/1000000)⟩, ⟨267, true, (23431/125000)⟩, ⟨237, true, (247791/1000000)⟩, ⟨247, true, (1889/8000)⟩, ⟨47, true, (115123/500000)⟩, ⟨246, true, (318877/1000000)⟩, ⟨46, true, (207719/1000000)⟩, ⟨36, true, (230201/1000000)⟩, ⟨236, true, (128311/500000)⟩, ⟨56, true, (174117/1000000)⟩, ⟨137, true, (233303/1000000)⟩, ⟨169, true, (113883/1000000)⟩, ⟨148, true, (40581/250000)⟩, ⟨48, true, (27009/200000)⟩, ⟨389, true, (101669/1000000)⟩, ⟨358, true, (2343/25000)⟩, ⟨138, true, (118769/1000000)⟩, ⟨689, true, (348587/1000000)⟩, ⟨125, true, (705623/1000000)⟩, ⟨347, true, (72929/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 35, 36, 38, 39, 41, 42, 43, 45, 46, 48, 49, 51, 53, 57, 58, 59, 60, 61, 62, 70, 77, 81, 83, 84, 85, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [66, 42, 93, 94, 26, 49, 89], ⟨256, true, (403089/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [67, 43, 94, 95, 99, 18, 16], ⟨268, true, (11041/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 3,4, false⟩, [68, 44, 95, 96, 99, 87, 85], ⟨346, true, (17699/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [69, 45, 96, 97, 98, 7, 79], ⟨567, true, (22067/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [68, 86, 92, 43, 23, 89], ⟨146, true, (5583/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [69, 87, 93, 44, 39, 55, 83], ⟨467, true, (15077/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [70, 88, 94, 45, 55, 20], ⟨156, true, (89291/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [71, 89, 95, 46, 23, 19], ⟨169, true, (122551/1000000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (122551/1000000)⟩, ⟨156, true, (89291/500000)⟩, ⟨467, true, (15077/125000)⟩, ⟨146, true, (5583/40000)⟩, ⟨567, true, (22067/200000)⟩, ⟨346, true, (17699/62500)⟩, ⟨268, true, (11041/50000)⟩, ⟨256, true, (403089/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,6, true⟩, [71, 89, 95, 41, 107, 46, 101], ⟨67, true, (21989/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [71, 2, 97, 8, 71], ⟨256, false, (141937/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [72, 3, 98, 9, 101, 90, 53], ⟨468, true, (31573/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [73, 15, 29, 101, 19, 97, 96], ⟨347, true, (15627/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [12, 86, 44, 100, 101, 89, 88], ⟨569, true, (125013/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,9, true⟩, [73, 5, 42, 101, 76, 71], ⟨369, false, (611681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [73, 18, 55, 45, 98, 94, 57], ⟨478, true, (21291/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [73, 18, 96, 56, 101, 26, 94], ⟨457, true, (17451/125000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (17451/125000)⟩, ⟨478, true, (21291/200000)⟩, ⟨369, false, (611681/1000000)⟩, ⟨569, true, (125013/1000000)⟩, ⟨347, true, (15627/100000)⟩, ⟨468, true, (31573/250000)⟩, ⟨256, false, (141937/250000)⟩, ⟨67, true, (21989/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [74, 19, 97, 57, 62, 26, 91], ⟨578, true, (27593/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [3, 19, 98, 47, 64, 90, 72], ⟨178, false, (19251/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 22, 96, 2, 115, 43, 25], ⟨37, true, (379189/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [76, 23, 97, 3, 24, 25], ⟨347, false, (395883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [77, 24, 98, 4, 17, 33, 102], ⟨367, true, (43273/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [77, 24, 49, 99, 65, 45, 44], ⟨78, true, (248473/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [78, 25, 50, 100, 107, 34], ⟨137, true, (118343/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [79, 26, 51, 101, 107, 70, 68], ⟨378, true, (5001/50000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (5001/50000)⟩, ⟨137, true, (118343/500000)⟩, ⟨78, true, (248473/1000000)⟩, ⟨367, true, (43273/200000)⟩, ⟨347, false, (395883/1000000)⟩, ⟨37, true, (379189/1000000)⟩, ⟨178, false, (19251/50000)⟩, ⟨578, true, (27593/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨378, true, (5001/50000)⟩, ⟨137, true, (118343/500000)⟩, ⟨78, true, (248473/1000000)⟩, ⟨367, true, (43273/200000)⟩, ⟨347, false, (395883/1000000)⟩, ⟨37, true, (379189/1000000)⟩, ⟨178, false, (19251/50000)⟩, ⟨578, true, (27593/200000)⟩, ⟨457, true, (17451/125000)⟩, ⟨478, true, (21291/200000)⟩, ⟨569, true, (125013/1000000)⟩, ⟨347, true, (15627/100000)⟩, ⟨468, true, (31573/250000)⟩, ⟨256, false, (141937/250000)⟩, ⟨67, true, (21989/200000)⟩, ⟨169, true, (122551/1000000)⟩, ⟨156, true, (89291/500000)⟩, ⟨467, true, (15077/125000)⟩, ⟨146, true, (5583/40000)⟩, ⟨567, true, (22067/200000)⟩, ⟨268, true, (11041/50000)⟩, ⟨256, true, (403089/1000000)⟩, ⟨37, false, (115641/200000)⟩, ⟨679, true, (28029/200000)⟩, ⟨179, true, (17457/100000)⟩, ⟨157, true, (173787/1000000)⟩, ⟨345, false, (219141/500000)⟩, ⟨134, false, (123691/200000)⟩, ⟨13, true, (441183/1000000)⟩, ⟨79, true, (269/1600)⟩, ⟨127, true, (46681/125000)⟩, ⟨239, true, (433791/1000000)⟩, ⟨138, false, (161427/250000)⟩, ⟨123, true, (221311/500000)⟩, ⟨25, true, (50357/125000)⟩, ⟨25, false, (306849/500000)⟩, ⟨479, true, (109229/1000000)⟩, ⟨269, true, (22437/125000)⟩, ⟨357, true, (170123/1000000)⟩, ⟨47, true, (115123/500000)⟩, ⟨246, true, (318877/1000000)⟩, ⟨46, true, (207719/1000000)⟩, ⟨56, true, (174117/1000000)⟩, ⟨148, true, (40581/250000)⟩, ⟨689, true, (348587/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 42, 44, 45, 46, 50, 51, 52, 53, 55, 59, 60, 61, 64, 67, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 24, 36, 72, 12, 67, 44], ⟨678, true, (9397/62500)⟩⟩, ⟨.polynomial 98, [23, 5], ⟨34, false, (147133/200000)⟩⟩, ⟨.polynomial 61, [21, 70], ⟨125, true, (142037/200000)⟩⟩, ⟨.polynomial 62, [8, 91, 41], ⟨35, true, (80289/125000)⟩⟩, ⟨.polynomial 0, [9, 33, 79], ⟨39, true, (320157/500000)⟩⟩, ⟨.polynomial 63, [44, 93, 13], ⟨45, true, (231427/500000)⟩⟩, ⟨.polynomial 99, [47, 93, 24], ⟨14, true, (220147/500000)⟩⟩, ⟨.polynomial 64, [46, 36, 43], ⟨49, true, (1269/2500)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (1269/2500)⟩, ⟨14, true, (220147/500000)⟩, ⟨45, true, (231427/500000)⟩, ⟨39, true, (320157/500000)⟩, ⟨35, true, (80289/125000)⟩, ⟨125, true, (142037/200000)⟩, ⟨34, false, (147133/200000)⟩, ⟨678, true, (9397/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 100, [50, 95, 24], ⟨15, true, (445699/1000000)⟩⟩, ⟨.polynomial 65, [97, 11, 16], ⟨58, true, (239719/500000)⟩⟩, ⟨.polynomial 66, [97, 24, 78], ⟨17, true, (59189/200000)⟩⟩, ⟨.polynomial 1, [98, 97, 26], ⟨19, true, (308551/1000000)⟩⟩, ⟨.polynomial 67, [14, 41, 78], ⟨89, true, (254799/500000)⟩⟩, ⟨.polynomial 101, [53, 95, 31], ⟨124, true, (137863/250000)⟩⟩, ⟨.polynomial 70, [96, 34, 81], ⟨128, true, (20341/50000)⟩⟩, ⟨.polynomial 71, [97, 52, 30], ⟨129, true, (395047/1000000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (395047/1000000)⟩, ⟨128, true, (20341/50000)⟩, ⟨124, true, (137863/250000)⟩, ⟨89, true, (254799/500000)⟩, ⟨19, true, (308551/1000000)⟩, ⟨17, true, (59189/200000)⟩, ⟨58, true, (239719/500000)⟩, ⟨15, true, (445699/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 102, [54, 17, 41], ⟨135, true, (145149/250000)⟩⟩, ⟨.polynomial 2, [18, 92, 41], ⟨139, true, (7879/15625)⟩⟩, ⟨.polynomial 73, [21, 93, 41], ⟨369, true, (44951/100000)⟩⟩, ⟨.polynomial 3, [27, 91, 44], ⟨145, true, (81279/200000)⟩⟩, ⟨.polynomial 103, [92, 56, 44], ⟨149, true, (376799/1000000)⟩⟩, ⟨.polynomial 74, [38, 57, 44], ⟨469, true, (36999/100000)⟩⟩, ⟨.polynomial 75, [21, 45, 88], ⟨689, true, (383497/1000000)⟩⟩, ⟨.polynomial 104, [57, 7, 115, 106, 79], ⟨29, true, (110263/500000)⟩⟩]
def state28 : List Endpoint := [⟨29, true, (110263/500000)⟩, ⟨689, true, (383497/1000000)⟩, ⟨469, true, (36999/100000)⟩, ⟨149, true, (376799/1000000)⟩, ⟨145, true, (81279/200000)⟩, ⟨369, true, (44951/100000)⟩, ⟨139, true, (7879/15625)⟩, ⟨135, true, (145149/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 105, [20, 102, 113, 104, 22], ⟨358, true, (96811/1000000)⟩⟩, ⟨.polynomial 5, [58, 103, 110, 104, 57], ⟨234, true, (15923/125000)⟩⟩, ⟨.polynomial 106, [59, 1, 111, 9, 85], ⟨138, true, (25723/200000)⟩⟩, ⟨.polynomial 76, [107, 0, 105, 10, 54], ⟨358, true, (112991/1000000)⟩⟩, ⟨.polynomial 6, [118, 102, 22, 106, 54], ⟨48, true, (158241/1000000)⟩⟩, ⟨.polynomial 107, [3, 72, 15, 107, 56], ⟨248, true, (58179/500000)⟩⟩, ⟨.polynomial 7, [109, 104, 108, 10, 56], ⟨148, true, (11249/62500)⟩⟩, ⟨.polynomial 8, [22, 115, 119, 28, 66], ⟨157, true, (175163/1000000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (175163/1000000)⟩, ⟨148, true, (11249/62500)⟩, ⟨248, true, (58179/500000)⟩, ⟨48, true, (158241/1000000)⟩, ⟨358, true, (112991/1000000)⟩, ⟨138, true, (25723/200000)⟩, ⟨234, true, (15923/125000)⟩, ⟨358, true, (96811/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨157, true, (175163/1000000)⟩, ⟨148, true, (11249/62500)⟩, ⟨248, true, (58179/500000)⟩, ⟨48, true, (158241/1000000)⟩, ⟨358, true, (112991/1000000)⟩, ⟨138, true, (25723/200000)⟩, ⟨234, true, (15923/125000)⟩, ⟨29, true, (110263/500000)⟩, ⟨689, true, (383497/1000000)⟩, ⟨469, true, (36999/100000)⟩, ⟨149, true, (376799/1000000)⟩, ⟨145, true, (81279/200000)⟩, ⟨369, true, (44951/100000)⟩, ⟨139, true, (7879/15625)⟩, ⟨135, true, (145149/250000)⟩, ⟨129, true, (395047/1000000)⟩, ⟨128, true, (20341/50000)⟩, ⟨89, true, (254799/500000)⟩, ⟨19, true, (308551/1000000)⟩, ⟨17, true, (59189/200000)⟩, ⟨58, true, (239719/500000)⟩, ⟨15, true, (445699/1000000)⟩, ⟨49, true, (1269/2500)⟩, ⟨14, true, (220147/500000)⟩, ⟨45, true, (231427/500000)⟩, ⟨39, true, (320157/500000)⟩, ⟨35, true, (80289/125000)⟩, ⟨125, true, (142037/200000)⟩, ⟨378, true, (5001/50000)⟩, ⟨37, true, (379189/1000000)⟩, ⟨178, false, (19251/50000)⟩, ⟨578, true, (27593/200000)⟩, ⟨457, true, (17451/125000)⟩, ⟨478, true, (21291/200000)⟩, ⟨569, true, (125013/1000000)⟩, ⟨347, true, (15627/100000)⟩, ⟨256, false, (141937/250000)⟩, ⟨567, true, (22067/200000)⟩, ⟨256, true, (403089/1000000)⟩, ⟨679, true, (28029/200000)⟩, ⟨179, true, (17457/100000)⟩, ⟨13, true, (441183/1000000)⟩, ⟨79, true, (269/1600)⟩, ⟨127, true, (46681/125000)⟩, ⟨239, true, (433791/1000000)⟩, ⟨123, true, (221311/500000)⟩, ⟨25, true, (50357/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 37, 38, 39, 40, 41, 42, 43, 45, 51, 53, 55, 56, 60, 61, 62, 63, 65, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 108, [46, 72, 21, 83, 58], ⟨59, true, (192791/1000000)⟩⟩, ⟨.polynomial 109, [27, 76, 25, 5, 63], ⟨345, true, (127819/1000000)⟩⟩, ⟨.polynomial 79, [47, 13, 29, 82, 57], ⟨124, true, (281607/500000)⟩⟩, ⟨.polynomial 12, [0, 80, 85, 83, 63], ⟨146, true, (7081/50000)⟩⟩, ⟨.polynomial 13, [31, 81, 86, 18, 64], ⟨156, true, (36377/200000)⟩⟩, ⟨.polynomial 80, [87, 18, 20, 82, 65], ⟨169, true, (126721/1000000)⟩⟩, ⟨.polynomial 81, [84, 78, 19, 80, 58], ⟨359, true, (65133/500000)⟩⟩, ⟨.polynomial 82, [87, 95, 80, 33, 42, 28, 71], ⟨137, true, (247063/1000000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (247063/1000000)⟩, ⟨359, true, (65133/500000)⟩, ⟨169, true, (126721/1000000)⟩, ⟨156, true, (36377/200000)⟩, ⟨146, true, (7081/50000)⟩, ⟨124, true, (281607/500000)⟩, ⟨345, true, (127819/1000000)⟩, ⟨59, true, (192791/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [81, 28, 41, 29, 9, 96, 72], ⟨178, true, (78821/500000)⟩⟩, ⟨.polynomial 19, [36, 95, 81, 99, 92, 96, 65], ⟨56, true, (87427/500000)⟩⟩, ⟨.polynomial 21, [55, 96, 87, 17, 92, 35, 71], ⟨236, true, (55939/200000)⟩⟩, ⟨.polynomial 22, [93, 28, 79, 18, 27, 97, 72], ⟨268, true, (60991/250000)⟩⟩, ⟨.polynomial 23, [24, 103, 98, 57, 37, 94, 68], ⟨36, true, (49521/200000)⟩⟩, ⟨.polynomial 83, [22, 104, 99, 10, 35, 95, 69], ⟨46, true, (116399/500000)⟩⟩, ⟨.polynomial 110, [53, 105, 56, 96, 100, 57, 70], ⟨67, true, (110149/1000000)⟩⟩, ⟨.polynomial 84, [23, 106, 32, 97, 101, 31, 71], ⟨68, true, (105017/500000)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (105017/500000)⟩, ⟨67, true, (110149/1000000)⟩, ⟨46, true, (116399/500000)⟩, ⟨36, true, (49521/200000)⟩, ⟨268, true, (60991/250000)⟩, ⟨236, true, (55939/200000)⟩, ⟨56, true, (87427/500000)⟩, ⟨178, true, (78821/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 85, [14, 98, 27, 5, 96, 54, 71], ⟨246, true, (346433/1000000)⟩⟩, ⟨.polynomial 24, [40, 93, 90, 42, 36, 95, 71], ⟨47, true, (47847/200000)⟩⟩, ⟨.polynomial 25, [15, 94, 91, 62, 61, 96, 72], ⟨247, true, (63119/250000)⟩⟩, ⟨.polynomial 27, [65, 92, 103, 42, 107, 16, 72], ⟨27, true, (117159/500000)⟩⟩, ⟨.polynomial 111, [108, 30, 91, 43, 19, 93, 73], ⟨79, true, (8413/50000)⟩⟩, ⟨.polynomial 30, [97, 18, 102, 101, 65, 94, 73], ⟨237, true, (129717/500000)⟩⟩, ⟨.polynomial 31, [60, 95, 59, 19, 106, 18, 75], ⟨267, true, (40417/200000)⟩⟩, ⟨.polynomial 33, [94, 103, 99, 34, 16, 96, 75], ⟨357, true, (17643/100000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (17643/100000)⟩, ⟨267, true, (40417/200000)⟩, ⟨237, true, (129717/500000)⟩, ⟨79, true, (8413/50000)⟩, ⟨27, true, (117159/500000)⟩, ⟨247, true, (63119/250000)⟩, ⟨47, true, (47847/200000)⟩, ⟨246, true, (346433/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [63, 104, 100, 20, 36, 97, 76], ⟨367, true, (56659/250000)⟩⟩, ⟨.polynomial 112, [100, 17, 29, 98, 104, 25, 55], ⟨345, true, (129279/1000000)⟩⟩, ⟨.polynomial 36, [72, 20, 53, 112, 117, 60, 89], ⟨269, true, (195039/1000000)⟩⟩, ⟨.polynomial 87, [68, 94, 45, 55, 52, 18, 81], ⟨78, true, (3131/12500)⟩⟩, ⟨.polynomial 88, [2, 68, 39, 104, 108, 99, 83], ⟨479, true, (115747/1000000)⟩⟩, ⟨.polynomial 113, [79, 75, 95], ⟨235, false, (722639/1000000)⟩⟩, ⟨.polynomial 89, [77, 20, 66], ⟨25, false, (75851/125000)⟩⟩, ⟨.polynomial 37, [11, 119, 115], ⟨25, true, (210159/500000)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (210159/500000)⟩, ⟨25, false, (75851/125000)⟩, ⟨235, false, (722639/1000000)⟩, ⟨479, true, (115747/1000000)⟩, ⟨78, true, (3131/12500)⟩, ⟨269, true, (195039/1000000)⟩, ⟨345, true, (129279/1000000)⟩, ⟨367, true, (56659/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨25, true, (210159/500000)⟩, ⟨25, false, (75851/125000)⟩, ⟨235, false, (722639/1000000)⟩, ⟨479, true, (115747/1000000)⟩, ⟨78, true, (3131/12500)⟩, ⟨269, true, (195039/1000000)⟩, ⟨345, true, (129279/1000000)⟩, ⟨367, true, (56659/250000)⟩, ⟨357, true, (17643/100000)⟩, ⟨267, true, (40417/200000)⟩, ⟨237, true, (129717/500000)⟩, ⟨79, true, (8413/50000)⟩, ⟨27, true, (117159/500000)⟩, ⟨247, true, (63119/250000)⟩, ⟨47, true, (47847/200000)⟩, ⟨246, true, (346433/1000000)⟩, ⟨68, true, (105017/500000)⟩, ⟨67, true, (110149/1000000)⟩, ⟨46, true, (116399/500000)⟩, ⟨36, true, (49521/200000)⟩, ⟨268, true, (60991/250000)⟩, ⟨236, true, (55939/200000)⟩, ⟨56, true, (87427/500000)⟩, ⟨178, true, (78821/500000)⟩, ⟨137, true, (247063/1000000)⟩, ⟨169, true, (126721/1000000)⟩, ⟨156, true, (36377/200000)⟩, ⟨146, true, (7081/50000)⟩, ⟨157, true, (175163/1000000)⟩, ⟨148, true, (11249/62500)⟩, ⟨248, true, (58179/500000)⟩, ⟨48, true, (158241/1000000)⟩, ⟨358, true, (112991/1000000)⟩, ⟨138, true, (25723/200000)⟩, ⟨234, true, (15923/125000)⟩, ⟨689, true, (383497/1000000)⟩, ⟨125, true, (142037/200000)⟩, ⟨37, true, (379189/1000000)⟩, ⟨578, true, (27593/200000)⟩, ⟨457, true, (17451/125000)⟩, ⟨569, true, (125013/1000000)⟩, ⟨347, true, (15627/100000)⟩, ⟨679, true, (28029/200000)⟩, ⟨179, true, (17457/100000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 40, 59, 61, 63, 64, 66, 67, 71, 72, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 90, [37, 84, 8], ⟨35, true, (648619/1000000)⟩⟩, ⟨.polynomial 40, [23, 84, 27], ⟨15, true, (449739/1000000)⟩⟩, ⟨.polynomial 114, [85, 19, 67], ⟨17, true, (296149/1000000)⟩⟩, ⟨.polynomial 41, [86, 19, 67], ⟨18, true, (198017/500000)⟩⟩, ⟨.polynomial 91, [87, 86, 29], ⟨19, true, (312721/1000000)⟩⟩, ⟨.polynomial 42, [9, 16, 68], ⟨89, true, (25587/50000)⟩⟩, ⟨.polynomial 43, [27, 84, 79], ⟨123, true, (93139/200000)⟩⟩, ⟨.polynomial 92, [0, 53, 60], ⟨138, false, (124527/200000)⟩⟩]
def state34 : List Endpoint := [⟨138, false, (124527/200000)⟩, ⟨123, true, (93139/200000)⟩, ⟨89, true, (25587/50000)⟩, ⟨19, true, (312721/1000000)⟩, ⟨18, true, (198017/500000)⟩, ⟨17, true, (296149/1000000)⟩, ⟨15, true, (449739/1000000)⟩, ⟨35, true, (648619/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [18, 85, 80], ⟨239, true, (222717/500000)⟩⟩, ⟨.polynomial 93, [24, 87, 36], ⟨124, true, (581053/1000000)⟩⟩, ⟨.polynomial 46, [88, 19, 75], ⟨127, true, (77617/200000)⟩⟩, ⟨.polynomial 47, [89, 31, 75], ⟨128, true, (107491/250000)⟩⟩, ⟨.polynomial 48, [90, 17, 37], ⟨129, true, (10369/25000)⟩⟩, ⟨.polynomial 94, [21, 37, 41], ⟨135, true, (9354/15625)⟩⟩, ⟨.polynomial 51, [38, 86, 57], ⟨139, true, (514633/1000000)⟩⟩, ⟨.polynomial 95, [22, 87, 57], ⟨369, true, (459781/1000000)⟩⟩]
def state35 : List Endpoint := [⟨369, true, (459781/1000000)⟩, ⟨139, true, (514633/1000000)⟩, ⟨135, true, (9354/15625)⟩, ⟨129, true, (10369/25000)⟩, ⟨128, true, (107491/250000)⟩, ⟨127, true, (77617/200000)⟩, ⟨124, true, (581053/1000000)⟩, ⟨239, true, (222717/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [55, 85, 44], ⟨145, true, (407771/1000000)⟩⟩, ⟨.polynomial 53, [45, 55, 40], ⟨158, true, (47077/100000)⟩⟩, ⟨.polynomial 55, [15, 75], ⟨79, true, (170681/1000000)⟩⟩, ⟨.polynomial 56, [17], ⟨13, true, (449739/1000000)⟩⟩, ⟨.polynomial 57, [3], ⟨134, false, (592229/1000000)⟩⟩, ⟨.polynomial 97, [27], ⟨135, false, (870721/1000000)⟩⟩, ⟨.polynomial 97, [8], ⟨345, false, (6271/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [24, 103, 107, 35, 21, 59], ⟨157, true, (177771/1000000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (177771/1000000)⟩, ⟨345, false, (6271/15625)⟩, ⟨135, false, (870721/1000000)⟩, ⟨134, false, (592229/1000000)⟩, ⟨13, true, (449739/1000000)⟩, ⟨79, true, (170681/1000000)⟩, ⟨158, true, (47077/100000)⟩, ⟨145, true, (407771/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 32, 108, 61, 19, 9, 92], ⟨179, true, (45491/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [87, 33, 109, 62, 107, 9, 65], ⟨679, true, (72883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [87, 98, 7, 63, 113, 82, 78], ⟨127, false, (538423/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [84, 52, 109, 110, 27, 63, 106], ⟨256, true, (206421/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 3,4, false⟩, [85, 53, 110, 111, 113, 104, 102], ⟨346, true, (2851/10000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [86, 54, 111, 112, 113, 5, 96], ⟨567, true, (11119/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [86, 103, 108, 51, 20, 106], ⟨146, true, (72067/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [87, 104, 109, 52, 44, 72, 100], ⟨467, true, (124387/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (124387/1000000)⟩, ⟨146, true, (72067/500000)⟩, ⟨567, true, (11119/100000)⟩, ⟨346, true, (2851/10000)⟩, ⟨256, true, (206421/500000)⟩, ⟨127, false, (538423/1000000)⟩, ⟨679, true, (72883/500000)⟩, ⟨179, true, (45491/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [88, 105, 110, 53, 68, 18], ⟨156, true, (18443/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [89, 106, 111, 54, 20, 18], ⟨169, true, (65481/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,6, true⟩, [89, 106, 111, 44, 120, 53, 116], ⟨67, true, (56047/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [89, 2, 113, 7, 89], ⟨256, false, (5619/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [90, 3, 114, 8, 66, 107, 65], ⟨468, true, (140917/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [91, 13, 26, 117, 71, 43, 113], ⟨347, true, (1631/10000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [11, 103, 47, 116, 117, 106, 105], ⟨569, true, (125127/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,9, true⟩, [91, 5, 44, 117, 94, 90], ⟨369, false, (30499/50000)⟩⟩]
def state38 : List Endpoint := [⟨369, false, (30499/50000)⟩, ⟨569, true, (125127/1000000)⟩, ⟨347, true, (1631/10000)⟩, ⟨468, true, (140917/1000000)⟩, ⟨256, false, (5619/10000)⟩, ⟨67, true, (56047/500000)⟩, ⟨169, true, (65481/500000)⟩, ⟨156, true, (18443/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 16, 64, 48, 115, 111, 69], ⟨478, true, (177/1600)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [92, 16, 113, 65, 47, 24, 111], ⟨457, true, (144993/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [93, 17, 114, 66, 74, 24, 108], ⟨578, true, (37297/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [3, 17, 115, 50, 76, 107, 91], ⟨178, false, (46797/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [94, 20, 113, 2, 129, 43, 24], ⟨37, true, (193583/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [94, 20, 48, 114, 76, 41, 39], ⟨78, true, (17209/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [95, 21, 49, 115, 80, 39, 37], ⟨237, true, (65163/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [96, 22, 50, 116, 123, 32], ⟨137, true, (49733/200000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (49733/200000)⟩, ⟨237, true, (65163/250000)⟩, ⟨78, true, (17209/62500)⟩, ⟨37, true, (193583/500000)⟩, ⟨178, false, (46797/125000)⟩, ⟨578, true, (37297/250000)⟩, ⟨457, true, (144993/1000000)⟩, ⟨478, true, (177/1600)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨137, true, (49733/200000)⟩, ⟨237, true, (65163/250000)⟩, ⟨78, true, (17209/62500)⟩, ⟨37, true, (193583/500000)⟩, ⟨178, false, (46797/125000)⟩, ⟨578, true, (37297/250000)⟩, ⟨457, true, (144993/1000000)⟩, ⟨478, true, (177/1600)⟩, ⟨569, true, (125127/1000000)⟩, ⟨347, true, (1631/10000)⟩, ⟨468, true, (140917/1000000)⟩, ⟨256, false, (5619/10000)⟩, ⟨67, true, (56047/500000)⟩, ⟨169, true, (65481/500000)⟩, ⟨156, true, (18443/100000)⟩, ⟨467, true, (124387/1000000)⟩, ⟨146, true, (72067/500000)⟩, ⟨567, true, (11119/100000)⟩, ⟨346, true, (2851/10000)⟩, ⟨256, true, (206421/500000)⟩, ⟨679, true, (72883/500000)⟩, ⟨179, true, (45491/250000)⟩, ⟨157, true, (177771/1000000)⟩, ⟨345, false, (6271/15625)⟩, ⟨135, false, (870721/1000000)⟩, ⟨134, false, (592229/1000000)⟩, ⟨79, true, (170681/1000000)⟩, ⟨369, true, (459781/1000000)⟩, ⟨128, true, (107491/250000)⟩, ⟨127, true, (77617/200000)⟩, ⟨138, false, (124527/200000)⟩, ⟨123, true, (93139/200000)⟩, ⟨25, true, (210159/500000)⟩, ⟨25, false, (75851/125000)⟩, ⟨235, false, (722639/1000000)⟩, ⟨479, true, (115747/1000000)⟩, ⟨269, true, (195039/1000000)⟩, ⟨345, true, (129279/1000000)⟩, ⟨357, true, (17643/100000)⟩, ⟨27, true, (117159/500000)⟩, ⟨47, true, (47847/200000)⟩, ⟨246, true, (346433/1000000)⟩, ⟨46, true, (116399/500000)⟩, ⟨56, true, (87427/500000)⟩, ⟨178, true, (78821/500000)⟩, ⟨148, true, (11249/62500)⟩, ⟨358, true, (112991/1000000)⟩, ⟨689, true, (383497/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 32, 36, 37, 40, 41, 48, 49, 50, 51, 53, 54, 56, 60, 62, 63, 66, 70, 71, 77, 80, 83, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [52, 21, 35, 71, 18, 75, 27], ⟨367, true, (113453/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 22, 36, 72, 11, 68, 48], ⟨678, true, (40571/250000)⟩⟩, ⟨.polynomial 61, [19, 70], ⟨125, true, (2222/3125)⟩⟩, ⟨.polynomial 62, [6, 89, 41], ⟨35, true, (164149/250000)⟩⟩, ⟨.polynomial 0, [7, 30, 78], ⟨39, true, (650847/1000000)⟩⟩, ⟨.polynomial 63, [45, 91, 11], ⟨45, true, (119307/250000)⟩⟩, ⟨.polynomial 99, [48, 91, 22], ⟨14, true, (117483/250000)⟩⟩, ⟨.polynomial 64, [47, 33, 42], ⟨49, true, (525663/1000000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (525663/1000000)⟩, ⟨14, true, (117483/250000)⟩, ⟨45, true, (119307/250000)⟩, ⟨39, true, (650847/1000000)⟩, ⟨35, true, (164149/250000)⟩, ⟨125, true, (2222/3125)⟩, ⟨678, true, (40571/250000)⟩, ⟨367, true, (113453/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 100, [51, 93, 22], ⟨15, true, (113071/250000)⟩⟩, ⟨.polynomial 65, [95, 11, 14], ⟨58, true, (129383/250000)⟩⟩, ⟨.polynomial 66, [95, 22, 78], ⟨17, true, (149047/500000)⟩⟩, ⟨.polynomial 67, [13, 37, 77], ⟨89, true, (21561/40000)⟩⟩, ⟨.polynomial 115, [13, 91, 86], ⟨239, true, (111663/250000)⟩⟩, ⟨.polynomial 101, [54, 93, 29], ⟨124, true, (583567/1000000)⟩⟩, ⟨.polynomial 71, [94, 50, 27], ⟨129, true, (419001/1000000)⟩⟩, ⟨.polynomial 102, [53, 15, 37], ⟨135, true, (301433/500000)⟩⟩]
def state41 : List Endpoint := [⟨135, true, (301433/500000)⟩, ⟨129, true, (419001/1000000)⟩, ⟨124, true, (583567/1000000)⟩, ⟨239, true, (111663/250000)⟩, ⟨89, true, (21561/40000)⟩, ⟨17, true, (149047/500000)⟩, ⟨58, true, (129383/250000)⟩, ⟨15, true, (113071/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 2, [16, 90, 37], ⟨139, true, (523629/1000000)⟩⟩, ⟨.polynomial 73, [16, 91, 37], ⟨369, true, (58209/125000)⟩⟩, ⟨.polynomial 3, [24, 89, 40], ⟨145, true, (103941/250000)⟩⟩, ⟨.polynomial 103, [90, 54, 40], ⟨149, true, (390711/1000000)⟩⟩, ⟨.polynomial 74, [35, 55, 40], ⟨469, true, (3859/10000)⟩⟩, ⟨.polynomial 116, [65, 42, 87], ⟨189, true, (216303/500000)⟩⟩, ⟨.polynomial 75, [20, 42, 88], ⟨689, true, (8021/20000)⟩⟩, ⟨.polynomial 104, [55, 8, 112, 104, 80], ⟨29, true, (12037/50000)⟩⟩]
def state42 : List Endpoint := [⟨29, true, (12037/50000)⟩, ⟨689, true, (8021/20000)⟩, ⟨189, true, (216303/500000)⟩, ⟨469, true, (3859/10000)⟩, ⟨149, true, (390711/1000000)⟩, ⟨145, true, (103941/250000)⟩, ⟨369, true, (58209/125000)⟩, ⟨139, true, (523629/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 5, [55, 101, 107, 102, 54], ⟨234, true, (135551/1000000)⟩⟩, ⟨.polynomial 106, [56, 71, 108, 9, 59], ⟨138, true, (150401/1000000)⟩⟩, ⟨.polynomial 76, [63, 0, 103, 10, 51], ⟨358, true, (127501/1000000)⟩⟩, ⟨.polynomial 117, [104, 10, 103, 1, 52], ⟨389, true, (137641/1000000)⟩⟩, ⟨.polynomial 6, [115, 101, 22, 105, 51], ⟨48, true, (35227/200000)⟩⟩, ⟨.polynomial 107, [4, 74, 15, 106, 54], ⟨248, true, (26567/200000)⟩⟩, ⟨.polynomial 7, [108, 103, 107, 11, 53], ⟨148, true, (621/3125)⟩⟩, ⟨.polynomial 8, [22, 113, 117, 28, 64], ⟨157, true, (44573/250000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (44573/250000)⟩, ⟨148, true, (621/3125)⟩, ⟨248, true, (26567/200000)⟩, ⟨48, true, (35227/200000)⟩, ⟨389, true, (137641/1000000)⟩, ⟨358, true, (127501/1000000)⟩, ⟨138, true, (150401/1000000)⟩, ⟨234, true, (135551/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 108, [64, 102, 23, 113, 89], ⟨59, true, (39383/200000)⟩⟩, ⟨.polynomial 109, [29, 106, 27, 6, 94], ⟨345, true, (8693/62500)⟩⟩, ⟨.polynomial 118, [24, 106, 1, 107, 97], ⟨589, true, (19259/200000)⟩⟩, ⟨.polynomial 12, [21, 110, 115, 113, 94], ⟨146, true, (18061/125000)⟩⟩, ⟨.polynomial 13, [33, 111, 116, 20, 95], ⟨156, true, (23143/125000)⟩⟩, ⟨.polynomial 80, [117, 20, 22, 112, 96], ⟨169, true, (132827/1000000)⟩⟩, ⟨.polynomial 81, [114, 108, 21, 110, 90], ⟨359, true, (133759/1000000)⟩⟩, ⟨.polynomial 119, [113, 17, 11, 60, 93], ⟨789, true, (18921/200000)⟩⟩]
def state44 : List Endpoint := [⟨789, true, (18921/200000)⟩, ⟨359, true, (133759/1000000)⟩, ⟨169, true, (132827/1000000)⟩, ⟨156, true, (23143/125000)⟩, ⟨146, true, (18061/125000)⟩, ⟨589, true, (19259/200000)⟩, ⟨345, true, (8693/62500)⟩, ⟨59, true, (39383/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨789, true, (18921/200000)⟩, ⟨359, true, (133759/1000000)⟩, ⟨169, true, (132827/1000000)⟩, ⟨156, true, (23143/125000)⟩, ⟨146, true, (18061/125000)⟩, ⟨589, true, (19259/200000)⟩, ⟨345, true, (8693/62500)⟩, ⟨59, true, (39383/200000)⟩, ⟨157, true, (44573/250000)⟩, ⟨148, true, (621/3125)⟩, ⟨248, true, (26567/200000)⟩, ⟨48, true, (35227/200000)⟩, ⟨389, true, (137641/1000000)⟩, ⟨358, true, (127501/1000000)⟩, ⟨138, true, (150401/1000000)⟩, ⟨234, true, (135551/1000000)⟩, ⟨29, true, (12037/50000)⟩, ⟨689, true, (8021/20000)⟩, ⟨469, true, (3859/10000)⟩, ⟨149, true, (390711/1000000)⟩, ⟨145, true, (103941/250000)⟩, ⟨369, true, (58209/125000)⟩, ⟨129, true, (419001/1000000)⟩, ⟨124, true, (583567/1000000)⟩, ⟨239, true, (111663/250000)⟩, ⟨89, true, (21561/40000)⟩, ⟨17, true, (149047/500000)⟩, ⟨58, true, (129383/250000)⟩, ⟨15, true, (113071/250000)⟩, ⟨49, true, (525663/1000000)⟩, ⟨14, true, (117483/250000)⟩, ⟨39, true, (650847/1000000)⟩, ⟨35, true, (164149/250000)⟩, ⟨125, true, (2222/3125)⟩, ⟨678, true, (40571/250000)⟩, ⟨78, true, (17209/62500)⟩, ⟨37, true, (193583/500000)⟩, ⟨178, false, (46797/125000)⟩, ⟨578, true, (37297/250000)⟩, ⟨457, true, (144993/1000000)⟩, ⟨478, true, (177/1600)⟩, ⟨569, true, (125127/1000000)⟩, ⟨347, true, (1631/10000)⟩, ⟨256, false, (5619/10000)⟩, ⟨567, true, (11119/100000)⟩, ⟨256, true, (206421/500000)⟩, ⟨679, true, (72883/500000)⟩, ⟨179, true, (45491/250000)⟩, ⟨135, false, (870721/1000000)⟩, ⟨128, true, (107491/250000)⟩, ⟨127, true, (77617/200000)⟩, ⟨123, true, (93139/200000)⟩, ⟨25, true, (210159/500000)⟩, ⟨27, true, (117159/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 48, 49, 51, 57, 59, 60, 61, 64, 68, 69, 71, 72, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 82, [83, 91, 76, 32, 42, 28, 69], ⟨137, true, (63739/250000)⟩⟩, ⟨.polynomial 17, [77, 28, 41, 29, 10, 92, 70], ⟨178, true, (169051/1000000)⟩⟩, ⟨.polynomial 19, [35, 91, 77, 95, 88, 92, 63], ⟨56, true, (10937/62500)⟩⟩, ⟨.polynomial 20, [78, 56, 25, 94, 89, 29, 66], ⟨79, true, (85739/500000)⟩⟩, ⟨.polynomial 21, [55, 93, 84, 20, 89, 35, 70], ⟨236, true, (72811/250000)⟩⟩, ⟨.polynomial 22, [90, 30, 77, 21, 54, 94, 71], ⟨268, true, (129791/500000)⟩⟩, ⟨.polynomial 83, [24, 100, 95, 29, 35, 91, 67], ⟨46, true, (30197/125000)⟩⟩, ⟨.polynomial 110, [53, 101, 3, 92, 96, 57, 68], ⟨67, true, (113963/1000000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (113963/1000000)⟩, ⟨46, true, (30197/125000)⟩, ⟨268, true, (129791/500000)⟩, ⟨236, true, (72811/250000)⟩, ⟨79, true, (85739/500000)⟩, ⟨56, true, (10937/62500)⟩, ⟨178, true, (169051/1000000)⟩, ⟨137, true, (63739/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 84, [25, 102, 33, 93, 97, 57, 69], ⟨68, true, (55341/250000)⟩⟩, ⟨.polynomial 85, [15, 94, 29, 4, 92, 54, 57], ⟨246, true, (363407/1000000)⟩⟩, ⟨.polynomial 24, [40, 89, 86, 41, 36, 91, 70], ⟨47, true, (245329/1000000)⟩⟩, ⟨.polynomial 25, [34, 90, 87, 35, 61, 92, 71], ⟨247, true, (130791/500000)⟩⟩, ⟨.polynomial 27, [64, 88, 99, 42, 103, 35, 71], ⟨27, true, (245557/1000000)⟩⟩, ⟨.polynomial 111, [104, 32, 87, 43, 20, 89, 72], ⟨79, true, (176203/1000000)⟩⟩, ⟨.polynomial 30, [93, 37, 98, 97, 38, 90, 72], ⟨237, true, (265423/1000000)⟩⟩, ⟨.polynomial 31, [60, 91, 59, 38, 102, 19, 74], ⟨267, true, (41821/200000)⟩⟩]
def state46 : List Endpoint := [⟨267, true, (41821/200000)⟩, ⟨237, true, (265423/1000000)⟩, ⟨79, true, (176203/1000000)⟩, ⟨27, true, (245557/1000000)⟩, ⟨247, true, (130791/500000)⟩, ⟨47, true, (245329/1000000)⟩, ⟨246, true, (363407/1000000)⟩, ⟨68, true, (55341/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 33, [90, 99, 95, 36, 17, 92, 74], ⟨357, true, (178749/1000000)⟩⟩, ⟨.polynomial 34, [63, 100, 96, 21, 38, 93, 75], ⟨367, true, (117441/500000)⟩⟩, ⟨.polynomial 112, [96, 17, 31, 94, 100, 26, 55], ⟨345, true, (139297/1000000)⟩⟩, ⟨.polynomial 36, [71, 21, 52, 108, 113, 60, 87], ⟨269, true, (202417/1000000)⟩⟩, ⟨.polynomial 88, [1, 67, 40, 99, 103, 94, 68], ⟨479, true, (120707/1000000)⟩⟩, ⟨.polynomial 113, [77, 73, 92], ⟨235, false, (705177/1000000)⟩⟩, ⟨.polynomial 89, [76, 19, 65], ⟨25, false, (300411/500000)⟩⟩, ⟨.polynomial 37, [10, 114, 110], ⟨25, true, (431557/1000000)⟩⟩]
def state47 : List Endpoint := [⟨25, true, (431557/1000000)⟩, ⟨25, false, (300411/500000)⟩, ⟨235, false, (705177/1000000)⟩, ⟨479, true, (120707/1000000)⟩, ⟨269, true, (202417/1000000)⟩, ⟨345, true, (139297/1000000)⟩, ⟨367, true, (117441/500000)⟩, ⟨357, true, (178749/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨25, true, (431557/1000000)⟩, ⟨25, false, (300411/500000)⟩, ⟨235, false, (705177/1000000)⟩, ⟨479, true, (120707/1000000)⟩, ⟨269, true, (202417/1000000)⟩, ⟨345, true, (139297/1000000)⟩, ⟨367, true, (117441/500000)⟩, ⟨357, true, (178749/1000000)⟩, ⟨267, true, (41821/200000)⟩, ⟨237, true, (265423/1000000)⟩, ⟨79, true, (176203/1000000)⟩, ⟨27, true, (245557/1000000)⟩, ⟨247, true, (130791/500000)⟩, ⟨47, true, (245329/1000000)⟩, ⟨246, true, (363407/1000000)⟩, ⟨68, true, (55341/250000)⟩, ⟨67, true, (113963/1000000)⟩, ⟨46, true, (30197/125000)⟩, ⟨268, true, (129791/500000)⟩, ⟨236, true, (72811/250000)⟩, ⟨56, true, (10937/62500)⟩, ⟨178, true, (169051/1000000)⟩, ⟨137, true, (63739/250000)⟩, ⟨789, true, (18921/200000)⟩, ⟨169, true, (132827/1000000)⟩, ⟨156, true, (23143/125000)⟩, ⟨146, true, (18061/125000)⟩, ⟨589, true, (19259/200000)⟩, ⟨157, true, (44573/250000)⟩, ⟨148, true, (621/3125)⟩, ⟨248, true, (26567/200000)⟩, ⟨48, true, (35227/200000)⟩, ⟨389, true, (137641/1000000)⟩, ⟨358, true, (127501/1000000)⟩, ⟨138, true, (150401/1000000)⟩, ⟨234, true, (135551/1000000)⟩, ⟨125, true, (2222/3125)⟩, ⟨678, true, (40571/250000)⟩, ⟨78, true, (17209/62500)⟩, ⟨37, true, (193583/500000)⟩, ⟨578, true, (37297/250000)⟩, ⟨457, true, (144993/1000000)⟩, ⟨569, true, (125127/1000000)⟩, ⟨347, true, (1631/10000)⟩, ⟨679, true, (72883/500000)⟩, ⟨179, true, (45491/250000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 57, 58, 59, 60, 62, 63, 65, 66, 70, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 90, [39, 83, 7], ⟨35, true, (131783/200000)⟩⟩, ⟨.polynomial 120, [14, 11, 4], ⟨49, true, (542239/1000000)⟩⟩, ⟨.polynomial 40, [22, 84, 27], ⟨15, true, (28321/62500)⟩⟩, ⟨.polynomial 114, [85, 19, 68], ⟨17, true, (299963/1000000)⟩⟩, ⟨.polynomial 41, [86, 19, 68], ⟨18, true, (101841/250000)⟩⟩, ⟨.polynomial 91, [87, 86, 29], ⟨19, true, (318827/1000000)⟩⟩, ⟨.polynomial 42, [44, 16, 29], ⟨89, true, (68269/125000)⟩⟩, ⟨.polynomial 43, [26, 84, 79], ⟨123, true, (119311/250000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (119311/250000)⟩, ⟨89, true, (68269/125000)⟩, ⟨19, true, (318827/1000000)⟩, ⟨18, true, (101841/250000)⟩, ⟨17, true, (299963/1000000)⟩, ⟨15, true, (28321/62500)⟩, ⟨49, true, (542239/1000000)⟩, ⟨35, true, (131783/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [17, 84, 79], ⟨239, true, (451423/1000000)⟩⟩, ⟨.polynomial 93, [23, 86, 35], ⟨124, true, (120179/200000)⟩⟩, ⟨.polynomial 46, [87, 18, 75], ⟨127, true, (79021/200000)⟩⟩, ⟨.polynomial 47, [88, 29, 75], ⟨128, true, (222791/500000)⟩⟩, ⟨.polynomial 48, [89, 16, 36], ⟨129, true, (107061/250000)⟩⟩, ⟨.polynomial 94, [20, 35, 41], ⟨135, true, (611997/1000000)⟩⟩, ⟨.polynomial 51, [36, 85, 59], ⟨139, true, (1656/3125)⟩⟩, ⟨.polynomial 95, [21, 86, 59], ⟨369, true, (29603/62500)⟩⟩]
def state49 : List Endpoint := [⟨369, true, (29603/62500)⟩, ⟨139, true, (1656/3125)⟩, ⟨135, true, (611997/1000000)⟩, ⟨129, true, (107061/250000)⟩, ⟨128, true, (222791/500000)⟩, ⟨127, true, (79021/200000)⟩, ⟨124, true, (120179/200000)⟩, ⟨239, true, (451423/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [57, 84, 44], ⟨145, true, (83257/200000)⟩⟩, ⟨.polynomial 53, [45, 57, 38], ⟨158, true, (496531/1000000)⟩⟩, ⟨.polynomial 121, [39, 63, 41], ⟨189, true, (22281/50000)⟩⟩, ⟨.polynomial 54, [56, 63, 42], ⟨689, true, (80531/200000)⟩⟩, ⟨.polynomial 56, [17], ⟨13, true, (28321/62500)⟩⟩, ⟨.polynomial 57, [4], ⟨134, false, (116743/200000)⟩⟩, ⟨.polynomial 97, [27], ⟨135, false, (860703/1000000)⟩⟩, ⟨.polynomial 97, [9], ⟨345, false, (388003/1000000)⟩⟩]
def state50 : List Endpoint := [⟨345, false, (388003/1000000)⟩, ⟨135, false, (860703/1000000)⟩, ⟨134, false, (116743/200000)⟩, ⟨13, true, (28321/62500)⟩, ⟨689, true, (80531/200000)⟩, ⟨189, true, (22281/50000)⟩, ⟨158, true, (496531/1000000)⟩, ⟨145, true, (83257/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [25, 103, 107, 35, 21, 60], ⟨157, true, (901/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 32, 108, 64, 19, 10, 92], ⟨179, true, (185413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [89, 33, 109, 65, 107, 10, 68], ⟨679, true, (147579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [89, 98, 37, 66, 112, 84, 80], ⟨127, false, (537621/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [86, 52, 109, 110, 28, 64, 106], ⟨256, true, (418461/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [87, 53, 110, 111, 112, 4, 95], ⟨567, true, (111711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [87, 102, 107, 49, 20, 105], ⟨146, true, (14693/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [88, 103, 108, 50, 43, 74, 99], ⟨467, true, (15829/125000)⟩⟩]
def state51 : List Endpoint := [⟨467, true, (15829/125000)⟩, ⟨146, true, (14693/100000)⟩, ⟨567, true, (111711/1000000)⟩, ⟨256, true, (418461/1000000)⟩, ⟨127, false, (537621/1000000)⟩, ⟨679, true, (147579/1000000)⟩, ⟨179, true, (185413/1000000)⟩, ⟨157, true, (901/5000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [89, 104, 109, 51, 68, 18], ⟨156, true, (18643/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [90, 105, 110, 52, 20, 18], ⟨169, true, (16877/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [89, 1, 111, 5, 34, 119], ⟨26, true, (11773/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [90, 2, 112, 6, 90], ⟨256, false, (5599/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [91, 3, 113, 7, 71, 41, 111], ⟨346, true, (288661/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [92, 4, 114, 8, 67, 107, 66], ⟨468, true, (38639/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [93, 13, 27, 117, 73, 43, 113], ⟨347, true, (171249/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [11, 104, 47, 116, 117, 106, 105], ⟨569, true, (5007/40000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (5007/40000)⟩, ⟨347, true, (171249/1000000)⟩, ⟨468, true, (38639/250000)⟩, ⟨346, true, (288661/1000000)⟩, ⟨256, false, (5599/10000)⟩, ⟨26, true, (11773/125000)⟩, ⟨169, true, (16877/125000)⟩, ⟨156, true, (18643/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,9, true⟩, [93, 6, 44, 117, 96, 92], ⟨369, false, (609173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 16, 63, 48, 115, 111, 70], ⟨478, true, (22991/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [94, 16, 113, 64, 47, 25, 111], ⟨457, true, (149013/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [95, 17, 114, 65, 76, 25, 70], ⟨578, true, (1269/8000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [96, 18, 115, 66, 76, 25], ⟨789, true, (97047/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [4, 18, 116, 51, 79, 109, 94], ⟨178, false, (45781/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [97, 21, 114, 3, 130, 45, 25], ⟨37, true, (39099/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [97, 21, 50, 115, 78, 42, 40], ⟨78, true, (296967/1000000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (296967/1000000)⟩, ⟨37, true, (39099/100000)⟩, ⟨178, false, (45781/125000)⟩, ⟨789, true, (97047/1000000)⟩, ⟨578, true, (1269/8000)⟩, ⟨457, true, (149013/1000000)⟩, ⟨478, true, (22991/200000)⟩, ⟨369, false, (609173/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨78, true, (296967/1000000)⟩, ⟨37, true, (39099/100000)⟩, ⟨178, false, (45781/125000)⟩, ⟨789, true, (97047/1000000)⟩, ⟨578, true, (1269/8000)⟩, ⟨457, true, (149013/1000000)⟩, ⟨478, true, (22991/200000)⟩, ⟨569, true, (5007/40000)⟩, ⟨347, true, (171249/1000000)⟩, ⟨468, true, (38639/250000)⟩, ⟨346, true, (288661/1000000)⟩, ⟨256, false, (5599/10000)⟩, ⟨26, true, (11773/125000)⟩, ⟨169, true, (16877/125000)⟩, ⟨156, true, (18643/100000)⟩, ⟨467, true, (15829/125000)⟩, ⟨146, true, (14693/100000)⟩, ⟨567, true, (111711/1000000)⟩, ⟨256, true, (418461/1000000)⟩, ⟨679, true, (147579/1000000)⟩, ⟨179, true, (185413/1000000)⟩, ⟨157, true, (901/5000)⟩, ⟨345, false, (388003/1000000)⟩, ⟨135, false, (860703/1000000)⟩, ⟨134, false, (116743/200000)⟩, ⟨689, true, (80531/200000)⟩, ⟨128, true, (222791/500000)⟩, ⟨127, true, (79021/200000)⟩, ⟨239, true, (451423/1000000)⟩, ⟨123, true, (119311/250000)⟩, ⟨17, true, (299963/1000000)⟩, ⟨49, true, (542239/1000000)⟩, ⟨25, true, (431557/1000000)⟩, ⟨25, false, (300411/500000)⟩, ⟨235, false, (705177/1000000)⟩, ⟨479, true, (120707/1000000)⟩, ⟨269, true, (202417/1000000)⟩, ⟨345, true, (139297/1000000)⟩, ⟨367, true, (117441/500000)⟩, ⟨357, true, (178749/1000000)⟩, ⟨79, true, (176203/1000000)⟩, ⟨47, true, (245329/1000000)⟩, ⟨246, true, (363407/1000000)⟩, ⟨46, true, (30197/125000)⟩, ⟨56, true, (10937/62500)⟩, ⟨178, true, (169051/1000000)⟩, ⟨137, true, (63739/250000)⟩, ⟨148, true, (621/3125)⟩, ⟨248, true, (26567/200000)⟩, ⟨358, true, (127501/1000000)⟩, ⟨234, true, (135551/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 36, 37, 39, 40, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 58, 61, 62, 65, 68, 69, 70, 77, 78, 81, 83, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [55, 20, 35, 73, 50, 29, 28], ⟨237, true, (272471/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [56, 21, 36, 74, 10, 70, 26], ⟨678, true, (85481/500000)⟩⟩, ⟨.polynomial 61, [19, 72], ⟨125, true, (711561/1000000)⟩⟩, ⟨.polynomial 62, [4, 91, 42], ⟨35, true, (662739/1000000)⟩⟩, ⟨.polynomial 0, [5, 44, 80], ⟨39, true, (660193/1000000)⟩⟩, ⟨.polynomial 63, [46, 93, 10], ⟨45, true, (243671/500000)⟩⟩, ⟨.polynomial 99, [49, 93, 22], ⟨14, true, (240753/500000)⟩⟩, ⟨.polynomial 100, [51, 94, 21], ⟨15, true, (227211/500000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (227211/500000)⟩, ⟨14, true, (240753/500000)⟩, ⟨45, true, (243671/500000)⟩, ⟨39, true, (660193/1000000)⟩, ⟨35, true, (662739/1000000)⟩, ⟨125, true, (711561/1000000)⟩, ⟨678, true, (85481/500000)⟩, ⟨237, true, (272471/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 65, [96, 8, 12], ⟨58, true, (34287/62500)⟩⟩, ⟨.polynomial 67, [9, 49, 12], ⟨89, true, (570217/1000000)⟩⟩, ⟨.polynomial 115, [9, 91, 86], ⟨239, true, (458471/1000000)⟩⟩, ⟨.polynomial 101, [53, 93, 27], ⟨124, true, (603337/1000000)⟩⟩, ⟨.polynomial 71, [94, 48, 25], ⟨129, true, (430433/1000000)⟩⟩, ⟨.polynomial 102, [52, 59, 34], ⟨135, true, (122781/200000)⟩⟩, ⟨.polynomial 2, [60, 90, 34], ⟨139, true, (533369/1000000)⟩⟩, ⟨.polynomial 73, [53, 91, 34], ⟨369, true, (475461/1000000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (475461/1000000)⟩, ⟨139, true, (533369/1000000)⟩, ⟨135, true, (122781/200000)⟩, ⟨129, true, (430433/1000000)⟩, ⟨124, true, (603337/1000000)⟩, ⟨239, true, (458471/1000000)⟩, ⟨89, true, (570217/1000000)⟩, ⟨58, true, (34287/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 3, [21, 89, 37], ⟨145, true, (422213/1000000)⟩⟩, ⟨.polynomial 122, [22, 32, 34], ⟨456, true, (96839/250000)⟩⟩, ⟨.polynomial 103, [91, 53, 38], ⟨149, true, (4989/12500)⟩⟩, ⟨.polynomial 74, [34, 54, 38], ⟨469, true, (197459/500000)⟩⟩, ⟨.polynomial 123, [41, 24, 65], ⟨158, true, (126969/250000)⟩⟩, ⟨.polynomial 116, [66, 41, 24], ⟨189, true, (451511/1000000)⟩⟩, ⟨.polynomial 75, [20, 41, 25], ⟨689, true, (103897/250000)⟩⟩, ⟨.polynomial 104, [55, 10, 113, 106, 83], ⟨29, true, (252229/1000000)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (252229/1000000)⟩, ⟨689, true, (103897/250000)⟩, ⟨189, true, (451511/1000000)⟩, ⟨158, true, (126969/250000)⟩, ⟨469, true, (197459/500000)⟩, ⟨149, true, (4989/12500)⟩, ⟨456, true, (96839/250000)⟩, ⟨145, true, (422213/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 124, [53, 72, 109, 12, 83], ⟨234, true, (142381/1000000)⟩⟩, ⟨.polynomial 125, [116, 74, 21, 110, 59], ⟨38, true, (52109/500000)⟩⟩, ⟨.polynomial 106, [55, 75, 111, 12, 60], ⟨138, true, (167251/1000000)⟩⟩, ⟨.polynomial 76, [64, 0, 106, 13, 51], ⟨358, true, (68861/500000)⟩⟩, ⟨.polynomial 117, [107, 13, 106, 1, 52], ⟨389, true, (147499/1000000)⟩⟩, ⟨.polynomial 6, [118, 104, 23, 108, 51], ⟨48, true, (23077/125000)⟩⟩, ⟨.polynomial 107, [5, 77, 18, 109, 54], ⟨248, true, (72299/500000)⟩⟩, ⟨.polynomial 7, [111, 106, 110, 14, 53], ⟨148, true, (207099/1000000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (207099/1000000)⟩, ⟨248, true, (72299/500000)⟩, ⟨48, true, (23077/125000)⟩, ⟨389, true, (147499/1000000)⟩, ⟨358, true, (68861/500000)⟩, ⟨138, true, (167251/1000000)⟩, ⟨38, true, (52109/500000)⟩, ⟨234, true, (142381/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 126, [42, 107, 111, 14, 54], ⟨468, true, (162033/1000000)⟩⟩, ⟨.polynomial 8, [25, 117, 121, 30, 66], ⟨157, true, (564/3125)⟩⟩, ⟨.polynomial 108, [66, 106, 26, 117, 94], ⟨59, true, (198871/1000000)⟩⟩, ⟨.polynomial 109, [31, 110, 29, 7, 99], ⟨345, true, (73447/500000)⟩⟩, ⟨.polynomial 118, [27, 110, 1, 111, 102], ⟨589, true, (20149/200000)⟩⟩, ⟨.polynomial 12, [25, 114, 119, 117, 99], ⟨146, true, (73637/500000)⟩⟩, ⟨.polynomial 13, [35, 115, 120, 24, 100], ⟨156, true, (186773/1000000)⟩⟩, ⟨.polynomial 80, [121, 24, 26, 116, 101], ⟨169, true, (13581/100000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (13581/100000)⟩, ⟨156, true, (186773/1000000)⟩, ⟨146, true, (73637/500000)⟩, ⟨589, true, (20149/200000)⟩, ⟨345, true, (73447/500000)⟩, ⟨59, true, (198871/1000000)⟩, ⟨157, true, (564/3125)⟩, ⟨468, true, (162033/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨169, true, (13581/100000)⟩, ⟨156, true, (186773/1000000)⟩, ⟨146, true, (73637/500000)⟩, ⟨589, true, (20149/200000)⟩, ⟨345, true, (73447/500000)⟩, ⟨59, true, (198871/1000000)⟩, ⟨157, true, (564/3125)⟩, ⟨468, true, (162033/1000000)⟩, ⟨148, true, (207099/1000000)⟩, ⟨248, true, (72299/500000)⟩, ⟨48, true, (23077/125000)⟩, ⟨389, true, (147499/1000000)⟩, ⟨358, true, (68861/500000)⟩, ⟨138, true, (167251/1000000)⟩, ⟨38, true, (52109/500000)⟩, ⟨234, true, (142381/1000000)⟩, ⟨29, true, (252229/1000000)⟩, ⟨689, true, (103897/250000)⟩, ⟨189, true, (451511/1000000)⟩, ⟨158, true, (126969/250000)⟩, ⟨469, true, (197459/500000)⟩, ⟨149, true, (4989/12500)⟩, ⟨145, true, (422213/1000000)⟩, ⟨369, true, (475461/1000000)⟩, ⟨139, true, (533369/1000000)⟩, ⟨124, true, (603337/1000000)⟩, ⟨239, true, (458471/1000000)⟩, ⟨89, true, (570217/1000000)⟩, ⟨58, true, (34287/62500)⟩, ⟨15, true, (227211/500000)⟩, ⟨14, true, (240753/500000)⟩, ⟨39, true, (660193/1000000)⟩, ⟨35, true, (662739/1000000)⟩, ⟨125, true, (711561/1000000)⟩, ⟨678, true, (85481/500000)⟩, ⟨78, true, (296967/1000000)⟩, ⟨37, true, (39099/100000)⟩, ⟨178, false, (45781/125000)⟩, ⟨578, true, (1269/8000)⟩, ⟨457, true, (149013/1000000)⟩, ⟨478, true, (22991/200000)⟩, ⟨569, true, (5007/40000)⟩, ⟨347, true, (171249/1000000)⟩, ⟨256, false, (5599/10000)⟩, ⟨26, true, (11773/125000)⟩, ⟨567, true, (111711/1000000)⟩, ⟨256, true, (418461/1000000)⟩, ⟨679, true, (147579/1000000)⟩, ⟨179, true, (185413/1000000)⟩, ⟨135, false, (860703/1000000)⟩, ⟨128, true, (222791/500000)⟩, ⟨127, true, (79021/200000)⟩, ⟨123, true, (119311/250000)⟩, ⟨17, true, (299963/1000000)⟩, ⟨49, true, (542239/1000000)⟩, ⟨25, true, (431557/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 51, 52, 57, 58, 59, 60, 63, 66, 67, 69, 70, 71, 72, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 127, [81, 18, 13, 0, 62], ⟨168, true, (3751/40000)⟩⟩, ⟨.polynomial 81, [83, 77, 25, 79, 61], ⟨359, true, (27103/200000)⟩⟩, ⟨.polynomial 82, [86, 94, 79, 34, 44, 31, 73], ⟨137, true, (261657/1000000)⟩⟩, ⟨.polynomial 17, [80, 31, 43, 32, 11, 95, 74], ⟨178, true, (177561/1000000)⟩⟩, ⟨.polynomial 19, [37, 94, 80, 48, 91, 95, 67], ⟨56, true, (43817/250000)⟩⟩, ⟨.polynomial 21, [57, 95, 86, 21, 91, 36, 73], ⟨236, true, (298193/1000000)⟩⟩, ⟨.polynomial 22, [92, 33, 5, 22, 56, 96, 74], ⟨268, true, (272543/1000000)⟩⟩, ⟨.polynomial 83, [27, 101, 97, 32, 61, 93, 70], ⟨46, true, (124453/500000)⟩⟩]
def state59 : List Endpoint := [⟨46, true, (124453/500000)⟩, ⟨268, true, (272543/1000000)⟩, ⟨236, true, (298193/1000000)⟩, ⟨56, true, (43817/250000)⟩, ⟨178, true, (177561/1000000)⟩, ⟨137, true, (261657/1000000)⟩, ⟨359, true, (27103/200000)⟩, ⟨168, true, (3751/40000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 84, [25, 102, 35, 94, 98, 58, 71], ⟨68, true, (231277/1000000)⟩⟩, ⟨.polynomial 85, [13, 95, 31, 3, 93, 55, 58], ⟨246, true, (75391/200000)⟩⟩, ⟨.polynomial 24, [40, 90, 87, 41, 63, 92, 72], ⟨47, true, (12437/50000)⟩⟩, ⟨.polynomial 25, [36, 91, 88, 37, 62, 93, 73], ⟨247, true, (268059/1000000)⟩⟩, ⟨.polynomial 27, [67, 89, 100, 42, 104, 37, 73], ⟨27, true, (63163/250000)⟩⟩, ⟨.polynomial 111, [105, 34, 88, 43, 18, 90, 74], ⟨79, true, (89929/500000)⟩⟩, ⟨.polynomial 31, [60, 91, 59, 39, 102, 16, 75], ⟨267, true, (215007/1000000)⟩⟩, ⟨.polynomial 33, [90, 99, 95, 37, 13, 92, 75], ⟨357, true, (45057/250000)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (45057/250000)⟩, ⟨267, true, (215007/1000000)⟩, ⟨79, true, (89929/500000)⟩, ⟨27, true, (63163/250000)⟩, ⟨247, true, (268059/1000000)⟩, ⟨47, true, (12437/50000)⟩, ⟨246, true, (75391/200000)⟩, ⟨68, true, (231277/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 34, [63, 100, 96, 18, 39, 93, 76], ⟨367, true, (238703/1000000)⟩⟩, ⟨.polynomial 128, [31, 17, 28, 108, 44, 98, 89], ⟨168, true, (24097/250000)⟩⟩, ⟨.polynomial 112, [97, 15, 30, 95, 101, 24, 55], ⟨345, true, (147241/1000000)⟩⟩, ⟨.polynomial 36, [74, 19, 52, 109, 113, 60, 89], ⟨269, true, (206709/1000000)⟩⟩, ⟨.polynomial 88, [1, 68, 42, 100, 104, 95, 69], ⟨479, true, (62539/500000)⟩⟩, ⟨.polynomial 129, [40, 101, 34, 96, 33, 69, 70], ⟨789, true, (12827/125000)⟩⟩, ⟨.polynomial 113, [80, 77, 95], ⟨235, false, (346969/500000)⟩⟩, ⟨.polynomial 130, [78, 80, 88], ⟨15, false, (656773/1000000)⟩⟩]
def state61 : List Endpoint := [⟨15, false, (656773/1000000)⟩, ⟨235, false, (346969/500000)⟩, ⟨789, true, (12827/125000)⟩, ⟨479, true, (62539/500000)⟩, ⟨269, true, (206709/1000000)⟩, ⟨345, true, (147241/1000000)⟩, ⟨168, true, (24097/250000)⟩, ⟨367, true, (238703/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨15, false, (656773/1000000)⟩, ⟨235, false, (346969/500000)⟩, ⟨789, true, (12827/125000)⟩, ⟨479, true, (62539/500000)⟩, ⟨269, true, (206709/1000000)⟩, ⟨345, true, (147241/1000000)⟩, ⟨168, true, (24097/250000)⟩, ⟨367, true, (238703/1000000)⟩, ⟨357, true, (45057/250000)⟩, ⟨267, true, (215007/1000000)⟩, ⟨79, true, (89929/500000)⟩, ⟨27, true, (63163/250000)⟩, ⟨247, true, (268059/1000000)⟩, ⟨47, true, (12437/50000)⟩, ⟨246, true, (75391/200000)⟩, ⟨68, true, (231277/1000000)⟩, ⟨46, true, (124453/500000)⟩, ⟨268, true, (272543/1000000)⟩, ⟨236, true, (298193/1000000)⟩, ⟨56, true, (43817/250000)⟩, ⟨178, true, (177561/1000000)⟩, ⟨137, true, (261657/1000000)⟩, ⟨169, true, (13581/100000)⟩, ⟨156, true, (186773/1000000)⟩, ⟨146, true, (73637/500000)⟩, ⟨589, true, (20149/200000)⟩, ⟨157, true, (564/3125)⟩, ⟨468, true, (162033/1000000)⟩, ⟨148, true, (207099/1000000)⟩, ⟨248, true, (72299/500000)⟩, ⟨48, true, (23077/125000)⟩, ⟨389, true, (147499/1000000)⟩, ⟨358, true, (68861/500000)⟩, ⟨138, true, (167251/1000000)⟩, ⟨234, true, (142381/1000000)⟩, ⟨239, true, (458471/1000000)⟩, ⟨125, true, (711561/1000000)⟩, ⟨678, true, (85481/500000)⟩, ⟨78, true, (296967/1000000)⟩, ⟨37, true, (39099/100000)⟩, ⟨578, true, (1269/8000)⟩, ⟨457, true, (149013/1000000)⟩, ⟨569, true, (5007/40000)⟩, ⟨347, true, (171249/1000000)⟩, ⟨256, false, (5599/10000)⟩, ⟨679, true, (147579/1000000)⟩, ⟨179, true, (185413/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 39, 50, 57, 58, 59, 60, 62, 63, 65, 66, 67, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 89, [47, 19, 44], ⟨25, false, (299273/500000)⟩⟩, ⟨.polynomial 37, [12, 83, 79], ⟨25, true, (109663/250000)⟩⟩, ⟨.polynomial 90, [41, 84, 10], ⟨35, true, (332109/500000)⟩⟩, ⟨.polynomial 120, [16, 13, 6], ⟨49, true, (138419/250000)⟩⟩, ⟨.polynomial 40, [23, 85, 27], ⟨15, true, (455041/1000000)⟩⟩, ⟨.polynomial 41, [86, 20, 11], ⟨18, true, (84133/200000)⟩⟩, ⟨.polynomial 91, [87, 86, 28], ⟨19, true, (32181/100000)⟩⟩, ⟨.polynomial 42, [45, 17, 9], ⟨89, true, (579441/1000000)⟩⟩]
def state62 : List Endpoint := [⟨89, true, (579441/1000000)⟩, ⟨19, true, (32181/100000)⟩, ⟨18, true, (84133/200000)⟩, ⟨15, true, (455041/1000000)⟩, ⟨49, true, (138419/250000)⟩, ⟨35, true, (332109/500000)⟩, ⟨25, true, (109663/250000)⟩, ⟨25, false, (299273/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 43, [26, 84, 79], ⟨123, true, (484193/1000000)⟩⟩, ⟨.polynomial 93, [23, 85, 33], ⟨124, true, (617229/1000000)⟩⟩, ⟨.polynomial 46, [86, 19, 74], ⟨127, true, (401007/1000000)⟩⟩, ⟨.polynomial 47, [87, 28, 17], ⟨128, true, (461931/1000000)⟩⟩, ⟨.polynomial 48, [88, 16, 34], ⟨129, true, (435519/1000000)⟩⟩, ⟨.polynomial 94, [21, 34, 39], ⟨135, true, (124473/200000)⟩⟩, ⟨.polynomial 51, [35, 84, 60], ⟨139, true, (54007/100000)⟩⟩, ⟨.polynomial 95, [22, 85, 60], ⟨369, true, (239641/500000)⟩⟩]
def state63 : List Endpoint := [⟨369, true, (239641/500000)⟩, ⟨139, true, (54007/100000)⟩, ⟨135, true, (124473/200000)⟩, ⟨129, true, (435519/1000000)⟩, ⟨128, true, (461931/1000000)⟩, ⟨127, true, (401007/1000000)⟩, ⟨124, true, (617229/1000000)⟩, ⟨123, true, (484193/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 52, [57, 83, 42], ⟨145, true, (422493/1000000)⟩⟩, ⟨.polynomial 53, [43, 57, 37], ⟨158, true, (258333/500000)⟩⟩, ⟨.polynomial 121, [38, 64, 20], ⟨189, true, (46559/100000)⟩⟩, ⟨.polynomial 54, [56, 64, 21], ⟨689, true, (421157/1000000)⟩⟩, ⟨.polynomial 56, [15], ⟨13, true, (455041/1000000)⟩⟩, ⟨.polynomial 57, [4], ⟨134, false, (577507/1000000)⟩⟩, ⟨.polynomial 97, [27], ⟨135, false, (852759/1000000)⟩⟩, ⟨.polynomial 97, [9], ⟨345, false, (75527/200000)⟩⟩]
def state64 : List Endpoint := [⟨345, false, (75527/200000)⟩, ⟨135, false, (852759/1000000)⟩, ⟨134, false, (577507/1000000)⟩, ⟨13, true, (455041/1000000)⟩, ⟨689, true, (421157/1000000)⟩, ⟨189, true, (46559/100000)⟩, ⟨158, true, (258333/500000)⟩, ⟨145, true, (422493/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [23, 102, 106, 35, 19, 60], ⟨157, true, (90631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 33, 107, 64, 18, 10, 91], ⟨179, true, (46871/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [89, 34, 108, 65, 106, 10, 68], ⟨679, true, (148339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [89, 97, 37, 66, 111, 85, 81], ⟨127, false, (537237/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [87, 50, 108, 109, 26, 64, 105], ⟨256, true, (210923/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [88, 51, 109, 110, 111, 4, 94], ⟨567, true, (111939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [88, 101, 106, 48, 20, 104], ⟨146, true, (9327/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [89, 102, 107, 49, 43, 74, 98], ⟨467, true, (128693/1000000)⟩⟩]
def state65 : List Endpoint := [⟨467, true, (128693/1000000)⟩, ⟨146, true, (9327/62500)⟩, ⟨567, true, (111939/1000000)⟩, ⟨256, true, (210923/500000)⟩, ⟨127, false, (537237/1000000)⟩, ⟨679, true, (148339/1000000)⟩, ⟨179, true, (46871/250000)⟩, ⟨157, true, (90631/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [90, 103, 108, 50, 68, 18], ⟨156, true, (37593/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [91, 104, 109, 51, 22, 54], ⟨167, true, (1459/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [92, 105, 110, 52, 21, 19], ⟨169, true, (137471/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [91, 2, 111, 6, 33, 119], ⟨26, true, (19069/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [92, 3, 112, 7, 92], ⟨256, false, (111673/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [93, 4, 113, 8, 71, 42, 111], ⟨346, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [94, 13, 27, 116, 72, 43, 112], ⟨347, true, (177881/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [11, 5, 48, 115, 116, 105, 104], ⟨569, true, (7833/62500)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (7833/62500)⟩, ⟨347, true, (177881/1000000)⟩, ⟨346, true, (293417/1000000)⟩, ⟨256, false, (111673/200000)⟩, ⟨26, true, (19069/200000)⟩, ⟨169, true, (137471/1000000)⟩, ⟨167, true, (1459/15625)⟩, ⟨156, true, (37593/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,9, true⟩, [94, 5, 44, 116, 97, 93], ⟨369, false, (608703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 16, 62, 49, 114, 110, 69], ⟨478, true, (58557/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [95, 16, 112, 63, 47, 25, 110], ⟨457, true, (38037/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [96, 17, 113, 64, 75, 25, 68], ⟨578, true, (166851/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [97, 18, 114, 65, 75, 25], ⟨789, true, (102831/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [4, 18, 115, 52, 78, 51, 95], ⟨178, false, (360327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [98, 21, 113, 3, 129, 43, 25], ⟨37, true, (393349/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [98, 21, 50, 114, 77, 41, 39], ⟨78, true, (313049/1000000)⟩⟩]
def state67 : List Endpoint := [⟨78, true, (313049/1000000)⟩, ⟨37, true, (393349/1000000)⟩, ⟨178, false, (360327/1000000)⟩, ⟨789, true, (102831/1000000)⟩, ⟨578, true, (166851/1000000)⟩, ⟨457, true, (38037/250000)⟩, ⟨478, true, (58557/500000)⟩, ⟨369, false, (608703/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨78, true, (313049/1000000)⟩, ⟨37, true, (393349/1000000)⟩, ⟨178, false, (360327/1000000)⟩, ⟨789, true, (102831/1000000)⟩, ⟨578, true, (166851/1000000)⟩, ⟨457, true, (38037/250000)⟩, ⟨478, true, (58557/500000)⟩, ⟨569, true, (7833/62500)⟩, ⟨347, true, (177881/1000000)⟩, ⟨346, true, (293417/1000000)⟩, ⟨256, false, (111673/200000)⟩, ⟨26, true, (19069/200000)⟩, ⟨169, true, (137471/1000000)⟩, ⟨167, true, (1459/15625)⟩, ⟨156, true, (37593/200000)⟩, ⟨467, true, (128693/1000000)⟩, ⟨146, true, (9327/62500)⟩, ⟨567, true, (111939/1000000)⟩, ⟨256, true, (210923/500000)⟩, ⟨679, true, (148339/1000000)⟩, ⟨179, true, (46871/250000)⟩, ⟨157, true, (90631/500000)⟩, ⟨345, false, (75527/200000)⟩, ⟨135, false, (852759/1000000)⟩, ⟨134, false, (577507/1000000)⟩, ⟨13, true, (455041/1000000)⟩, ⟨689, true, (421157/1000000)⟩, ⟨128, true, (461931/1000000)⟩, ⟨123, true, (484193/1000000)⟩, ⟨49, true, (138419/250000)⟩, ⟨25, true, (109663/250000)⟩, ⟨25, false, (299273/500000)⟩, ⟨15, false, (656773/1000000)⟩, ⟨235, false, (346969/500000)⟩, ⟨479, true, (62539/500000)⟩, ⟨269, true, (206709/1000000)⟩, ⟨345, true, (147241/1000000)⟩, ⟨168, true, (24097/250000)⟩, ⟨367, true, (238703/1000000)⟩, ⟨357, true, (45057/250000)⟩, ⟨267, true, (215007/1000000)⟩, ⟨79, true, (89929/500000)⟩, ⟨47, true, (12437/50000)⟩, ⟨246, true, (75391/200000)⟩, ⟨46, true, (124453/500000)⟩, ⟨56, true, (43817/250000)⟩, ⟨178, true, (177561/1000000)⟩, ⟨137, true, (261657/1000000)⟩, ⟨468, true, (162033/1000000)⟩, ⟨148, true, (207099/1000000)⟩, ⟨248, true, (72299/500000)⟩, ⟨358, true, (68861/500000)⟩, ⟨234, true, (142381/1000000)⟩, ⟨239, true, (458471/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 36, 39, 44, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 64, 67, 68, 69, 75, 76, 77, 80, 82, 83, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [58, 20, 34, 73, 52, 28, 53], ⟨237, true, (56453/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 21, 35, 74, 49, 38, 27], ⟨678, true, (22351/125000)⟩⟩, ⟨.polynomial 61, [19, 15], ⟨125, true, (142433/200000)⟩⟩, ⟨.polynomial 62, [4, 91, 42], ⟨35, true, (666577/1000000)⟩⟩, ⟨.polynomial 0, [5, 45, 80], ⟨39, true, (666207/1000000)⟩⟩, ⟨.polynomial 63, [47, 93, 10], ⟨45, true, (7717/15625)⟩⟩, ⟨.polynomial 99, [50, 93, 22], ⟨14, true, (245569/500000)⟩⟩, ⟨.polynomial 100, [52, 94, 21], ⟨15, true, (456233/1000000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (456233/1000000)⟩, ⟨14, true, (245569/500000)⟩, ⟨45, true, (7717/15625)⟩, ⟨39, true, (666207/1000000)⟩, ⟨35, true, (666577/1000000)⟩, ⟨125, true, (142433/200000)⟩, ⟨678, true, (22351/125000)⟩, ⟨237, true, (56453/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 65, [96, 8, 12], ⟨58, true, (5729/10000)⟩⟩, ⟨.polynomial 1, [96, 95, 21], ⟨19, true, (323471/1000000)⟩⟩, ⟨.polynomial 67, [10, 51, 13], ⟨89, true, (297869/500000)⟩⟩, ⟨.polynomial 115, [10, 92, 87], ⟨239, true, (93653/200000)⟩⟩, ⟨.polynomial 101, [55, 94, 28], ⟨124, true, (619187/1000000)⟩⟩, ⟨.polynomial 69, [95, 53, 26], ⟨127, true, (401383/1000000)⟩⟩, ⟨.polynomial 71, [96, 49, 26], ⟨129, true, (21859/50000)⟩⟩, ⟨.polynomial 102, [54, 62, 36], ⟨135, true, (623147/1000000)⟩⟩]
def state69 : List Endpoint := [⟨135, true, (623147/1000000)⟩, ⟨129, true, (21859/50000)⟩, ⟨127, true, (401383/1000000)⟩, ⟨124, true, (619187/1000000)⟩, ⟨239, true, (93653/200000)⟩, ⟨89, true, (297869/500000)⟩, ⟨19, true, (323471/1000000)⟩, ⟨58, true, (5729/10000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 2, [63, 92, 36], ⟨139, true, (542141/1000000)⟩⟩, ⟨.polynomial 73, [55, 93, 36], ⟨369, true, (240021/500000)⟩⟩, ⟨.polynomial 3, [23, 91, 39], ⟨145, true, (42641/100000)⟩⟩, ⟨.polynomial 122, [24, 34, 36], ⟨456, true, (19639/50000)⟩⟩, ⟨.polynomial 103, [93, 54, 40], ⟨149, true, (202781/500000)⟩⟩, ⟨.polynomial 74, [36, 55, 40], ⟨469, true, (40211/100000)⟩⟩, ⟨.polynomial 123, [43, 26, 68], ⟨158, true, (262837/500000)⟩⟩, ⟨.polynomial 75, [21, 42, 26], ⟨689, true, (214989/500000)⟩⟩]
def state70 : List Endpoint := [⟨689, true, (214989/500000)⟩, ⟨158, true, (262837/500000)⟩, ⟨469, true, (40211/100000)⟩, ⟨149, true, (202781/500000)⟩, ⟨456, true, (19639/50000)⟩, ⟨145, true, (42641/100000)⟩, ⟨369, true, (240021/500000)⟩, ⟨139, true, (542141/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 104, [54, 9, 114, 107, 87], ⟨29, true, (259393/1000000)⟩⟩, ⟨.polynomial 124, [53, 75, 110, 12, 87], ⟨234, true, (152023/1000000)⟩⟩, ⟨.polynomial 125, [117, 77, 22, 111, 59], ⟨38, true, (10779/100000)⟩⟩, ⟨.polynomial 106, [55, 78, 112, 11, 60], ⟨138, true, (179607/1000000)⟩⟩, ⟨.polynomial 76, [64, 0, 107, 12, 52], ⟨358, true, (73071/500000)⟩⟩, ⟨.polynomial 117, [108, 12, 107, 1, 53], ⟨389, true, (77583/500000)⟩⟩, ⟨.polynomial 6, [119, 105, 24, 109, 52], ⟨48, true, (2989/15625)⟩⟩, ⟨.polynomial 107, [5, 80, 18, 110, 55], ⟨248, true, (38557/250000)⟩⟩]
def state71 : List Endpoint := [⟨248, true, (38557/250000)⟩, ⟨48, true, (2989/15625)⟩, ⟨389, true, (77583/500000)⟩, ⟨358, true, (73071/500000)⟩, ⟨138, true, (179607/1000000)⟩, ⟨38, true, (10779/100000)⟩, ⟨234, true, (152023/1000000)⟩, ⟨29, true, (259393/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 7, [112, 107, 111, 13, 54], ⟨148, true, (106909/500000)⟩⟩, ⟨.polynomial 126, [42, 108, 112, 13, 55], ⟨468, true, (168989/1000000)⟩⟩, ⟨.polynomial 8, [26, 118, 122, 31, 65], ⟨157, true, (181541/1000000)⟩⟩, ⟨.polynomial 108, [65, 107, 27, 118, 98], ⟨59, true, (200259/1000000)⟩⟩, ⟨.polynomial 109, [32, 111, 30, 7, 103], ⟨345, true, (6123/40000)⟩⟩, ⟨.polynomial 118, [28, 111, 1, 112, 105], ⟨589, true, (6513/62500)⟩⟩, ⟨.polynomial 12, [25, 115, 120, 118, 103], ⟨146, true, (37377/250000)⟩⟩, ⟨.polynomial 13, [36, 116, 121, 23, 104], ⟨156, true, (588/3125)⟩⟩]
def state72 : List Endpoint := [⟨156, true, (588/3125)⟩, ⟨146, true, (37377/250000)⟩, ⟨589, true, (6513/62500)⟩, ⟨345, true, (6123/40000)⟩, ⟨59, true, (200259/1000000)⟩, ⟨157, true, (181541/1000000)⟩, ⟨468, true, (168989/1000000)⟩, ⟨148, true, (106909/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨156, true, (588/3125)⟩, ⟨146, true, (37377/250000)⟩, ⟨589, true, (6513/62500)⟩, ⟨345, true, (6123/40000)⟩, ⟨59, true, (200259/1000000)⟩, ⟨157, true, (181541/1000000)⟩, ⟨468, true, (168989/1000000)⟩, ⟨148, true, (106909/500000)⟩, ⟨248, true, (38557/250000)⟩, ⟨48, true, (2989/15625)⟩, ⟨389, true, (77583/500000)⟩, ⟨358, true, (73071/500000)⟩, ⟨138, true, (179607/1000000)⟩, ⟨38, true, (10779/100000)⟩, ⟨234, true, (152023/1000000)⟩, ⟨29, true, (259393/1000000)⟩, ⟨689, true, (214989/500000)⟩, ⟨158, true, (262837/500000)⟩, ⟨469, true, (40211/100000)⟩, ⟨149, true, (202781/500000)⟩, ⟨145, true, (42641/100000)⟩, ⟨369, true, (240021/500000)⟩, ⟨139, true, (542141/1000000)⟩, ⟨129, true, (21859/50000)⟩, ⟨127, true, (401383/1000000)⟩, ⟨124, true, (619187/1000000)⟩, ⟨239, true, (93653/200000)⟩, ⟨89, true, (297869/500000)⟩, ⟨19, true, (323471/1000000)⟩, ⟨58, true, (5729/10000)⟩, ⟨15, true, (456233/1000000)⟩, ⟨14, true, (245569/500000)⟩, ⟨39, true, (666207/1000000)⟩, ⟨35, true, (666577/1000000)⟩, ⟨125, true, (142433/200000)⟩, ⟨678, true, (22351/125000)⟩, ⟨78, true, (313049/1000000)⟩, ⟨37, true, (393349/1000000)⟩, ⟨178, false, (360327/1000000)⟩, ⟨578, true, (166851/1000000)⟩, ⟨457, true, (38037/250000)⟩, ⟨478, true, (58557/500000)⟩, ⟨569, true, (7833/62500)⟩, ⟨347, true, (177881/1000000)⟩, ⟨256, false, (111673/200000)⟩, ⟨26, true, (19069/200000)⟩, ⟨567, true, (111939/1000000)⟩, ⟨256, true, (210923/500000)⟩, ⟨679, true, (148339/1000000)⟩, ⟨179, true, (46871/250000)⟩, ⟨135, false, (852759/1000000)⟩, ⟨13, true, (455041/1000000)⟩, ⟨128, true, (461931/1000000)⟩, ⟨123, true, (484193/1000000)⟩, ⟨49, true, (138419/250000)⟩, ⟨25, true, (109663/250000)⟩, ⟨15, false, (656773/1000000)⟩, ⟨479, true, (62539/500000)⟩, ⟨137, true, (261657/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 50, 51, 57, 58, 59, 60, 63, 65, 67, 68, 69, 70, 72, 74, 87, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 131, [87, 58, 24, 82, 70], ⟨167, true, (93429/1000000)⟩⟩, ⟨.polynomial 80, [88, 23, 24, 83, 71], ⟨169, true, (137997/1000000)⟩⟩, ⟨.polynomial 81, [85, 79, 24, 81, 65], ⟨359, true, (137097/1000000)⟩⟩, ⟨.polynomial 82, [88, 96, 81, 36, 46, 33, 76], ⟨137, true, (4172/15625)⟩⟩, ⟨.polynomial 17, [82, 33, 45, 34, 11, 97, 77], ⟨178, true, (11467/62500)⟩⟩, ⟨.polynomial 19, [39, 96, 82, 50, 93, 97, 71], ⟨56, true, (175553/1000000)⟩⟩, ⟨.polynomial 21, [59, 97, 88, 21, 93, 38, 77], ⟨236, true, (18907/62500)⟩⟩, ⟨.polynomial 83, [25, 102, 98, 32, 61, 94, 73], ⟨46, true, (254477/1000000)⟩⟩]
def state73 : List Endpoint := [⟨46, true, (254477/1000000)⟩, ⟨236, true, (18907/62500)⟩, ⟨56, true, (175553/1000000)⟩, ⟨178, true, (11467/62500)⟩, ⟨137, true, (4172/15625)⟩, ⟨359, true, (137097/1000000)⟩, ⟨169, true, (137997/1000000)⟩, ⟨167, true, (93429/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 84, [24, 103, 35, 95, 99, 60, 74], ⟨68, true, (240367/1000000)⟩⟩, ⟨.polynomial 85, [12, 96, 29, 2, 94, 56, 59], ⟨246, true, (193261/500000)⟩⟩, ⟨.polynomial 132, [27, 3, 22, 57, 21, 97, 60], ⟨268, true, (145633/500000)⟩⟩, ⟨.polynomial 25, [36, 92, 89, 37, 35, 94, 76], ⟨247, true, (273501/1000000)⟩⟩, ⟨.polynomial 27, [67, 90, 101, 43, 105, 37, 76], ⟨27, true, (1613/6250)⟩⟩, ⟨.polynomial 111, [106, 32, 89, 44, 17, 91, 77], ⟨79, true, (182767/1000000)⟩⟩, ⟨.polynomial 31, [61, 92, 60, 39, 103, 15, 78], ⟨267, true, (27421/125000)⟩⟩, ⟨.polynomial 33, [91, 100, 96, 35, 12, 93, 78], ⟨357, true, (18127/100000)⟩⟩]
def state74 : List Endpoint := [⟨357, true, (18127/100000)⟩, ⟨267, true, (27421/125000)⟩, ⟨79, true, (182767/1000000)⟩, ⟨27, true, (1613/6250)⟩, ⟨247, true, (273501/1000000)⟩, ⟨268, true, (145633/500000)⟩, ⟨246, true, (193261/500000)⟩, ⟨68, true, (240367/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 34, [64, 101, 97, 17, 37, 94, 79], ⟨367, true, (120291/500000)⟩⟩, ⟨.polynomial 133, [68, 74, 45, 60, 49, 95, 82], ⟨47, true, (255669/1000000)⟩⟩, ⟨.polynomial 128, [31, 16, 28, 110, 45, 100, 92], ⟨168, true, (25231/250000)⟩⟩, ⟨.polynomial 112, [99, 15, 30, 97, 103, 24, 57], ⟨345, true, (153489/1000000)⟩⟩, ⟨.polynomial 36, [75, 18, 54, 111, 115, 62, 76], ⟨269, true, (210757/1000000)⟩⟩, ⟨.polynomial 88, [1, 70, 41, 102, 106, 97, 71], ⟨479, true, (8027/62500)⟩⟩, ⟨.polynomial 129, [39, 103, 34, 98, 33, 71, 72], ⟨789, true, (54523/500000)⟩⟩, ⟨.polynomial 113, [84, 78, 98], ⟨235, false, (686843/1000000)⟩⟩]
def state75 : List Endpoint := [⟨235, false, (686843/1000000)⟩, ⟨789, true, (54523/500000)⟩, ⟨479, true, (8027/62500)⟩, ⟨269, true, (210757/1000000)⟩, ⟨345, true, (153489/1000000)⟩, ⟨168, true, (25231/250000)⟩, ⟨47, true, (255669/1000000)⟩, ⟨367, true, (120291/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨235, false, (686843/1000000)⟩, ⟨789, true, (54523/500000)⟩, ⟨479, true, (8027/62500)⟩, ⟨269, true, (210757/1000000)⟩, ⟨345, true, (153489/1000000)⟩, ⟨168, true, (25231/250000)⟩, ⟨47, true, (255669/1000000)⟩, ⟨367, true, (120291/500000)⟩, ⟨357, true, (18127/100000)⟩, ⟨267, true, (27421/125000)⟩, ⟨79, true, (182767/1000000)⟩, ⟨27, true, (1613/6250)⟩, ⟨247, true, (273501/1000000)⟩, ⟨268, true, (145633/500000)⟩, ⟨246, true, (193261/500000)⟩, ⟨68, true, (240367/1000000)⟩, ⟨46, true, (254477/1000000)⟩, ⟨236, true, (18907/62500)⟩, ⟨56, true, (175553/1000000)⟩, ⟨178, true, (11467/62500)⟩, ⟨137, true, (4172/15625)⟩, ⟨169, true, (137997/1000000)⟩, ⟨167, true, (93429/1000000)⟩, ⟨156, true, (588/3125)⟩, ⟨146, true, (37377/250000)⟩, ⟨589, true, (6513/62500)⟩, ⟨157, true, (181541/1000000)⟩, ⟨468, true, (168989/1000000)⟩, ⟨148, true, (106909/500000)⟩, ⟨248, true, (38557/250000)⟩, ⟨48, true, (2989/15625)⟩, ⟨358, true, (73071/500000)⟩, ⟨138, true, (179607/1000000)⟩, ⟨234, true, (152023/1000000)⟩, ⟨239, true, (93653/200000)⟩, ⟨125, true, (142433/200000)⟩, ⟨678, true, (22351/125000)⟩, ⟨78, true, (313049/1000000)⟩, ⟨37, true, (393349/1000000)⟩, ⟨578, true, (166851/1000000)⟩, ⟨457, true, (38037/250000)⟩, ⟨569, true, (7833/62500)⟩, ⟨347, true, (177881/1000000)⟩, ⟨256, false, (111673/200000)⟩, ⟨679, true, (148339/1000000)⟩, ⟨179, true, (46871/250000)⟩, ⟨25, true, (109663/250000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨189, false, (380453649991/552200000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 35, 36, 38, 50, 58, 59, 60, 61, 63, 64, 66, 67, 68, 72, 73, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 130, [46, 48, 56], ⟨15, false, (324839/500000)⟩⟩, ⟨.polynomial 89, [48, 19, 44], ⟨25, false, (298363/500000)⟩⟩, ⟨.polynomial 37, [13, 83, 79], ⟨25, true, (5551/12500)⟩⟩, ⟨.polynomial 38, [41, 13, 72], ⟨39, true, (167279/250000)⟩⟩, ⟨.polynomial 120, [10, 14, 6], ⟨49, true, (141717/250000)⟩⟩, ⟨.polynomial 40, [23, 85, 28], ⟨15, true, (456713/1000000)⟩⟩, ⟨.polynomial 41, [86, 21, 11], ⟨18, true, (434291/1000000)⟩⟩, ⟨.polynomial 91, [87, 86, 28], ⟨19, true, (323997/1000000)⟩⟩]
def state76 : List Endpoint := [⟨19, true, (323997/1000000)⟩, ⟨18, true, (434291/1000000)⟩, ⟨15, true, (456713/1000000)⟩, ⟨49, true, (141717/250000)⟩, ⟨39, true, (167279/250000)⟩, ⟨25, true, (5551/12500)⟩, ⟨25, false, (298363/500000)⟩, ⟨15, false, (324839/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 42, [45, 18, 9], ⟨89, true, (302431/500000)⟩⟩, ⟨.polynomial 43, [26, 84, 79], ⟨123, true, (7633/15625)⟩⟩, ⟨.polynomial 93, [24, 85, 34], ⟨124, true, (62903/100000)⟩⟩, ⟨.polynomial 46, [86, 20, 33], ⟨127, true, (405797/1000000)⟩⟩, ⟨.polynomial 47, [87, 25, 17], ⟨128, true, (48519/100000)⟩⟩, ⟨.polynomial 48, [88, 16, 34], ⟨129, true, (220877/500000)⟩⟩, ⟨.polynomial 94, [22, 34, 40], ⟨135, true, (629819/1000000)⟩⟩, ⟨.polynomial 51, [35, 84, 60], ⟨139, true, (136873/250000)⟩⟩]
def state77 : List Endpoint := [⟨139, true, (136873/250000)⟩, ⟨135, true, (629819/1000000)⟩, ⟨129, true, (220877/500000)⟩, ⟨128, true, (48519/100000)⟩, ⟨127, true, (405797/1000000)⟩, ⟨124, true, (62903/100000)⟩, ⟨123, true, (7633/15625)⟩, ⟨89, true, (302431/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 95, [23, 85, 60], ⟨369, true, (481921/1000000)⟩⟩, ⟨.polynomial 52, [57, 83, 43], ⟨145, true, (426689/1000000)⟩⟩, ⟨.polynomial 53, [44, 57, 37], ⟨158, true, (66483/125000)⟩⟩, ⟨.polynomial 54, [55, 63, 20], ⟨689, true, (436193/1000000)⟩⟩, ⟨.polynomial 56, [14], ⟨13, true, (456713/1000000)⟩⟩, ⟨.polynomial 57, [3], ⟨134, false, (573311/1000000)⟩⟩, ⟨.polynomial 97, [26], ⟨135, false, (846511/1000000)⟩⟩, ⟨.polynomial 97, [8], ⟨345, false, (370181/1000000)⟩⟩]
def state78 : List Endpoint := [⟨345, false, (370181/1000000)⟩, ⟨135, false, (846511/1000000)⟩, ⟨134, false, (573311/1000000)⟩, ⟨13, true, (456713/1000000)⟩, ⟨689, true, (436193/1000000)⟩, ⟨158, true, (66483/125000)⟩, ⟨145, true, (426689/1000000)⟩, ⟨369, true, (481921/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [22, 101, 105, 35, 18, 59], ⟨157, true, (18217/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 33, 106, 63, 17, 9, 90], ⟨179, true, (47249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [89, 34, 107, 64, 105, 9, 67], ⟨679, true, (74387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [89, 96, 37, 65, 110, 85, 81], ⟨127, false, (536999/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [87, 49, 107, 108, 25, 63, 104], ⟨256, true, (424509/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [88, 50, 108, 109, 110, 4, 93], ⟨567, true, (56067/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [88, 100, 105, 47, 19, 103], ⟨146, true, (30179/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [89, 101, 106, 48, 43, 73, 97], ⟨467, true, (26079/200000)⟩⟩]
def state79 : List Endpoint := [⟨467, true, (26079/200000)⟩, ⟨146, true, (30179/200000)⟩, ⟨567, true, (56067/500000)⟩, ⟨256, true, (424509/1000000)⟩, ⟨127, false, (536999/1000000)⟩, ⟨679, true, (74387/500000)⟩, ⟨179, true, (47249/250000)⟩, ⟨157, true, (18217/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [90, 102, 107, 49, 67, 17], ⟨156, true, (1891/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [91, 103, 108, 50, 21, 53], ⟨167, true, (18961/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [92, 104, 109, 51, 20, 18], ⟨169, true, (27879/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [91, 2, 110, 6, 32, 118], ⟨26, true, (48121/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [92, 3, 111, 7, 92], ⟨256, false, (55723/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [93, 4, 112, 8, 70, 41, 110], ⟨346, true, (298757/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [94, 13, 26, 115, 71, 42, 111], ⟨347, true, (92421/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [95, 14, 27, 116, 68, 107, 67], ⟨478, true, (29919/250000)⟩⟩]
def state80 : List Endpoint := [⟨478, true, (29919/250000)⟩, ⟨347, true, (92421/500000)⟩, ⟨346, true, (298757/1000000)⟩, ⟨256, false, (55723/100000)⟩, ⟨26, true, (48121/500000)⟩, ⟨169, true, (27879/200000)⟩, ⟨167, true, (18961/200000)⟩, ⟨156, true, (1891/10000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [12, 6, 49, 115, 116, 105, 104], ⟨569, true, (125837/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,9, true⟩, [95, 6, 44, 116, 98, 94], ⟨369, false, (30413/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [95, 16, 111, 62, 46, 24, 109], ⟨457, true, (154543/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [96, 17, 112, 63, 74, 24, 68], ⟨578, true, (86667/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [2, 17, 113, 51, 76, 49, 94], ⟨178, false, (4447/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [96, 19, 47, 111, 127, 24, 41], ⟨37, true, (395813/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [97, 20, 48, 112, 76, 39, 37], ⟨78, true, (326373/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [98, 21, 49, 113, 80, 37, 81], ⟨237, true, (9151/31250)⟩⟩]
def state81 : List Endpoint := [⟨237, true, (9151/31250)⟩, ⟨78, true, (326373/1000000)⟩, ⟨37, true, (395813/1000000)⟩, ⟨178, false, (4447/12500)⟩, ⟨578, true, (86667/500000)⟩, ⟨457, true, (154543/1000000)⟩, ⟨369, false, (30413/50000)⟩, ⟨569, true, (125837/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨237, true, (9151/31250)⟩, ⟨78, true, (326373/1000000)⟩, ⟨37, true, (395813/1000000)⟩, ⟨178, false, (4447/12500)⟩, ⟨578, true, (86667/500000)⟩, ⟨457, true, (154543/1000000)⟩, ⟨569, true, (125837/1000000)⟩, ⟨478, true, (29919/250000)⟩, ⟨347, true, (92421/500000)⟩, ⟨346, true, (298757/1000000)⟩, ⟨256, false, (55723/100000)⟩, ⟨26, true, (48121/500000)⟩, ⟨169, true, (27879/200000)⟩, ⟨167, true, (18961/200000)⟩, ⟨156, true, (1891/10000)⟩, ⟨467, true, (26079/200000)⟩, ⟨146, true, (30179/200000)⟩, ⟨567, true, (56067/500000)⟩, ⟨256, true, (424509/1000000)⟩, ⟨679, true, (74387/500000)⟩, ⟨179, true, (47249/250000)⟩, ⟨157, true, (18217/100000)⟩, ⟨345, false, (370181/1000000)⟩, ⟨135, false, (846511/1000000)⟩, ⟨134, false, (573311/1000000)⟩, ⟨13, true, (456713/1000000)⟩, ⟨689, true, (436193/1000000)⟩, ⟨128, true, (48519/100000)⟩, ⟨123, true, (7633/15625)⟩, ⟨49, true, (141717/250000)⟩, ⟨25, true, (5551/12500)⟩, ⟨25, false, (298363/500000)⟩, ⟨15, false, (324839/500000)⟩, ⟨235, false, (686843/1000000)⟩, ⟨789, true, (54523/500000)⟩, ⟨479, true, (8027/62500)⟩, ⟨269, true, (210757/1000000)⟩, ⟨345, true, (153489/1000000)⟩, ⟨168, true, (25231/250000)⟩, ⟨47, true, (255669/1000000)⟩, ⟨367, true, (120291/500000)⟩, ⟨357, true, (18127/100000)⟩, ⟨267, true, (27421/125000)⟩, ⟨79, true, (182767/1000000)⟩, ⟨246, true, (193261/500000)⟩, ⟨46, true, (254477/1000000)⟩, ⟨56, true, (175553/1000000)⟩, ⟨178, true, (11467/62500)⟩, ⟨137, true, (4172/15625)⟩, ⟨468, true, (168989/1000000)⟩, ⟨148, true, (106909/500000)⟩, ⟨248, true, (38557/250000)⟩, ⟨358, true, (73071/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 35, 38, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 62, 64, 66, 67, 68, 75, 76, 77, 79, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [56, 20, 35, 70, 49, 38, 26], ⟨678, true, (186317/1000000)⟩⟩, ⟨.polynomial 61, [18, 14], ⟨125, true, (713789/1000000)⟩⟩, ⟨.polynomial 62, [4, 87, 43], ⟨35, true, (670083/1000000)⟩⟩, ⟨.polynomial 0, [5, 46, 76], ⟨39, true, (33579/50000)⟩⟩, ⟨.polynomial 63, [43, 89, 9], ⟨45, true, (125803/250000)⟩⟩, ⟨.polynomial 99, [50, 89, 21], ⟨14, true, (124593/250000)⟩⟩, ⟨.polynomial 100, [52, 90, 20], ⟨15, true, (457653/1000000)⟩⟩, ⟨.polynomial 65, [92, 8, 11], ⟨58, true, (592707/1000000)⟩⟩]
def state82 : List Endpoint := [⟨58, true, (592707/1000000)⟩, ⟨15, true, (457653/1000000)⟩, ⟨14, true, (124593/250000)⟩, ⟨45, true, (125803/250000)⟩, ⟨39, true, (33579/50000)⟩, ⟨35, true, (670083/1000000)⟩, ⟨125, true, (713789/1000000)⟩, ⟨678, true, (186317/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 1, [92, 91, 20], ⟨19, true, (65079/200000)⟩⟩, ⟨.polynomial 67, [10, 52, 43], ⟨89, true, (309093/500000)⟩⟩, ⟨.polynomial 115, [10, 88, 83], ⟨239, true, (29927/62500)⟩⟩, ⟨.polynomial 101, [55, 90, 27], ⟨124, true, (630417/1000000)⟩⟩, ⟨.polynomial 69, [91, 54, 25], ⟨127, true, (407173/1000000)⟩⟩, ⟨.polynomial 71, [92, 49, 25], ⟨129, true, (27697/62500)⟩⟩, ⟨.polynomial 102, [55, 62, 35], ⟨135, true, (39403/62500)⟩⟩, ⟨.polynomial 2, [63, 88, 35], ⟨139, true, (137251/250000)⟩⟩]
def state83 : List Endpoint := [⟨139, true, (137251/250000)⟩, ⟨135, true, (39403/62500)⟩, ⟨129, true, (27697/62500)⟩, ⟨127, true, (407173/1000000)⟩, ⟨124, true, (630417/1000000)⟩, ⟨239, true, (29927/62500)⟩, ⟨89, true, (309093/500000)⟩, ⟨19, true, (65079/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 73, [56, 89, 35], ⟨369, true, (120589/250000)⟩⟩, ⟨.polynomial 3, [22, 87, 38], ⟨145, true, (429713/1000000)⟩⟩, ⟨.polynomial 122, [23, 33, 35], ⟨456, true, (24817/62500)⟩⟩, ⟨.polynomial 103, [89, 54, 39], ⟨149, true, (102607/250000)⟩⟩, ⟨.polynomial 74, [35, 55, 39], ⟨469, true, (407601/1000000)⟩⟩, ⟨.polynomial 123, [42, 25, 68], ⟨158, true, (16843/31250)⟩⟩, ⟨.polynomial 75, [21, 41, 56], ⟨689, true, (444137/1000000)⟩⟩, ⟨.polynomial 104, [53, 9, 110, 103, 84], ⟨29, true, (13269/50000)⟩⟩]
def state84 : List Endpoint := [⟨29, true, (13269/50000)⟩, ⟨689, true, (444137/1000000)⟩, ⟨158, true, (16843/31250)⟩, ⟨469, true, (407601/1000000)⟩, ⟨149, true, (102607/250000)⟩, ⟨456, true, (24817/62500)⟩, ⟨145, true, (429713/1000000)⟩, ⟨369, true, (120589/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 124, [52, 75, 106, 12, 84], ⟨234, true, (2494/15625)⟩⟩, ⟨.polynomial 125, [113, 77, 22, 107, 58], ⟨38, true, (55259/500000)⟩⟩, ⟨.polynomial 134, [1, 11, 54, 63, 50], ⟨235, true, (306309/1000000)⟩⟩, ⟨.polynomial 106, [55, 79, 109, 12, 60], ⟨138, true, (94653/500000)⟩⟩, ⟨.polynomial 76, [65, 0, 104, 13, 52], ⟨358, true, (3059/20000)⟩⟩, ⟨.polynomial 117, [105, 13, 104, 1, 53], ⟨389, true, (161107/1000000)⟩⟩, ⟨.polynomial 6, [116, 102, 25, 106, 52], ⟨48, true, (197491/1000000)⟩⟩, ⟨.polynomial 107, [6, 81, 19, 107, 55], ⟨248, true, (2528/15625)⟩⟩]
def state85 : List Endpoint := [⟨248, true, (2528/15625)⟩, ⟨48, true, (197491/1000000)⟩, ⟨389, true, (161107/1000000)⟩, ⟨358, true, (3059/20000)⟩, ⟨138, true, (94653/500000)⟩, ⟨235, true, (306309/1000000)⟩, ⟨38, true, (55259/500000)⟩, ⟨234, true, (2494/15625)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 7, [109, 104, 108, 14, 54], ⟨148, true, (109477/500000)⟩⟩, ⟨.polynomial 126, [42, 105, 109, 14, 55], ⟨468, true, (43703/250000)⟩⟩, ⟨.polynomial 8, [27, 115, 119, 32, 65], ⟨157, true, (182569/1000000)⟩⟩, ⟨.polynomial 108, [65, 104, 28, 115, 96], ⟨59, true, (50333/250000)⟩⟩, ⟨.polynomial 109, [33, 108, 31, 7, 100], ⟨345, true, (15891/100000)⟩⟩, ⟨.polynomial 118, [29, 108, 1, 109, 102], ⟨589, true, (53511/500000)⟩⟩, ⟨.polynomial 12, [26, 112, 117, 115, 100], ⟨146, true, (15109/100000)⟩⟩, ⟨.polynomial 13, [37, 113, 118, 24, 101], ⟨156, true, (94709/500000)⟩⟩]
def state86 : List Endpoint := [⟨156, true, (94709/500000)⟩, ⟨146, true, (15109/100000)⟩, ⟨589, true, (53511/500000)⟩, ⟨345, true, (15891/100000)⟩, ⟨59, true, (50333/250000)⟩, ⟨157, true, (182569/1000000)⟩, ⟨468, true, (43703/250000)⟩, ⟨148, true, (109477/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨156, true, (94709/500000)⟩, ⟨146, true, (15109/100000)⟩, ⟨589, true, (53511/500000)⟩, ⟨345, true, (15891/100000)⟩, ⟨59, true, (50333/250000)⟩, ⟨157, true, (182569/1000000)⟩, ⟨468, true, (43703/250000)⟩, ⟨148, true, (109477/500000)⟩, ⟨248, true, (2528/15625)⟩, ⟨48, true, (197491/1000000)⟩, ⟨389, true, (161107/1000000)⟩, ⟨358, true, (3059/20000)⟩, ⟨138, true, (94653/500000)⟩, ⟨235, true, (306309/1000000)⟩, ⟨38, true, (55259/500000)⟩, ⟨234, true, (2494/15625)⟩, ⟨29, true, (13269/50000)⟩, ⟨689, true, (444137/1000000)⟩, ⟨158, true, (16843/31250)⟩, ⟨469, true, (407601/1000000)⟩, ⟨149, true, (102607/250000)⟩, ⟨145, true, (429713/1000000)⟩, ⟨369, true, (120589/250000)⟩, ⟨139, true, (137251/250000)⟩, ⟨129, true, (27697/62500)⟩, ⟨127, true, (407173/1000000)⟩, ⟨124, true, (630417/1000000)⟩, ⟨239, true, (29927/62500)⟩, ⟨89, true, (309093/500000)⟩, ⟨19, true, (65079/200000)⟩, ⟨58, true, (592707/1000000)⟩, ⟨15, true, (457653/1000000)⟩, ⟨14, true, (124593/250000)⟩, ⟨39, true, (33579/50000)⟩, ⟨35, true, (670083/1000000)⟩, ⟨125, true, (713789/1000000)⟩, ⟨678, true, (186317/1000000)⟩, ⟨78, true, (326373/1000000)⟩, ⟨37, true, (395813/1000000)⟩, ⟨178, false, (4447/12500)⟩, ⟨578, true, (86667/500000)⟩, ⟨457, true, (154543/1000000)⟩, ⟨569, true, (125837/1000000)⟩, ⟨478, true, (29919/250000)⟩, ⟨347, true, (92421/500000)⟩, ⟨256, false, (55723/100000)⟩, ⟨26, true, (48121/500000)⟩, ⟨567, true, (56067/500000)⟩, ⟨256, true, (424509/1000000)⟩, ⟨679, true, (74387/500000)⟩, ⟨179, true, (47249/250000)⟩, ⟨135, false, (846511/1000000)⟩, ⟨13, true, (456713/1000000)⟩, ⟨128, true, (48519/100000)⟩, ⟨123, true, (7633/15625)⟩, ⟨49, true, (141717/250000)⟩, ⟨25, true, (5551/12500)⟩, ⟨15, false, (324839/500000)⟩, ⟨479, true, (8027/62500)⟩, ⟨137, true, (4172/15625)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 57, 58, 59, 60, 63, 65, 67, 68, 69, 70, 72, 75, 88, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 131, [86, 59, 25, 81, 69], ⟨167, true, (94999/1000000)⟩⟩, ⟨.polynomial 80, [87, 24, 25, 82, 70], ⟨169, true, (69903/500000)⟩⟩, ⟨.polynomial 81, [84, 78, 25, 80, 65], ⟨359, true, (27667/200000)⟩⟩, ⟨.polynomial 82, [87, 95, 80, 37, 47, 34, 75], ⟨137, true, (17029/62500)⟩⟩, ⟨.polynomial 17, [81, 34, 47, 35, 11, 96, 76], ⟨178, true, (94387/500000)⟩⟩, ⟨.polynomial 19, [40, 95, 81, 51, 92, 96, 71], ⟨56, true, (4399/25000)⟩⟩, ⟨.polynomial 21, [60, 96, 87, 22, 92, 39, 76], ⟨236, true, (76469/250000)⟩⟩, ⟨.polynomial 83, [26, 101, 97, 33, 62, 93, 73], ⟨46, true, (25931/100000)⟩⟩]
def state87 : List Endpoint := [⟨46, true, (25931/100000)⟩, ⟨236, true, (76469/250000)⟩, ⟨56, true, (4399/25000)⟩, ⟨178, true, (94387/500000)⟩, ⟨137, true, (17029/62500)⟩, ⟨359, true, (27667/200000)⟩, ⟨169, true, (69903/500000)⟩, ⟨167, true, (94999/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 84, [25, 102, 36, 94, 98, 61, 74], ⟨68, true, (6251/25000)⟩⟩, ⟨.polynomial 85, [12, 95, 30, 2, 93, 57, 60], ⟨246, true, (197147/500000)⟩⟩, ⟨.polynomial 132, [28, 3, 22, 58, 21, 96, 61], ⟨268, true, (38311/125000)⟩⟩, ⟨.polynomial 27, [67, 88, 99, 43, 103, 37, 75], ⟨27, true, (13103/50000)⟩⟩, ⟨.polynomial 111, [104, 32, 87, 44, 16, 89, 76], ⟨79, true, (92481/500000)⟩⟩, ⟨.polynomial 31, [61, 90, 60, 39, 101, 14, 77], ⟨267, true, (55637/250000)⟩⟩, ⟨.polynomial 33, [89, 98, 94, 35, 11, 91, 77], ⟨357, true, (182089/1000000)⟩⟩, ⟨.polynomial 34, [64, 99, 95, 16, 37, 92, 78], ⟨367, true, (241657/1000000)⟩⟩]
def state88 : List Endpoint := [⟨367, true, (241657/1000000)⟩, ⟨357, true, (182089/1000000)⟩, ⟨267, true, (55637/250000)⟩, ⟨79, true, (92481/500000)⟩, ⟨27, true, (13103/50000)⟩, ⟨268, true, (38311/125000)⟩, ⟨246, true, (197147/500000)⟩, ⟨68, true, (6251/25000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 133, [68, 74, 45, 60, 49, 93, 81], ⟨47, true, (52539/200000)⟩⟩, ⟨.polynomial 135, [30, 94, 52, 61, 71, 58, 68], ⟨247, true, (139349/500000)⟩⟩, ⟨.polynomial 128, [32, 16, 28, 109, 46, 99, 91], ⟨168, true, (26189/250000)⟩⟩, ⟨.polynomial 112, [98, 15, 30, 96, 102, 24, 58], ⟨345, true, (79467/500000)⟩⟩, ⟨.polynomial 36, [76, 18, 55, 110, 114, 62, 77], ⟨269, true, (215753/1000000)⟩⟩, ⟨.polynomial 88, [1, 71, 42, 101, 105, 96, 72], ⟨479, true, (131233/1000000)⟩⟩, ⟨.polynomial 129, [40, 102, 34, 97, 33, 72, 73], ⟨789, true, (114159/1000000)⟩⟩, ⟨.polynomial 113, [85, 79, 97], ⟨235, false, (136283/200000)⟩⟩]
def state89 : List Endpoint := [⟨235, false, (136283/200000)⟩, ⟨789, true, (114159/1000000)⟩, ⟨479, true, (131233/1000000)⟩, ⟨269, true, (215753/1000000)⟩, ⟨345, true, (79467/500000)⟩, ⟨168, true, (26189/250000)⟩, ⟨247, true, (139349/500000)⟩, ⟨47, true, (52539/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨235, false, (136283/200000)⟩, ⟨789, true, (114159/1000000)⟩, ⟨479, true, (131233/1000000)⟩, ⟨269, true, (215753/1000000)⟩, ⟨345, true, (79467/500000)⟩, ⟨168, true, (26189/250000)⟩, ⟨247, true, (139349/500000)⟩, ⟨47, true, (52539/200000)⟩, ⟨367, true, (241657/1000000)⟩, ⟨357, true, (182089/1000000)⟩, ⟨267, true, (55637/250000)⟩, ⟨79, true, (92481/500000)⟩, ⟨27, true, (13103/50000)⟩, ⟨268, true, (38311/125000)⟩, ⟨246, true, (197147/500000)⟩, ⟨68, true, (6251/25000)⟩, ⟨46, true, (25931/100000)⟩, ⟨236, true, (76469/250000)⟩, ⟨56, true, (4399/25000)⟩, ⟨178, true, (94387/500000)⟩, ⟨137, true, (17029/62500)⟩, ⟨169, true, (69903/500000)⟩, ⟨167, true, (94999/1000000)⟩, ⟨156, true, (94709/500000)⟩, ⟨146, true, (15109/100000)⟩, ⟨589, true, (53511/500000)⟩, ⟨157, true, (182569/1000000)⟩, ⟨468, true, (43703/250000)⟩, ⟨148, true, (109477/500000)⟩, ⟨248, true, (2528/15625)⟩, ⟨48, true, (197491/1000000)⟩, ⟨358, true, (3059/20000)⟩, ⟨234, true, (2494/15625)⟩, ⟨239, true, (29927/62500)⟩, ⟨125, true, (713789/1000000)⟩, ⟨678, true, (186317/1000000)⟩, ⟨78, true, (326373/1000000)⟩, ⟨37, true, (395813/1000000)⟩, ⟨578, true, (86667/500000)⟩, ⟨457, true, (154543/1000000)⟩, ⟨569, true, (125837/1000000)⟩, ⟨347, true, (92421/500000)⟩, ⟨256, false, (55723/100000)⟩, ⟨567, true, (56067/500000)⟩, ⟨679, true, (74387/500000)⟩, ⟨179, true, (47249/250000)⟩, ⟨25, true, (5551/12500)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 35, 39, 51, 59, 60, 61, 62, 64, 65, 66, 68, 69, 71, 73, 74, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 130, [46, 48, 55], ⟨15, false, (2577/4000)⟩⟩, ⟨.polynomial 89, [48, 19, 43], ⟨25, false, (37199/62500)⟩⟩, ⟨.polynomial 37, [14, 81, 77], ⟨25, true, (22403/50000)⟩⟩, ⟨.polynomial 38, [40, 14, 70], ⟨39, true, (26951/40000)⟩⟩, ⟨.polynomial 120, [11, 15, 6], ⟨49, true, (57889/100000)⟩⟩, ⟨.polynomial 40, [23, 83, 28], ⟨15, true, (229189/500000)⟩⟩, ⟨.polynomial 41, [84, 21, 11], ⟨18, true, (111949/250000)⟩⟩, ⟨.polynomial 91, [85, 84, 28], ⟨19, true, (162903/500000)⟩⟩]
def state90 : List Endpoint := [⟨19, true, (162903/500000)⟩, ⟨18, true, (111949/250000)⟩, ⟨15, true, (229189/500000)⟩, ⟨49, true, (57889/100000)⟩, ⟨39, true, (26951/40000)⟩, ⟨25, true, (22403/50000)⟩, ⟨25, false, (37199/62500)⟩, ⟨15, false, (2577/4000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 42, [44, 19, 9], ⟨89, true, (312747/500000)⟩⟩, ⟨.polynomial 43, [26, 82, 77], ⟨123, true, (122969/250000)⟩⟩, ⟨.polynomial 93, [24, 83, 34], ⟨124, true, (39899/62500)⟩⟩, ⟨.polynomial 136, [86, 21, 54], ⟨256, true, (213841/500000)⟩⟩, ⟨.polynomial 46, [85, 22, 34], ⟨127, true, (410547/1000000)⟩⟩, ⟨.polynomial 47, [86, 26, 18], ⟨128, true, (126061/250000)⟩⟩, ⟨.polynomial 48, [87, 17, 35], ⟨129, true, (448559/1000000)⟩⟩, ⟨.polynomial 94, [24, 35, 41], ⟨135, true, (318561/500000)⟩⟩]
def state91 : List Endpoint := [⟨135, true, (318561/500000)⟩, ⟨129, true, (448559/1000000)⟩, ⟨128, true, (126061/250000)⟩, ⟨127, true, (410547/1000000)⟩, ⟨256, true, (213841/500000)⟩, ⟨124, true, (39899/62500)⟩, ⟨123, true, (122969/250000)⟩, ⟨89, true, (312747/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 51, [36, 83, 61], ⟨139, true, (27723/50000)⟩⟩, ⟨.polynomial 95, [25, 84, 61], ⟨369, true, (483431/1000000)⟩⟩, ⟨.polynomial 52, [57, 82, 44], ⟨145, true, (13441/31250)⟩⟩, ⟨.polynomial 53, [45, 57, 38], ⟨158, true, (544677/1000000)⟩⟩, ⟨.polynomial 54, [55, 64, 21], ⟨689, true, (1797/4000)⟩⟩, ⟨.polynomial 56, [15], ⟨13, true, (229189/500000)⟩⟩, ⟨.polynomial 57, [3], ⟨134, false, (17809/31250)⟩⟩, ⟨.polynomial 97, [27], ⟨135, false, (420533/500000)⟩⟩]
def state92 : List Endpoint := [⟨135, false, (420533/500000)⟩, ⟨134, false, (17809/31250)⟩, ⟨13, true, (229189/500000)⟩, ⟨689, true, (1797/4000)⟩, ⟨158, true, (544677/1000000)⟩, ⟨145, true, (13441/31250)⟩, ⟨369, true, (483431/1000000)⟩, ⟨139, true, (27723/50000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 97, [8], ⟨345, false, (181439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [23, 100, 104, 37, 19, 59], ⟨157, true, (45789/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 35, 105, 63, 18, 9, 89], ⟨179, true, (190327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [88, 36, 106, 64, 104, 9, 67], ⟨679, true, (29851/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [88, 95, 39, 65, 109, 84, 81], ⟨127, false, (33547/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [86, 50, 106, 107, 108, 3, 91], ⟨567, true, (22469/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [86, 98, 103, 47, 19, 101], ⟨146, true, (152213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [87, 99, 104, 48, 37, 72, 95], ⟨467, true, (33027/250000)⟩⟩]
def state93 : List Endpoint := [⟨467, true, (33027/250000)⟩, ⟨146, true, (152213/1000000)⟩, ⟨567, true, (22469/200000)⟩, ⟨127, false, (33547/62500)⟩, ⟨679, true, (29851/200000)⟩, ⟨179, true, (190327/1000000)⟩, ⟨157, true, (45789/250000)⟩, ⟨345, false, (181439/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [88, 100, 105, 49, 66, 16], ⟨156, true, (95179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [89, 101, 106, 50, 20, 53], ⟨167, true, (96243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [90, 102, 107, 51, 19, 17], ⟨169, true, (17667/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [90, 2, 108, 23, 90], ⟨256, false, (138993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [91, 3, 109, 24, 68, 40, 107], ⟨346, true, (151617/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [92, 11, 24, 112, 69, 41, 108], ⟨347, true, (190427/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [93, 12, 25, 113, 67, 104, 66], ⟨478, true, (121967/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [10, 5, 49, 112, 113, 102, 101], ⟨569, true, (2527/20000)⟩⟩]
def state94 : List Endpoint := [⟨569, true, (2527/20000)⟩, ⟨478, true, (121967/1000000)⟩, ⟨347, true, (190427/1000000)⟩, ⟨346, true, (151617/500000)⟩, ⟨256, false, (138993/250000)⟩, ⟨169, true, (17667/125000)⟩, ⟨167, true, (96243/1000000)⟩, ⟨156, true, (95179/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨569, true, (2527/20000)⟩, ⟨478, true, (121967/1000000)⟩, ⟨347, true, (190427/1000000)⟩, ⟨346, true, (151617/500000)⟩, ⟨256, false, (138993/250000)⟩, ⟨169, true, (17667/125000)⟩, ⟨167, true, (96243/1000000)⟩, ⟨156, true, (95179/500000)⟩, ⟨467, true, (33027/250000)⟩, ⟨146, true, (152213/1000000)⟩, ⟨567, true, (22469/200000)⟩, ⟨679, true, (29851/200000)⟩, ⟨179, true, (190327/1000000)⟩, ⟨157, true, (45789/250000)⟩, ⟨345, false, (181439/500000)⟩, ⟨135, false, (420533/500000)⟩, ⟨134, false, (17809/31250)⟩, ⟨13, true, (229189/500000)⟩, ⟨689, true, (1797/4000)⟩, ⟨158, true, (544677/1000000)⟩, ⟨145, true, (13441/31250)⟩, ⟨128, true, (126061/250000)⟩, ⟨123, true, (122969/250000)⟩, ⟨89, true, (312747/500000)⟩, ⟨18, true, (111949/250000)⟩, ⟨49, true, (57889/100000)⟩, ⟨39, true, (26951/40000)⟩, ⟨25, true, (22403/50000)⟩, ⟨15, false, (2577/4000)⟩, ⟨235, false, (136283/200000)⟩, ⟨789, true, (114159/1000000)⟩, ⟨479, true, (131233/1000000)⟩, ⟨269, true, (215753/1000000)⟩, ⟨345, true, (79467/500000)⟩, ⟨168, true, (26189/250000)⟩, ⟨47, true, (52539/200000)⟩, ⟨367, true, (241657/1000000)⟩, ⟨357, true, (182089/1000000)⟩, ⟨267, true, (55637/250000)⟩, ⟨79, true, (92481/500000)⟩, ⟨246, true, (197147/500000)⟩, ⟨46, true, (25931/100000)⟩, ⟨56, true, (4399/25000)⟩, ⟨178, true, (94387/500000)⟩, ⟨137, true, (17029/62500)⟩, ⟨589, true, (53511/500000)⟩, ⟨468, true, (43703/250000)⟩, ⟨148, true, (109477/500000)⟩, ⟨248, true, (2528/15625)⟩, ⟨48, true, (197491/1000000)⟩, ⟨358, true, (3059/20000)⟩, ⟨234, true, (2494/15625)⟩, ⟨239, true, (29927/62500)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 30, 31, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 54, 56, 58, 59, 60, 65, 67, 68, 69, 70, 71, 72, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,9, true⟩, [59, 5, 32, 79, 59], ⟨269, false, (170623/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [59, 13, 74, 45, 34, 21, 72], ⟨457, true, (156623/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [60, 14, 75, 46, 52, 21, 47], ⟨578, true, (89339/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [59, 15, 34, 73, 89, 20, 29], ⟨37, true, (398021/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 16, 35, 74, 53, 28, 27], ⟨78, true, (338351/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [61, 17, 36, 75, 56, 27, 57], ⟨237, true, (301713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 18, 37, 76, 52, 40, 24], ⟨678, true, (192723/1000000)⟩⟩, ⟨.polynomial 61, [17, 13], ⟨125, true, (357719/500000)⟩⟩]
def state95 : List Endpoint := [⟨125, true, (357719/500000)⟩, ⟨678, true, (192723/1000000)⟩, ⟨237, true, (301713/1000000)⟩, ⟨78, true, (338351/1000000)⟩, ⟨37, true, (398021/1000000)⟩, ⟨578, true, (89339/500000)⟩, ⟨457, true, (156623/1000000)⟩, ⟨269, false, (170623/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 62, [4, 93, 45], ⟨35, true, (67311/100000)⟩⟩, ⟨.polynomial 0, [5, 48, 82], ⟨39, true, (675983/1000000)⟩⟩, ⟨.polynomial 63, [45, 95, 8], ⟨45, true, (256159/500000)⟩⟩, ⟨.polynomial 99, [52, 95, 20], ⟨14, true, (504523/1000000)⟩⟩, ⟨.polynomial 100, [54, 96, 19], ⟨15, true, (229659/500000)⟩⟩, ⟨.polynomial 65, [98, 8, 10], ⟨58, true, (610029/1000000)⟩⟩, ⟨.polynomial 1, [98, 97, 19], ⟨19, true, (40917/125000)⟩⟩, ⟨.polynomial 67, [10, 54, 45], ⟨89, true, (19921/31250)⟩⟩]
def state96 : List Endpoint := [⟨89, true, (19921/31250)⟩, ⟨19, true, (40917/125000)⟩, ⟨58, true, (610029/1000000)⟩, ⟨15, true, (229659/500000)⟩, ⟨14, true, (504523/1000000)⟩, ⟨45, true, (256159/500000)⟩, ⟨39, true, (675983/1000000)⟩, ⟨35, true, (67311/100000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 115, [10, 94, 89], ⟨239, true, (487713/1000000)⟩⟩, ⟨.polynomial 101, [57, 96, 26], ⟨124, true, (639507/1000000)⟩⟩, ⟨.polynomial 137, [99, 56, 28], ⟨256, true, (427893/1000000)⟩⟩, ⟨.polynomial 69, [98, 57, 25], ⟨127, true, (411791/1000000)⟩⟩, ⟨.polynomial 71, [99, 52, 25], ⟨129, true, (450089/1000000)⟩⟩, ⟨.polynomial 102, [58, 65, 34], ⟨135, true, (637709/1000000)⟩⟩, ⟨.polynomial 2, [66, 95, 34], ⟨139, true, (555791/1000000)⟩⟩, ⟨.polynomial 73, [59, 96, 34], ⟨369, true, (60489/125000)⟩⟩]
def state97 : List Endpoint := [⟨369, true, (60489/125000)⟩, ⟨139, true, (555791/1000000)⟩, ⟨135, true, (637709/1000000)⟩, ⟨129, true, (450089/1000000)⟩, ⟨127, true, (411791/1000000)⟩, ⟨256, true, (427893/1000000)⟩, ⟨124, true, (639507/1000000)⟩, ⟨239, true, (487713/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 3, [22, 94, 37], ⟨145, true, (432779/1000000)⟩⟩, ⟨.polynomial 122, [23, 33, 35], ⟨456, true, (100269/250000)⟩⟩, ⟨.polynomial 103, [96, 57, 38], ⟨149, true, (2591/6250)⟩⟩, ⟨.polynomial 74, [35, 58, 38], ⟨469, true, (103149/250000)⟩⟩, ⟨.polynomial 123, [41, 25, 71], ⟨158, true, (34413/62500)⟩⟩, ⟨.polynomial 75, [22, 40, 59], ⟨689, true, (456137/1000000)⟩⟩, ⟨.polynomial 138, [57, 109, 117, 11, 91], ⟨26, true, (97057/1000000)⟩⟩, ⟨.polynomial 104, [58, 10, 118, 111, 92], ⟨29, true, (54237/200000)⟩⟩]
def state98 : List Endpoint := [⟨29, true, (54237/200000)⟩, ⟨26, true, (97057/1000000)⟩, ⟨689, true, (456137/1000000)⟩, ⟨158, true, (34413/62500)⟩, ⟨469, true, (103149/250000)⟩, ⟨149, true, (2591/6250)⟩, ⟨456, true, (100269/250000)⟩, ⟨145, true, (432779/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 124, [54, 80, 114, 14, 92], ⟨234, true, (82837/500000)⟩⟩, ⟨.polynomial 125, [121, 83, 24, 115, 62], ⟨38, true, (112741/1000000)⟩⟩, ⟨.polynomial 134, [1, 12, 56, 67, 50], ⟨235, true, (322567/1000000)⟩⟩, ⟨.polynomial 106, [57, 85, 117, 13, 64], ⟨138, true, (197441/1000000)⟩⟩, ⟨.polynomial 76, [69, 0, 112, 14, 52], ⟨358, true, (159131/1000000)⟩⟩, ⟨.polynomial 117, [113, 14, 112, 1, 53], ⟨389, true, (166297/1000000)⟩⟩, ⟨.polynomial 6, [124, 110, 27, 114, 52], ⟨48, true, (203799/1000000)⟩⟩, ⟨.polynomial 107, [6, 86, 21, 115, 55], ⟨248, true, (168013/1000000)⟩⟩]
def state99 : List Endpoint := [⟨248, true, (168013/1000000)⟩, ⟨48, true, (203799/1000000)⟩, ⟨389, true, (166297/1000000)⟩, ⟨358, true, (159131/1000000)⟩, ⟨138, true, (197441/1000000)⟩, ⟨235, true, (322567/1000000)⟩, ⟨38, true, (112741/1000000)⟩, ⟨234, true, (82837/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨248, true, (168013/1000000)⟩, ⟨48, true, (203799/1000000)⟩, ⟨389, true, (166297/1000000)⟩, ⟨358, true, (159131/1000000)⟩, ⟨138, true, (197441/1000000)⟩, ⟨235, true, (322567/1000000)⟩, ⟨38, true, (112741/1000000)⟩, ⟨234, true, (82837/500000)⟩, ⟨29, true, (54237/200000)⟩, ⟨26, true, (97057/1000000)⟩, ⟨689, true, (456137/1000000)⟩, ⟨158, true, (34413/62500)⟩, ⟨469, true, (103149/250000)⟩, ⟨149, true, (2591/6250)⟩, ⟨456, true, (100269/250000)⟩, ⟨145, true, (432779/1000000)⟩, ⟨369, true, (60489/125000)⟩, ⟨139, true, (555791/1000000)⟩, ⟨135, true, (637709/1000000)⟩, ⟨129, true, (450089/1000000)⟩, ⟨127, true, (411791/1000000)⟩, ⟨256, true, (427893/1000000)⟩, ⟨124, true, (639507/1000000)⟩, ⟨239, true, (487713/1000000)⟩, ⟨89, true, (19921/31250)⟩, ⟨19, true, (40917/125000)⟩, ⟨58, true, (610029/1000000)⟩, ⟨15, true, (229659/500000)⟩, ⟨14, true, (504523/1000000)⟩, ⟨45, true, (256159/500000)⟩, ⟨39, true, (675983/1000000)⟩, ⟨35, true, (67311/100000)⟩, ⟨125, true, (357719/500000)⟩, ⟨678, true, (192723/1000000)⟩, ⟨78, true, (338351/1000000)⟩, ⟨37, true, (398021/1000000)⟩, ⟨578, true, (89339/500000)⟩, ⟨457, true, (156623/1000000)⟩, ⟨269, false, (170623/500000)⟩, ⟨569, true, (2527/20000)⟩, ⟨478, true, (121967/1000000)⟩, ⟨347, true, (190427/1000000)⟩, ⟨346, true, (151617/500000)⟩, ⟨256, false, (138993/250000)⟩, ⟨567, true, (22469/200000)⟩, ⟨679, true, (29851/200000)⟩, ⟨179, true, (190327/1000000)⟩, ⟨345, false, (181439/500000)⟩, ⟨135, false, (420533/500000)⟩, ⟨13, true, (229189/500000)⟩, ⟨128, true, (126061/250000)⟩, ⟨123, true, (122969/250000)⟩, ⟨49, true, (57889/100000)⟩, ⟨25, true, (22403/50000)⟩, ⟨15, false, (2577/4000)⟩, ⟨479, true, (131233/1000000)⟩, ⟨79, true, (92481/500000)⟩, ⟨137, true, (17029/62500)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 50, 51, 52, 54, 55, 57, 61, 62, 65, 67, 68, 71, 79, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 7, [82, 77, 81, 15, 47], ⟨148, true, (112073/500000)⟩⟩, ⟨.polynomial 126, [43, 78, 82, 15, 48], ⟨468, true, (180503/1000000)⟩⟩, ⟨.polynomial 108, [55, 76, 29, 87, 68], ⟨59, true, (202327/1000000)⟩⟩, ⟨.polynomial 109, [34, 80, 32, 6, 72], ⟨345, true, (164433/1000000)⟩⟩, ⟨.polynomial 118, [30, 80, 1, 81, 74], ⟨589, true, (109491/1000000)⟩⟩, ⟨.polynomial 12, [27, 84, 89, 87, 72], ⟨146, true, (152371/1000000)⟩⟩, ⟨.polynomial 13, [38, 85, 90, 24, 73], ⟨156, true, (190673/1000000)⟩⟩, ⟨.polynomial 131, [91, 64, 27, 86, 74], ⟨167, true, (96419/1000000)⟩⟩]
def state100 : List Endpoint := [⟨167, true, (96419/1000000)⟩, ⟨156, true, (190673/1000000)⟩, ⟨146, true, (152371/1000000)⟩, ⟨589, true, (109491/1000000)⟩, ⟨345, true, (164433/1000000)⟩, ⟨59, true, (202327/1000000)⟩, ⟨468, true, (180503/1000000)⟩, ⟨148, true, (112073/500000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 80, [92, 25, 27, 87, 75], ⟨169, true, (141739/1000000)⟩⟩, ⟨.polynomial 16, [17, 83, 34, 94, 73], ⟨59, true, (40497/200000)⟩⟩, ⟨.polynomial 81, [90, 84, 27, 86, 71], ⟨359, true, (69779/500000)⟩⟩, ⟨.polynomial 82, [93, 101, 86, 42, 52, 38, 81], ⟨137, true, (69259/250000)⟩⟩, ⟨.polynomial 17, [87, 38, 52, 39, 11, 102, 82], ⟨178, true, (193623/1000000)⟩⟩, ⟨.polynomial 19, [45, 101, 87, 22, 98, 102, 77], ⟨56, true, (176359/1000000)⟩⟩, ⟨.polynomial 21, [65, 102, 93, 22, 98, 44, 82], ⟨236, true, (308789/1000000)⟩⟩, ⟨.polynomial 83, [27, 107, 103, 37, 67, 99, 79], ⟨46, true, (32941/125000)⟩⟩]
def state101 : List Endpoint := [⟨46, true, (32941/125000)⟩, ⟨236, true, (308789/1000000)⟩, ⟨56, true, (176359/1000000)⟩, ⟨178, true, (193623/1000000)⟩, ⟨137, true, (69259/250000)⟩, ⟨359, true, (69779/500000)⟩, ⟨59, true, (40497/200000)⟩, ⟨169, true, (141739/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 110, [61, 108, 72, 100, 104, 36, 80], ⟨67, true, (15067/125000)⟩⟩, ⟨.polynomial 84, [27, 109, 41, 101, 105, 67, 81], ⟨68, true, (129087/500000)⟩⟩, ⟨.polynomial 85, [14, 102, 33, 3, 100, 39, 66], ⟨246, true, (401849/1000000)⟩⟩, ⟨.polynomial 132, [30, 4, 23, 40, 22, 103, 67], ⟨268, true, (160097/500000)⟩⟩, ⟨.polynomial 27, [73, 95, 106, 48, 110, 42, 82], ⟨27, true, (265263/1000000)⟩⟩, ⟨.polynomial 111, [111, 34, 94, 49, 11, 96, 83], ⟨79, true, (46717/250000)⟩⟩, ⟨.polynomial 31, [43, 97, 66, 44, 108, 16, 84], ⟨267, true, (225393/1000000)⟩⟩, ⟨.polynomial 33, [96, 105, 101, 38, 12, 98, 84], ⟨357, true, (91431/500000)⟩⟩]
def state102 : List Endpoint := [⟨357, true, (91431/500000)⟩, ⟨267, true, (225393/1000000)⟩, ⟨79, true, (46717/250000)⟩, ⟨27, true, (265263/1000000)⟩, ⟨268, true, (160097/500000)⟩, ⟨246, true, (401849/1000000)⟩, ⟨68, true, (129087/500000)⟩, ⟨67, true, (15067/125000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 34, [69, 106, 102, 18, 40, 99, 85], ⟨367, true, (242581/1000000)⟩⟩, ⟨.polynomial 133, [74, 80, 50, 66, 55, 100, 88], ⟨47, true, (268629/1000000)⟩⟩, ⟨.polynomial 135, [31, 101, 58, 67, 77, 63, 74], ⟨247, true, (289247/1000000)⟩⟩, ⟨.polynomial 86, [76, 100, 44, 117, 52, 3, 98], ⟨157, true, (22961/125000)⟩⟩, ⟨.polynomial 128, [34, 19, 30, 117, 52, 107, 99], ⟨168, true, (54049/500000)⟩⟩, ⟨.polynomial 36, [82, 20, 61, 117, 121, 68, 83], ⟨269, true, (220091/1000000)⟩⟩, ⟨.polynomial 88, [26, 76, 45, 108, 112, 103, 78], ⟨479, true, (133917/1000000)⟩⟩, ⟨.polynomial 129, [42, 109, 35, 104, 34, 77, 79], ⟨789, true, (29681/250000)⟩⟩]
def state103 : List Endpoint := [⟨789, true, (29681/250000)⟩, ⟨479, true, (133917/1000000)⟩, ⟨269, true, (220091/1000000)⟩, ⟨168, true, (54049/500000)⟩, ⟨157, true, (22961/125000)⟩, ⟨247, true, (289247/1000000)⟩, ⟨47, true, (268629/1000000)⟩, ⟨367, true, (242581/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨789, true, (29681/250000)⟩, ⟨479, true, (133917/1000000)⟩, ⟨269, true, (220091/1000000)⟩, ⟨168, true, (54049/500000)⟩, ⟨157, true, (22961/125000)⟩, ⟨247, true, (289247/1000000)⟩, ⟨47, true, (268629/1000000)⟩, ⟨367, true, (242581/1000000)⟩, ⟨357, true, (91431/500000)⟩, ⟨267, true, (225393/1000000)⟩, ⟨79, true, (46717/250000)⟩, ⟨27, true, (265263/1000000)⟩, ⟨268, true, (160097/500000)⟩, ⟨246, true, (401849/1000000)⟩, ⟨68, true, (129087/500000)⟩, ⟨67, true, (15067/125000)⟩, ⟨46, true, (32941/125000)⟩, ⟨236, true, (308789/1000000)⟩, ⟨56, true, (176359/1000000)⟩, ⟨178, true, (193623/1000000)⟩, ⟨137, true, (69259/250000)⟩, ⟨169, true, (141739/1000000)⟩, ⟨167, true, (96419/1000000)⟩, ⟨156, true, (190673/1000000)⟩, ⟨146, true, (152371/1000000)⟩, ⟨589, true, (109491/1000000)⟩, ⟨345, true, (164433/1000000)⟩, ⟨468, true, (180503/1000000)⟩, ⟨148, true, (112073/500000)⟩, ⟨248, true, (168013/1000000)⟩, ⟨48, true, (203799/1000000)⟩, ⟨358, true, (159131/1000000)⟩, ⟨234, true, (82837/500000)⟩, ⟨239, true, (487713/1000000)⟩, ⟨125, true, (357719/500000)⟩, ⟨678, true, (192723/1000000)⟩, ⟨78, true, (338351/1000000)⟩, ⟨37, true, (398021/1000000)⟩, ⟨578, true, (89339/500000)⟩, ⟨457, true, (156623/1000000)⟩, ⟨269, false, (170623/500000)⟩, ⟨569, true, (2527/20000)⟩, ⟨347, true, (190427/1000000)⟩, ⟨256, false, (138993/250000)⟩, ⟨679, true, (29851/200000)⟩, ⟨179, true, (190327/1000000)⟩, ⟨25, true, (22403/50000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 39, 55, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 78, 85, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 113, [49, 46, 61], ⟨235, false, (135487/200000)⟩⟩, ⟨.polynomial 130, [47, 49, 56], ⟨15, false, (64027/100000)⟩⟩, ⟨.polynomial 89, [49, 20, 45], ⟨25, false, (593527/1000000)⟩⟩, ⟨.polynomial 37, [14, 82, 78], ⟨25, true, (451263/1000000)⟩⟩, ⟨.polynomial 139, [51, 81, 44], ⟨29, false, (5777/12500)⟩⟩, ⟨.polynomial 38, [42, 15, 72], ⟨39, true, (677889/1000000)⟩⟩, ⟨.polynomial 120, [12, 16, 7], ⟨49, true, (294707/500000)⟩⟩, ⟨.polynomial 40, [25, 85, 30], ⟨15, true, (7188/15625)⟩⟩]
def state104 : List Endpoint := [⟨15, true, (7188/15625)⟩, ⟨49, true, (294707/500000)⟩, ⟨39, true, (677889/1000000)⟩, ⟨29, false, (5777/12500)⟩, ⟨25, true, (451263/1000000)⟩, ⟨25, false, (593527/1000000)⟩, ⟨15, false, (64027/100000)⟩, ⟨235, false, (135487/200000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 41, [86, 22, 11], ⟨18, true, (57409/125000)⟩⟩, ⟨.polynomial 91, [87, 86, 30], ⟨19, true, (327739/1000000)⟩⟩, ⟨.polynomial 42, [46, 20, 10], ⟨89, true, (643943/1000000)⟩⟩, ⟨.polynomial 43, [28, 84, 79], ⟨123, true, (494789/1000000)⟩⟩, ⟨.polynomial 93, [25, 85, 36], ⟨124, true, (32361/50000)⟩⟩, ⟨.polynomial 46, [86, 22, 35], ⟨127, true, (103703/250000)⟩⟩, ⟨.polynomial 47, [87, 26, 17], ⟨128, true, (130323/250000)⟩⟩, ⟨.polynomial 48, [88, 17, 36], ⟨129, true, (45483/100000)⟩⟩]
def state105 : List Endpoint := [⟨129, true, (45483/100000)⟩, ⟨128, true, (130323/250000)⟩, ⟨127, true, (103703/250000)⟩, ⟨124, true, (32361/50000)⟩, ⟨123, true, (494789/1000000)⟩, ⟨89, true, (643943/1000000)⟩, ⟨19, true, (327739/1000000)⟩, ⟨18, true, (57409/125000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 94, [24, 36, 20], ⟨135, true, (321793/500000)⟩⟩, ⟨.polynomial 51, [37, 84, 62], ⟨139, true, (560363/1000000)⟩⟩, ⟨.polynomial 95, [25, 85, 62], ⟨369, true, (121209/250000)⟩⟩, ⟨.polynomial 52, [58, 83, 23], ⟨145, true, (433311/1000000)⟩⟩, ⟨.polynomial 53, [24, 58, 39], ⟨158, true, (555989/1000000)⟩⟩, ⟨.polynomial 54, [56, 65, 21], ⟨689, true, (230351/500000)⟩⟩, ⟨.polynomial 56, [14], ⟨13, true, (7188/15625)⟩⟩, ⟨.polynomial 57, [3], ⟨134, false, (566689/1000000)⟩⟩]
def state106 : List Endpoint := [⟨134, false, (566689/1000000)⟩, ⟨13, true, (7188/15625)⟩, ⟨689, true, (230351/500000)⟩, ⟨158, true, (555989/1000000)⟩, ⟨145, true, (433311/1000000)⟩, ⟨369, true, (121209/250000)⟩, ⟨139, true, (560363/1000000)⟩, ⟨135, true, (321793/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 97, [50], ⟨135, false, (835567/1000000)⟩⟩, ⟨.polynomial 97, [8], ⟨345, false, (178207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [23, 101, 105, 37, 18, 60], ⟨157, true, (23023/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 35, 106, 64, 17, 9, 90], ⟨179, true, (95781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 6,9, true⟩, [89, 36, 107, 65, 105, 9, 69], ⟨679, true, (3743/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [89, 96, 39, 66, 78, 24], ⟨27, false, (181747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [90, 97, 40, 67, 111, 86, 83], ⟨127, false, (53653/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [88, 52, 108, 109, 110, 4, 93], ⟨567, true, (56283/500000)⟩⟩]
def state107 : List Endpoint := [⟨567, true, (56283/500000)⟩, ⟨127, false, (53653/100000)⟩, ⟨27, false, (181747/500000)⟩, ⟨679, true, (3743/25000)⟩, ⟨179, true, (95781/500000)⟩, ⟨157, true, (23023/125000)⟩, ⟨345, false, (178207/500000)⟩, ⟨135, false, (835567/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [88, 100, 105, 49, 19, 103], ⟨146, true, (76729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [89, 101, 106, 50, 38, 75, 97], ⟨467, true, (134381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [90, 102, 107, 51, 68, 17], ⟨156, true, (191501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [91, 103, 108, 52, 21, 55], ⟨167, true, (97489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [92, 104, 109, 53, 20, 18], ⟨169, true, (35763/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [92, 10, 23, 112, 69, 63, 108], ⟨347, true, (2443/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [93, 11, 24, 113, 67, 104, 66], ⟨478, true, (15499/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [8, 3, 48, 112, 113, 102, 101], ⟨569, true, (31699/250000)⟩⟩]
def state108 : List Endpoint := [⟨569, true, (31699/250000)⟩, ⟨478, true, (15499/125000)⟩, ⟨347, true, (2443/12500)⟩, ⟨169, true, (35763/250000)⟩, ⟨167, true, (97489/1000000)⟩, ⟨156, true, (191501/1000000)⟩, ⟨467, true, (134381/1000000)⟩, ⟨146, true, (76729/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨569, true, (31699/250000)⟩, ⟨478, true, (15499/125000)⟩, ⟨347, true, (2443/12500)⟩, ⟨169, true, (35763/250000)⟩, ⟨167, true, (97489/1000000)⟩, ⟨156, true, (191501/1000000)⟩, ⟨467, true, (134381/1000000)⟩, ⟨146, true, (76729/500000)⟩, ⟨567, true, (56283/500000)⟩, ⟨27, false, (181747/500000)⟩, ⟨679, true, (3743/25000)⟩, ⟨179, true, (95781/500000)⟩, ⟨157, true, (23023/125000)⟩, ⟨345, false, (178207/500000)⟩, ⟨135, false, (835567/1000000)⟩, ⟨134, false, (566689/1000000)⟩, ⟨13, true, (7188/15625)⟩, ⟨689, true, (230351/500000)⟩, ⟨158, true, (555989/1000000)⟩, ⟨145, true, (433311/1000000)⟩, ⟨128, true, (130323/250000)⟩, ⟨123, true, (494789/1000000)⟩, ⟨89, true, (643943/1000000)⟩, ⟨18, true, (57409/125000)⟩, ⟨49, true, (294707/500000)⟩, ⟨39, true, (677889/1000000)⟩, ⟨25, true, (451263/1000000)⟩, ⟨15, false, (64027/100000)⟩, ⟨235, false, (135487/200000)⟩, ⟨789, true, (29681/250000)⟩, ⟨479, true, (133917/1000000)⟩, ⟨269, true, (220091/1000000)⟩, ⟨168, true, (54049/500000)⟩, ⟨47, true, (268629/1000000)⟩, ⟨357, true, (91431/500000)⟩, ⟨267, true, (225393/1000000)⟩, ⟨79, true, (46717/250000)⟩, ⟨246, true, (401849/1000000)⟩, ⟨67, true, (15067/125000)⟩, ⟨46, true, (32941/125000)⟩, ⟨56, true, (176359/1000000)⟩, ⟨178, true, (193623/1000000)⟩, ⟨137, true, (69259/250000)⟩, ⟨589, true, (109491/1000000)⟩, ⟨345, true, (164433/1000000)⟩, ⟨468, true, (180503/1000000)⟩, ⟨148, true, (112073/500000)⟩, ⟨248, true, (168013/1000000)⟩, ⟨48, true, (203799/1000000)⟩, ⟨358, true, (159131/1000000)⟩, ⟨234, true, (82837/500000)⟩, ⟨239, true, (487713/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 28, 29, 31, 33, 34, 36, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50, 53, 55, 56, 58, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,9, true⟩, [58, 3, 31, 78, 58], ⟨269, false, (33953/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [58, 12, 73, 43, 45, 20, 71], ⟨457, true, (158699/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [59, 13, 74, 44, 51, 20, 45], ⟨578, true, (45863/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [58, 14, 33, 72, 88, 19, 28], ⟨37, true, (80021/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 15, 34, 73, 52, 27, 26], ⟨78, true, (87373/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 16, 35, 74, 55, 26, 56], ⟨237, true, (38649/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [61, 17, 36, 75, 51, 38, 23], ⟨678, true, (198567/1000000)⟩⟩, ⟨.polynomial 61, [15, 11], ⟨125, true, (143381/200000)⟩⟩]
def state109 : List Endpoint := [⟨125, true, (143381/200000)⟩, ⟨678, true, (198567/1000000)⟩, ⟨237, true, (38649/125000)⟩, ⟨78, true, (87373/250000)⟩, ⟨37, true, (80021/200000)⟩, ⟨578, true, (45863/250000)⟩, ⟨457, true, (158699/1000000)⟩, ⟨269, false, (33953/100000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 62, [4, 92, 42], ⟨35, true, (675967/1000000)⟩⟩, ⟨.polynomial 0, [5, 45, 81], ⟨39, true, (679973/1000000)⟩⟩, ⟨.polynomial 63, [43, 94, 8], ⟨45, true, (65041/125000)⟩⟩, ⟨.polynomial 99, [50, 94, 18], ⟨14, true, (254993/500000)⟩⟩, ⟨.polynomial 100, [52, 95, 17], ⟨15, true, (23043/50000)⟩⟩, ⟨.polynomial 65, [97, 8, 10], ⟨58, true, (78243/125000)⟩⟩, ⟨.polynomial 66, [97, 52, 18], ⟨17, true, (12441/40000)⟩⟩, ⟨.polynomial 1, [98, 97, 18], ⟨19, true, (82263/250000)⟩⟩]
def state110 : List Endpoint := [⟨19, true, (82263/250000)⟩, ⟨17, true, (12441/40000)⟩, ⟨58, true, (78243/125000)⟩, ⟨15, true, (23043/50000)⟩, ⟨14, true, (254993/500000)⟩, ⟨45, true, (65041/125000)⟩, ⟨39, true, (679973/1000000)⟩, ⟨35, true, (675967/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 67, [11, 52, 45], ⟨89, true, (163771/250000)⟩⟩, ⟨.polynomial 115, [11, 94, 89], ⟨239, true, (61899/125000)⟩⟩, ⟨.polynomial 101, [55, 96, 25], ⟨124, true, (648307/1000000)⟩⟩, ⟨.polynomial 137, [99, 54, 27], ⟨256, true, (430959/1000000)⟩⟩, ⟨.polynomial 69, [98, 55, 24], ⟨127, true, (207941/500000)⟩⟩, ⟨.polynomial 71, [99, 52, 24], ⟨129, true, (456143/1000000)⟩⟩, ⟨.polynomial 102, [56, 64, 34], ⟨135, true, (322041/500000)⟩⟩, ⟨.polynomial 2, [65, 95, 34], ⟨139, true, (280799/500000)⟩⟩]
def state111 : List Endpoint := [⟨139, true, (280799/500000)⟩, ⟨135, true, (322041/500000)⟩, ⟨129, true, (456143/1000000)⟩, ⟨127, true, (207941/500000)⟩, ⟨256, true, (430959/1000000)⟩, ⟨124, true, (648307/1000000)⟩, ⟨239, true, (61899/125000)⟩, ⟨89, true, (163771/250000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 3, [22, 93, 36], ⟨145, true, (435883/1000000)⟩⟩, ⟨.polynomial 103, [94, 55, 36], ⟨149, true, (418479/1000000)⟩⟩, ⟨.polynomial 74, [32, 56, 36], ⟨469, true, (209009/500000)⟩⟩, ⟨.polynomial 123, [39, 24, 68], ⟨158, true, (561259/1000000)⟩⟩, ⟨.polynomial 75, [21, 38, 57], ⟨689, true, (467011/1000000)⟩⟩, ⟨.polynomial 138, [55, 107, 115, 9, 89], ⟨26, true, (12219/125000)⟩⟩, ⟨.polynomial 104, [56, 8, 116, 109, 90], ⟨29, true, (276157/1000000)⟩⟩, ⟨.polynomial 124, [52, 78, 112, 12, 90], ⟨234, true, (85439/500000)⟩⟩]
def state112 : List Endpoint := [⟨234, true, (85439/500000)⟩, ⟨29, true, (276157/1000000)⟩, ⟨26, true, (12219/125000)⟩, ⟨689, true, (467011/1000000)⟩, ⟨158, true, (561259/1000000)⟩, ⟨469, true, (209009/500000)⟩, ⟨149, true, (418479/1000000)⟩, ⟨145, true, (435883/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 125, [119, 81, 23, 113, 60], ⟨38, true, (28661/250000)⟩⟩, ⟨.polynomial 134, [1, 10, 54, 77, 48], ⟨235, true, (67557/200000)⟩⟩, ⟨.polynomial 106, [55, 83, 115, 11, 62], ⟨138, true, (25581/125000)⟩⟩, ⟨.polynomial 76, [79, 0, 110, 12, 50], ⟨358, true, (82541/500000)⟩⟩, ⟨.polynomial 117, [111, 12, 110, 1, 51], ⟨389, true, (170963/1000000)⟩⟩, ⟨.polynomial 6, [122, 108, 26, 112, 50], ⟨48, true, (41917/200000)⟩⟩, ⟨.polynomial 107, [6, 84, 19, 113, 53], ⟨248, true, (86991/500000)⟩⟩, ⟨.polynomial 7, [115, 110, 114, 14, 52], ⟨148, true, (229021/1000000)⟩⟩]
def state113 : List Endpoint := [⟨148, true, (229021/1000000)⟩, ⟨248, true, (86991/500000)⟩, ⟨48, true, (41917/200000)⟩, ⟨389, true, (170963/1000000)⟩, ⟨358, true, (82541/500000)⟩, ⟨138, true, (25581/125000)⟩, ⟨235, true, (67557/200000)⟩, ⟨38, true, (28661/250000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨148, true, (229021/1000000)⟩, ⟨248, true, (86991/500000)⟩, ⟨48, true, (41917/200000)⟩, ⟨389, true, (170963/1000000)⟩, ⟨358, true, (82541/500000)⟩, ⟨138, true, (25581/125000)⟩, ⟨235, true, (67557/200000)⟩, ⟨38, true, (28661/250000)⟩, ⟨234, true, (85439/500000)⟩, ⟨29, true, (276157/1000000)⟩, ⟨26, true, (12219/125000)⟩, ⟨689, true, (467011/1000000)⟩, ⟨158, true, (561259/1000000)⟩, ⟨469, true, (209009/500000)⟩, ⟨149, true, (418479/1000000)⟩, ⟨145, true, (435883/1000000)⟩, ⟨139, true, (280799/500000)⟩, ⟨135, true, (322041/500000)⟩, ⟨129, true, (456143/1000000)⟩, ⟨127, true, (207941/500000)⟩, ⟨256, true, (430959/1000000)⟩, ⟨124, true, (648307/1000000)⟩, ⟨239, true, (61899/125000)⟩, ⟨89, true, (163771/250000)⟩, ⟨19, true, (82263/250000)⟩, ⟨17, true, (12441/40000)⟩, ⟨58, true, (78243/125000)⟩, ⟨15, true, (23043/50000)⟩, ⟨14, true, (254993/500000)⟩, ⟨45, true, (65041/125000)⟩, ⟨39, true, (679973/1000000)⟩, ⟨35, true, (675967/1000000)⟩, ⟨125, true, (143381/200000)⟩, ⟨78, true, (87373/250000)⟩, ⟨37, true, (80021/200000)⟩, ⟨578, true, (45863/250000)⟩, ⟨457, true, (158699/1000000)⟩, ⟨269, false, (33953/100000)⟩, ⟨569, true, (31699/250000)⟩, ⟨478, true, (15499/125000)⟩, ⟨347, true, (2443/12500)⟩, ⟨467, true, (134381/1000000)⟩, ⟨567, true, (56283/500000)⟩, ⟨27, false, (181747/500000)⟩, ⟨679, true, (3743/25000)⟩, ⟨179, true, (95781/500000)⟩, ⟨135, false, (835567/1000000)⟩, ⟨13, true, (7188/15625)⟩, ⟨128, true, (130323/250000)⟩, ⟨123, true, (494789/1000000)⟩, ⟨49, true, (294707/500000)⟩, ⟨25, true, (451263/1000000)⟩, ⟨15, false, (64027/100000)⟩, ⟨479, true, (133917/1000000)⟩, ⟨79, true, (46717/250000)⟩, ⟨137, true, (69259/250000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 46, 48, 49, 50, 51, 54, 56, 60, 61, 64, 66, 67, 70, 76, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 108, [51, 72, 27, 82, 64], ⟨59, true, (101597/500000)⟩⟩, ⟨.polynomial 109, [32, 76, 30, 5, 68], ⟨345, true, (169723/1000000)⟩⟩, ⟨.polynomial 140, [33, 76, 1, 0, 70], ⟨359, true, (141089/1000000)⟩⟩, ⟨.polynomial 118, [29, 77, 2, 78, 71], ⟨589, true, (111753/1000000)⟩⟩, ⟨.polynomial 12, [25, 81, 85, 83, 69], ⟨146, true, (153611/1000000)⟩⟩, ⟨.polynomial 13, [37, 82, 86, 22, 70], ⟨156, true, (95889/500000)⟩⟩, ⟨.polynomial 131, [87, 61, 25, 83, 71], ⟨167, true, (97639/1000000)⟩⟩, ⟨.polynomial 80, [88, 23, 25, 84, 72], ⟨169, true, (143411/1000000)⟩⟩]
def state114 : List Endpoint := [⟨169, true, (143411/1000000)⟩, ⟨167, true, (97639/1000000)⟩, ⟨156, true, (95889/500000)⟩, ⟨146, true, (153611/1000000)⟩, ⟨589, true, (111753/1000000)⟩, ⟨359, true, (141089/1000000)⟩, ⟨345, true, (169723/1000000)⟩, ⟨59, true, (101597/500000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 15, [95, 27, 33, 91, 51], ⟨157, true, (185979/1000000)⟩⟩, ⟨.polynomial 16, [18, 81, 33, 91, 71], ⟨59, true, (5103/25000)⟩⟩, ⟨.polynomial 82, [89, 97, 83, 41, 50, 37, 78], ⟨137, true, (56239/200000)⟩⟩, ⟨.polynomial 17, [84, 37, 50, 38, 11, 98, 79], ⟨178, true, (3961/20000)⟩⟩, ⟨.polynomial 19, [44, 97, 84, 22, 94, 98, 74], ⟨56, true, (44177/250000)⟩⟩, ⟨.polynomial 21, [62, 98, 90, 22, 94, 43, 79], ⟨236, true, (311337/1000000)⟩⟩, ⟨.polynomial 83, [27, 103, 99, 35, 64, 95, 76], ⟨46, true, (267527/1000000)⟩⟩, ⟨.polynomial 110, [59, 104, 69, 96, 100, 34, 77], ⟨67, true, (6079/50000)⟩⟩]
def state115 : List Endpoint := [⟨67, true, (6079/50000)⟩, ⟨46, true, (267527/1000000)⟩, ⟨236, true, (311337/1000000)⟩, ⟨56, true, (44177/250000)⟩, ⟨178, true, (3961/20000)⟩, ⟨137, true, (56239/200000)⟩, ⟨59, true, (5103/25000)⟩, ⟨157, true, (185979/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 84, [27, 105, 39, 97, 101, 64, 78], ⟨68, true, (265531/1000000)⟩⟩, ⟨.polynomial 85, [15, 98, 32, 3, 96, 37, 63], ⟨246, true, (20459/50000)⟩⟩, ⟨.polynomial 27, [69, 91, 101, 46, 105, 39, 78], ⟨27, true, (268173/1000000)⟩⟩, ⟨.polynomial 111, [106, 33, 90, 47, 9, 92, 79], ⟨79, true, (188703/1000000)⟩⟩, ⟨.polynomial 31, [40, 93, 62, 41, 103, 15, 80], ⟨267, true, (114069/500000)⟩⟩, ⟨.polynomial 33, [92, 100, 97, 36, 18, 94, 80], ⟨357, true, (91849/500000)⟩⟩, ⟨.polynomial 133, [69, 75, 46, 62, 52, 95, 83], ⟨47, true, (54827/200000)⟩⟩, ⟨.polynomial 135, [29, 96, 55, 63, 72, 59, 69], ⟨247, true, (59851/200000)⟩⟩]
def state116 : List Endpoint := [⟨247, true, (59851/200000)⟩, ⟨47, true, (54827/200000)⟩, ⟨357, true, (91849/500000)⟩, ⟨267, true, (114069/500000)⟩, ⟨79, true, (188703/1000000)⟩, ⟨27, true, (268173/1000000)⟩, ⟨246, true, (20459/50000)⟩, ⟨68, true, (265531/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 128, [31, 16, 27, 110, 47, 101, 93], ⟨168, true, (27779/250000)⟩⟩, ⟨.polynomial 36, [76, 17, 57, 110, 114, 63, 77], ⟨269, true, (27953/125000)⟩⟩, ⟨.polynomial 88, [24, 71, 41, 102, 105, 97, 72], ⟨479, true, (683/5000)⟩⟩, ⟨.polynomial 129, [39, 103, 32, 98, 31, 72, 73], ⟨789, true, (123093/1000000)⟩⟩, ⟨.polynomial 113, [86, 79, 98], ⟨235, false, (84279/125000)⟩⟩, ⟨.polynomial 130, [80, 86, 93], ⟨15, false, (637067/1000000)⟩⟩, ⟨.polynomial 37, [11, 117, 113], ⟨25, true, (454173/1000000)⟩⟩, ⟨.polynomial 139, [87, 116, 68], ⟨29, false, (115111/250000)⟩⟩]
def state117 : List Endpoint := [⟨29, false, (115111/250000)⟩, ⟨25, true, (454173/1000000)⟩, ⟨15, false, (637067/1000000)⟩, ⟨235, false, (84279/125000)⟩, ⟨789, true, (123093/1000000)⟩, ⟨479, true, (683/5000)⟩, ⟨269, true, (27953/125000)⟩, ⟨168, true, (27779/250000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨29, false, (115111/250000)⟩, ⟨25, true, (454173/1000000)⟩, ⟨15, false, (637067/1000000)⟩, ⟨235, false, (84279/125000)⟩, ⟨789, true, (123093/1000000)⟩, ⟨479, true, (683/5000)⟩, ⟨269, true, (27953/125000)⟩, ⟨168, true, (27779/250000)⟩, ⟨247, true, (59851/200000)⟩, ⟨47, true, (54827/200000)⟩, ⟨357, true, (91849/500000)⟩, ⟨267, true, (114069/500000)⟩, ⟨79, true, (188703/1000000)⟩, ⟨246, true, (20459/50000)⟩, ⟨68, true, (265531/1000000)⟩, ⟨67, true, (6079/50000)⟩, ⟨46, true, (267527/1000000)⟩, ⟨236, true, (311337/1000000)⟩, ⟨56, true, (44177/250000)⟩, ⟨178, true, (3961/20000)⟩, ⟨137, true, (56239/200000)⟩, ⟨59, true, (5103/25000)⟩, ⟨157, true, (185979/1000000)⟩, ⟨169, true, (143411/1000000)⟩, ⟨167, true, (97639/1000000)⟩, ⟨156, true, (95889/500000)⟩, ⟨146, true, (153611/1000000)⟩, ⟨589, true, (111753/1000000)⟩, ⟨345, true, (169723/1000000)⟩, ⟨148, true, (229021/1000000)⟩, ⟨248, true, (86991/500000)⟩, ⟨48, true, (41917/200000)⟩, ⟨358, true, (82541/500000)⟩, ⟨234, true, (85439/500000)⟩, ⟨239, true, (61899/125000)⟩, ⟨125, true, (143381/200000)⟩, ⟨78, true, (87373/250000)⟩, ⟨37, true, (80021/200000)⟩, ⟨578, true, (45863/250000)⟩, ⟨457, true, (158699/1000000)⟩, ⟨569, true, (31699/250000)⟩, ⟨347, true, (2443/12500)⟩, ⟨467, true, (134381/1000000)⟩, ⟨567, true, (56283/500000)⟩, ⟨679, true, (3743/25000)⟩, ⟨179, true, (95781/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 36, 40, 54, 64, 65, 66, 67, 68, 70, 72, 73, 74, 76, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.polynomial 38, [37, 12, 64], ⟨39, true, (42613/62500)⟩⟩, ⟨.polynomial 120, [10, 13, 6], ⟨49, true, (299719/500000)⟩⟩, ⟨.polynomial 40, [20, 76, 27], ⟨15, true, (230743/500000)⟩⟩, ⟨.polynomial 41, [77, 17, 10], ⟨18, true, (469647/1000000)⟩⟩, ⟨.polynomial 91, [78, 77, 27], ⟨19, true, (329411/1000000)⟩⟩, ⟨.polynomial 42, [41, 17, 9], ⟨89, true, (82661/125000)⟩⟩, ⟨.polynomial 43, [23, 75, 71], ⟨123, true, (497337/1000000)⟩⟩, ⟨.polynomial 93, [20, 76, 33], ⟨124, true, (655791/1000000)⟩⟩]
def state118 : List Endpoint := [⟨124, true, (655791/1000000)⟩, ⟨123, true, (497337/1000000)⟩, ⟨89, true, (82661/125000)⟩, ⟨19, true, (329411/1000000)⟩, ⟨18, true, (469647/1000000)⟩, ⟨15, true, (230743/500000)⟩, ⟨49, true, (299719/500000)⟩, ⟨39, true, (42613/62500)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 136, [79, 19, 51], ⟨256, true, (54213/125000)⟩⟩, ⟨.polynomial 46, [78, 20, 33], ⟨127, true, (418777/1000000)⟩⟩, ⟨.polynomial 48, [79, 16, 33], ⟨129, true, (92007/200000)⟩⟩, ⟨.polynomial 94, [21, 31, 33], ⟨135, true, (81359/125000)⟩⟩, ⟨.polynomial 51, [32, 76, 57], ⟨139, true, (565757/1000000)⟩⟩, ⟨.polynomial 52, [52, 74, 35], ⟨145, true, (218839/500000)⟩⟩, ⟨.polynomial 141, [56, 19, 58], ⟨469, true, (420701/1000000)⟩⟩, ⟨.polynomial 53, [37, 53, 34], ⟨158, true, (567481/1000000)⟩⟩]
def state119 : List Endpoint := [⟨158, true, (567481/1000000)⟩, ⟨469, true, (420701/1000000)⟩, ⟨145, true, (218839/500000)⟩, ⟨139, true, (565757/1000000)⟩, ⟨135, true, (81359/125000)⟩, ⟨129, true, (92007/200000)⟩, ⟨127, true, (418777/1000000)⟩, ⟨256, true, (54213/125000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 56, [13], ⟨13, true, (230743/500000)⟩⟩, ⟨.polynomial 57, [3], ⟨134, false, (281161/500000)⟩⟩, ⟨.polynomial 97, [46], ⟨135, false, (830277/1000000)⟩⟩, ⟨.polynomial 97, [7], ⟨345, false, (43641/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 30, 95, 57, 15, 7, 80], ⟨179, true, (192709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [78, 85, 33, 58, 67, 21], ⟨27, false, (11309/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [79, 86, 34, 59, 99, 75, 72], ⟨127, false, (1676/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,9, true⟩, [79, 62, 98, 32, 96, 8, 63], ⟨679, true, (30119/200000)⟩⟩]
def state120 : List Endpoint := [⟨679, true, (30119/200000)⟩, ⟨127, false, (1676/3125)⟩, ⟨27, false, (11309/31250)⟩, ⟨179, true, (192709/1000000)⟩, ⟨345, false, (43641/125000)⟩, ⟨135, false, (830277/1000000)⟩, ⟨134, false, (281161/500000)⟩, ⟨13, true, (230743/500000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [78, 47, 97, 98, 99, 46, 83], ⟨567, true, (112951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [78, 90, 94, 42, 17, 92], ⟨146, true, (30933/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [79, 91, 95, 43, 34, 67, 87], ⟨467, true, (68249/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [80, 92, 96, 44, 62, 15], ⟨156, true, (38547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [81, 93, 97, 45, 18, 48], ⟨167, true, (98633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [82, 94, 98, 46, 18, 16], ⟨169, true, (28909/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [82, 2, 99, 21, 63, 58, 97], ⟨346, true, (77647/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [83, 53, 21, 102, 64, 59, 98], ⟨347, true, (3127/15625)⟩⟩]
def state121 : List Endpoint := [⟨347, true, (3127/15625)⟩, ⟨346, true, (77647/250000)⟩, ⟨169, true, (28909/200000)⟩, ⟨167, true, (98633/1000000)⟩, ⟨156, true, (38547/200000)⟩, ⟨467, true, (68249/500000)⟩, ⟨146, true, (30933/200000)⟩, ⟨567, true, (112951/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [84, 54, 22, 103, 62, 95, 61], ⟨478, true, (25203/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [10, 4, 44, 102, 103, 93, 92], ⟨569, true, (63603/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [83, 13, 98, 54, 62, 20, 96], ⟨457, true, (40221/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [84, 14, 99, 55, 67, 19, 62], ⟨578, true, (188071/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [83, 15, 41, 97, 112, 19, 35], ⟨37, true, (201059/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [84, 16, 42, 98, 68, 33, 31], ⟨78, true, (359907/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [85, 17, 43, 99, 71, 31, 72], ⟨237, true, (63163/200000)⟩⟩, ⟨.polynomial 62, [2, 114, 49], ⟨35, true, (21213/31250)⟩⟩]
def state122 : List Endpoint := [⟨35, true, (21213/31250)⟩, ⟨237, true, (63163/200000)⟩, ⟨78, true, (359907/1000000)⟩, ⟨37, true, (201059/500000)⟩, ⟨578, true, (188071/1000000)⟩, ⟨457, true, (40221/250000)⟩, ⟨569, true, (63603/500000)⟩, ⟨478, true, (25203/200000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def kept123 : List Endpoint := [⟨35, true, (21213/31250)⟩, ⟨237, true, (63163/200000)⟩, ⟨78, true, (359907/1000000)⟩, ⟨37, true, (201059/500000)⟩, ⟨578, true, (188071/1000000)⟩, ⟨457, true, (40221/250000)⟩, ⟨569, true, (63603/500000)⟩, ⟨478, true, (25203/200000)⟩, ⟨347, true, (3127/15625)⟩, ⟨346, true, (77647/250000)⟩, ⟨169, true, (28909/200000)⟩, ⟨167, true, (98633/1000000)⟩, ⟨156, true, (38547/200000)⟩, ⟨467, true, (68249/500000)⟩, ⟨146, true, (30933/200000)⟩, ⟨567, true, (112951/1000000)⟩, ⟨679, true, (30119/200000)⟩, ⟨27, false, (11309/31250)⟩, ⟨179, true, (192709/1000000)⟩, ⟨345, false, (43641/125000)⟩, ⟨135, false, (830277/1000000)⟩, ⟨134, false, (281161/500000)⟩, ⟨13, true, (230743/500000)⟩, ⟨135, true, (81359/125000)⟩, ⟨256, true, (54213/125000)⟩, ⟨123, true, (497337/1000000)⟩, ⟨49, true, (299719/500000)⟩, ⟨25, true, (454173/1000000)⟩, ⟨15, false, (637067/1000000)⟩, ⟨235, false, (84279/125000)⟩, ⟨479, true, (683/5000)⟩, ⟨269, true, (27953/125000)⟩, ⟨47, true, (54827/200000)⟩, ⟨267, true, (114069/500000)⟩, ⟨79, true, (188703/1000000)⟩, ⟨246, true, (20459/50000)⟩, ⟨67, true, (6079/50000)⟩, ⟨46, true, (267527/1000000)⟩, ⟨56, true, (44177/250000)⟩, ⟨178, true, (3961/20000)⟩, ⟨137, true, (56239/200000)⟩, ⟨59, true, (5103/25000)⟩, ⟨157, true, (185979/1000000)⟩, ⟨345, true, (169723/1000000)⟩, ⟨148, true, (229021/1000000)⟩, ⟨248, true, (86991/500000)⟩, ⟨358, true, (82541/500000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked123 : references state122 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 28, 31, 33, 38, 41, 42, 43, 45, 46, 49, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 68, 69, 70, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept123 := by decide +kernel

def steps123 : List Step := [⟨.polynomial 0, [3, 34, 64], ⟨39, true, (683821/1000000)⟩⟩, ⟨.polynomial 63, [33, 76, 6], ⟨45, true, (528019/1000000)⟩⟩, ⟨.polynomial 99, [39, 76, 16], ⟨14, true, (64399/125000)⟩⟩, ⟨.polynomial 100, [41, 77, 15], ⟨15, true, (462443/1000000)⟩⟩, ⟨.polynomial 65, [79, 6, 8], ⟨58, true, (320489/500000)⟩⟩, ⟨.polynomial 66, [79, 41, 16], ⟨17, true, (313213/1000000)⟩⟩, ⟨.polynomial 1, [80, 79, 16], ⟨19, true, (66109/200000)⟩⟩, ⟨.polynomial 115, [8, 75, 71], ⟨239, true, (100363/200000)⟩⟩]
def state123 : List Endpoint := [⟨239, true, (100363/200000)⟩, ⟨19, true, (66109/200000)⟩, ⟨17, true, (313213/1000000)⟩, ⟨58, true, (320489/500000)⟩, ⟨15, true, (462443/1000000)⟩, ⟨14, true, (64399/125000)⟩, ⟨45, true, (528019/1000000)⟩, ⟨39, true, (683821/1000000)⟩] ++ kept123
theorem checked123 : replayWithCorners facts clauses kept123 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 101, [43, 77, 22], ⟨124, true, (131369/200000)⟩⟩, ⟨.polynomial 142, [33, 78, 21], ⟨125, true, (719439/1000000)⟩⟩, ⟨.polynomial 137, [81, 43, 25], ⟨256, true, (434089/1000000)⟩⟩, ⟨.polynomial 69, [80, 44, 22], ⟨127, true, (419771/1000000)⟩⟩, ⟨.polynomial 71, [81, 43, 22], ⟨129, true, (461169/1000000)⟩⟩, ⟨.polynomial 2, [53, 77, 31], ⟨139, true, (70863/125000)⟩⟩, ⟨.polynomial 3, [19, 75, 56], ⟨145, true, (439863/1000000)⟩⟩, ⟨.polynomial 122, [20, 28, 30], ⟨456, true, (410333/1000000)⟩⟩]
def state124 : List Endpoint := [⟨456, true, (410333/1000000)⟩, ⟨145, true, (439863/1000000)⟩, ⟨139, true, (70863/125000)⟩, ⟨129, true, (461169/1000000)⟩, ⟨127, true, (419771/1000000)⟩, ⟨256, true, (434089/1000000)⟩, ⟨125, true, (719439/1000000)⟩, ⟨124, true, (131369/200000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 103, [77, 46, 34], ⟨149, true, (422309/1000000)⟩⟩, ⟨.polynomial 74, [30, 47, 33], ⟨469, true, (423693/1000000)⟩⟩, ⟨.polynomial 123, [60, 22, 57], ⟨158, true, (5721/10000)⟩⟩, ⟨.polynomial 138, [46, 88, 95, 8, 71], ⟨26, true, (98421/1000000)⟩⟩, ⟨.polynomial 104, [47, 7, 96, 90, 72], ⟨29, true, (140229/500000)⟩⟩, ⟨.polynomial 124, [46, 66, 93, 12, 72], ⟨234, true, (175871/1000000)⟩⟩, ⟨.polynomial 134, [0, 45, 47, 65, 43], ⟨235, true, (176837/500000)⟩⟩, ⟨.polynomial 106, [48, 69, 95, 46, 52], ⟨138, true, (52887/250000)⟩⟩]
def state125 : List Endpoint := [⟨138, true, (52887/250000)⟩, ⟨235, true, (176837/500000)⟩, ⟨234, true, (175871/1000000)⟩, ⟨29, true, (140229/500000)⟩, ⟨26, true, (98421/1000000)⟩, ⟨158, true, (5721/10000)⟩, ⟨469, true, (423693/1000000)⟩, ⟨149, true, (422309/1000000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.polynomial 76, [67, 0, 90, 47, 45], ⟨358, true, (34299/200000)⟩⟩, ⟨.polynomial 107, [3, 69, 16, 91, 46], ⟨248, true, (180261/1000000)⟩⟩, ⟨.polynomial 7, [93, 89, 92, 11, 45], ⟨148, true, (234861/1000000)⟩⟩, ⟨.polynomial 126, [36, 90, 93, 11, 46], ⟨468, true, (192037/1000000)⟩⟩, ⟨.polynomial 109, [28, 91, 26, 3, 83], ⟨345, true, (175337/1000000)⟩⟩, ⟨.polynomial 140, [29, 91, 70, 0, 85], ⟨359, true, (143361/1000000)⟩⟩, ⟨.polynomial 12, [21, 95, 99, 97, 83], ⟨146, true, (77407/500000)⟩⟩, ⟨.polynomial 13, [21, 96, 100, 54, 84], ⟨156, true, (48273/250000)⟩⟩]
def state126 : List Endpoint := [⟨156, true, (48273/250000)⟩, ⟨146, true, (77407/500000)⟩, ⟨359, true, (143361/1000000)⟩, ⟨345, true, (175337/1000000)⟩, ⟨468, true, (192037/1000000)⟩, ⟨148, true, (234861/1000000)⟩, ⟨248, true, (180261/1000000)⟩, ⟨358, true, (34299/200000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def kept127 : List Endpoint := [⟨156, true, (48273/250000)⟩, ⟨146, true, (77407/500000)⟩, ⟨359, true, (143361/1000000)⟩, ⟨345, true, (175337/1000000)⟩, ⟨468, true, (192037/1000000)⟩, ⟨148, true, (234861/1000000)⟩, ⟨248, true, (180261/1000000)⟩, ⟨358, true, (34299/200000)⟩, ⟨138, true, (52887/250000)⟩, ⟨235, true, (176837/500000)⟩, ⟨29, true, (140229/500000)⟩, ⟨26, true, (98421/1000000)⟩, ⟨158, true, (5721/10000)⟩, ⟨469, true, (423693/1000000)⟩, ⟨149, true, (422309/1000000)⟩, ⟨456, true, (410333/1000000)⟩, ⟨145, true, (439863/1000000)⟩, ⟨139, true, (70863/125000)⟩, ⟨129, true, (461169/1000000)⟩, ⟨127, true, (419771/1000000)⟩, ⟨256, true, (434089/1000000)⟩, ⟨125, true, (719439/1000000)⟩, ⟨124, true, (131369/200000)⟩, ⟨239, true, (100363/200000)⟩, ⟨19, true, (66109/200000)⟩, ⟨17, true, (313213/1000000)⟩, ⟨58, true, (320489/500000)⟩, ⟨15, true, (462443/1000000)⟩, ⟨14, true, (64399/125000)⟩, ⟨39, true, (683821/1000000)⟩, ⟨35, true, (21213/31250)⟩, ⟨78, true, (359907/1000000)⟩, ⟨37, true, (201059/500000)⟩, ⟨457, true, (40221/250000)⟩, ⟨569, true, (63603/500000)⟩, ⟨478, true, (25203/200000)⟩, ⟨347, true, (3127/15625)⟩, ⟨567, true, (112951/1000000)⟩, ⟨679, true, (30119/200000)⟩, ⟨27, false, (11309/31250)⟩, ⟨179, true, (192709/1000000)⟩, ⟨135, false, (830277/1000000)⟩, ⟨13, true, (230743/500000)⟩, ⟨123, true, (497337/1000000)⟩, ⟨49, true, (299719/500000)⟩, ⟨25, true, (454173/1000000)⟩, ⟨15, false, (637067/1000000)⟩, ⟨479, true, (683/5000)⟩, ⟨79, true, (188703/1000000)⟩, ⟨137, true, (56239/200000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked127 : references state126 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40, 47, 48, 49, 50, 52, 54, 57, 58, 59, 60, 62, 66, 72, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108] = some kept127 := by decide +kernel

def steps127 : List Step := [⟨.polynomial 131, [69, 49, 19, 66, 55], ⟨167, true, (49387/500000)⟩⟩, ⟨.polynomial 80, [70, 18, 19, 67, 56], ⟨169, true, (144867/1000000)⟩⟩, ⟨.polynomial 15, [76, 21, 27, 73, 41], ⟨157, true, (94183/500000)⟩⟩, ⟨.polynomial 16, [13, 64, 27, 73, 56], ⟨59, true, (205539/1000000)⟩⟩, ⟨.polynomial 82, [72, 78, 66, 34, 40, 31, 61], ⟨137, true, (285169/1000000)⟩⟩, ⟨.polynomial 17, [67, 31, 40, 32, 10, 79, 62], ⟨178, true, (25313/125000)⟩⟩, ⟨.polynomial 19, [27, 78, 67, 17, 76, 79, 59], ⟨56, true, (7089/40000)⟩⟩, ⟨.polynomial 21, [50, 79, 73, 17, 76, 36, 63], ⟨236, true, (9801/31250)⟩⟩]
def state127 : List Endpoint := [⟨236, true, (9801/31250)⟩, ⟨56, true, (7089/40000)⟩, ⟨178, true, (25313/125000)⟩, ⟨137, true, (285169/1000000)⟩, ⟨59, true, (205539/1000000)⟩, ⟨157, true, (94183/500000)⟩, ⟨169, true, (144867/1000000)⟩, ⟨167, true, (49387/500000)⟩] ++ kept127
theorem checked127 : replayWithCorners facts clauses kept127 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.polynomial 83, [21, 83, 80, 30, 52, 77, 61], ⟨46, true, (271443/1000000)⟩⟩, ⟨.polynomial 110, [47, 84, 57, 78, 81, 28, 62], ⟨67, true, (122647/1000000)⟩⟩, ⟨.polynomial 27, [55, 72, 81, 38, 84, 32, 61], ⟨27, true, (67737/250000)⟩⟩, ⟨.polynomial 111, [85, 25, 71, 39, 7, 73, 62], ⟨79, true, (38089/200000)⟩⟩, ⟨.polynomial 31, [32, 74, 49, 34, 83, 13, 63], ⟨267, true, (46207/200000)⟩⟩, ⟨.polynomial 33, [73, 81, 78, 29, 15, 75, 63], ⟨357, true, (7393/40000)⟩⟩, ⟨.polynomial 133, [56, 61, 38, 50, 43, 76, 66], ⟨47, true, (279399/1000000)⟩⟩, ⟨.polynomial 135, [24, 77, 36, 51, 58, 48, 56], ⟨247, true, (77349/250000)⟩⟩]
def state128 : List Endpoint := [⟨247, true, (77349/250000)⟩, ⟨47, true, (279399/1000000)⟩, ⟨357, true, (7393/40000)⟩, ⟨267, true, (46207/200000)⟩, ⟨79, true, (38089/200000)⟩, ⟨27, true, (67737/250000)⟩, ⟨67, true, (122647/1000000)⟩, ⟨46, true, (271443/1000000)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def steps129 : List Step := [⟨.polynomial 36, [61, 14, 37, 88, 91, 50, 62], ⟨269, true, (28359/125000)⟩⟩, ⟨.polynomial 88, [20, 57, 33, 82, 85, 77, 58], ⟨479, true, (69727/500000)⟩⟩, ⟨.polynomial 129, [30, 83, 26, 78, 25, 58, 59], ⟨789, true, (127581/1000000)⟩⟩, ⟨.polynomial 38, [51, 7, 84], ⟨39, true, (685563/1000000)⟩⟩, ⟨.polynomial 39, [5, 94, 53], ⟨45, true, (533283/1000000)⟩⟩, ⟨.polynomial 40, [14, 94, 21], ⟨15, true, (463317/1000000)⟩⟩, ⟨.polynomial 114, [95, 12, 21], ⟨17, true, (314421/1000000)⟩⟩, ⟨.polynomial 91, [96, 95, 21], ⟨19, true, (330867/1000000)⟩⟩]
def state129 : List Endpoint := [⟨19, true, (330867/1000000)⟩, ⟨17, true, (314421/1000000)⟩, ⟨15, true, (463317/1000000)⟩, ⟨45, true, (533283/1000000)⟩, ⟨39, true, (685563/1000000)⟩, ⟨789, true, (127581/1000000)⟩, ⟨479, true, (69727/500000)⟩, ⟨269, true, (28359/125000)⟩] ++ state128
theorem checked129 : replayWithCorners facts clauses state128 steps129 = some state129 := by
  decide +kernel

def kept130 : List Endpoint := [⟨19, true, (330867/1000000)⟩, ⟨17, true, (314421/1000000)⟩, ⟨15, true, (463317/1000000)⟩, ⟨45, true, (533283/1000000)⟩, ⟨39, true, (685563/1000000)⟩, ⟨789, true, (127581/1000000)⟩, ⟨479, true, (69727/500000)⟩, ⟨269, true, (28359/125000)⟩, ⟨247, true, (77349/250000)⟩, ⟨47, true, (279399/1000000)⟩, ⟨357, true, (7393/40000)⟩, ⟨267, true, (46207/200000)⟩, ⟨79, true, (38089/200000)⟩, ⟨27, true, (67737/250000)⟩, ⟨46, true, (271443/1000000)⟩, ⟨236, true, (9801/31250)⟩, ⟨178, true, (25313/125000)⟩, ⟨137, true, (285169/1000000)⟩, ⟨157, true, (94183/500000)⟩, ⟨169, true, (144867/1000000)⟩, ⟨167, true, (49387/500000)⟩, ⟨156, true, (48273/250000)⟩, ⟨345, true, (175337/1000000)⟩, ⟨468, true, (192037/1000000)⟩, ⟨148, true, (234861/1000000)⟩, ⟨248, true, (180261/1000000)⟩, ⟨358, true, (34299/200000)⟩, ⟨235, true, (176837/500000)⟩, ⟨456, true, (410333/1000000)⟩, ⟨256, true, (434089/1000000)⟩, ⟨239, true, (100363/200000)⟩, ⟨58, true, (320489/500000)⟩, ⟨78, true, (359907/1000000)⟩, ⟨37, true, (201059/500000)⟩, ⟨457, true, (40221/250000)⟩, ⟨347, true, (3127/15625)⟩, ⟨179, true, (192709/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked130 : references state129 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 39, 44, 47, 50, 55, 56, 57, 60, 64, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99] = some kept130 := by decide +kernel

def steps130 : List Step := [⟨.polynomial 42, [32, 12, 5], ⟨89, true, (677933/1000000)⟩⟩, ⟨.polynomial 43, [16, 54, 52], ⟨123, true, (31227/62500)⟩⟩, ⟨.polynomial 45, [31, 55, 23], ⟨125, true, (720181/1000000)⟩⟩, ⟨.polynomial 46, [56, 14, 23], ⟨127, true, (422809/1000000)⟩⟩, ⟨.polynomial 48, [57, 11, 23], ⟨129, true, (464739/1000000)⟩⟩, ⟨.polynomial 51, [22, 55, 41], ⟨139, true, (285439/500000)⟩⟩, ⟨.polynomial 52, [40, 53, 24], ⟨145, true, (1769/4000)⟩⟩, ⟨.polynomial 52, [45, 54, 25], ⟨457, false, (276813/1000000)⟩⟩]
def state130 : List Endpoint := [⟨457, false, (276813/1000000)⟩, ⟨145, true, (1769/4000)⟩, ⟨139, true, (285439/500000)⟩, ⟨129, true, (464739/1000000)⟩, ⟨127, true, (422809/1000000)⟩, ⟨125, true, (720181/1000000)⟩, ⟨123, true, (31227/62500)⟩, ⟨89, true, (677933/1000000)⟩] ++ kept130
theorem checked130 : replayWithCorners facts clauses kept130 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.polynomial 143, [55, 14, 44], ⟨149, true, (425163/1000000)⟩⟩, ⟨.polynomial 121, [25, 45, 14], ⟨189, true, (261397/500000)⟩⟩, ⟨.polynomial 56, [12], ⟨13, true, (463317/1000000)⟩⟩, ⟨.polynomial 57, [4], ⟨134, false, (2231/4000)⟩⟩, ⟨.polynomial 97, [34], ⟨135, false, (824663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 23, 71, 46, 13, 7, 59], ⟨179, true, (193863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [57, 64, 26, 47, 73, 56, 54], ⟨127, false, (536117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [57, 66, 68, 30, 23, 50, 62], ⟨467, true, (34647/250000)⟩⟩]
def state131 : List Endpoint := [⟨467, true, (34647/250000)⟩, ⟨127, false, (536117/1000000)⟩, ⟨179, true, (193863/1000000)⟩, ⟨135, false, (824663/1000000)⟩, ⟨134, false, (2231/4000)⟩, ⟨13, true, (463317/1000000)⟩, ⟨189, true, (261397/500000)⟩, ⟨149, true, (425163/1000000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def steps132 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [58, 67, 69, 31, 12, 33], ⟨167, true, (49881/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [59, 68, 70, 32, 12, 11], ⟨169, true, (14593/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [59, 36, 14, 73, 43, 67, 42], ⟨478, true, (64151/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [4, 2, 30, 72, 73, 65, 64], ⟨569, true, (127611/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [59, 6, 70, 37, 42, 13, 68], ⟨457, true, (81603/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [58, 7, 27, 68, 59, 67], ⟨157, false, (289847/1000000)⟩⟩]
def state132 : List Endpoint := [⟨157, false, (289847/1000000)⟩, ⟨457, true, (81603/500000)⟩, ⟨569, true, (127611/1000000)⟩, ⟨478, true, (64151/500000)⟩, ⟨169, true, (14593/100000)⟩, ⟨167, true, (49881/500000)⟩] ++ state131
theorem checked132 : replayWithCorners facts clauses state131 steps132 = some state132 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-685563/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-463317/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-320489/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-677933/1000000),[])]
def factor4 : Polynomial := [((466717/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-463317/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-330867/1000000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-176837/500000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-100363/200000),[])]
def factor9 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-31227/62500),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-180261/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-279/1000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-720181/1000000),[])]
def factor13 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-464739/1000000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-34299/200000),[])]
def factor16 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((2231/4000),[])]
def factor17 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((824663/1000000),[])]
def factor18 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-285439/500000),[])]
def factor19 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor20 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-234861/1000000),[])]
def factor21 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-261397/500000),[])]
def factor22 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-425163/1000000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-9801/31250),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-192037/1000000),[])]
def factor26 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((589667/1000000),[]), (1,[3, 6])]
def factor27 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-127611/1000000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-14593/100000),[])]
def factor29 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-271443/1000000),[])]
def factor32 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-67737/250000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-64151/500000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((418397/500000),[]), (1,[3, 8])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), ((-723187/1000000),[]), (-1,[3, 8])]
def factor36 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-193863/1000000),[])]
def factor38 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-314421/1000000),[])]
def factor39 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((289847/1000000),[])]
def factor40 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-279399/1000000),[])]
def factor41 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-46207/200000),[])]
def factor42 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-34647/250000),[])]
def factor43 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor44 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state132, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (685563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((685563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (463317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((463317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (320489/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((320489/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (677933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((677933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (533283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((533283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (463317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((463317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (330867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((330867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (176837/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((176837/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (100363/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((100363/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (31227/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((31227/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (180261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((180261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (720181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((720181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (464739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((464739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (34299/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((34299/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (2231/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((2231/4000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (824663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((824663/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (285439/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((285439/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (234861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((234861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (261397/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((261397/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (425163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((425163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (9801/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((9801/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (192037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((192037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (410333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((410333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (127611/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((127611/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (14593/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((14593/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (271443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((271443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (67737/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((67737/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (64151/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((64151/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (81603/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((81603/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, false, (276813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,7)) ≤ (((276813/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (193863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((193863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (314421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((314421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (289847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((289847/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (279399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((279399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (46207/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((46207/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (34647/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((34647/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(47183/250000)), ((153433/1000000),(15323/50000)), ((35053/50000),(214119/250000)), ((86921/200000),(92707/200000)), ((428771/500000),(217841/250000)), ((362891/500000),(736521/1000000)), ((151709/1000000),(232627/1000000)), ((88429/200000),(124369/250000)), ((68499/125000),(34447/50000)), ((309089/500000),(358247/500000)), ((220529/250000),(248383/250000)), ((31/251),(134549/500000)), ((129599/250000),(266109/500000)), ((19913/20000),1)]

def box0 : Box := [((31/251),(86973/250000)), ((31/251),(31657/55000)), ((35053/50000),(220/251)), ((23343/55000),(771477/1000000)), ((76913/125000),(220/251)), ((163027/250000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((773459/1000000),1), ((31/251),(71019/125000)), ((31/251),(31657/55000)), ((412283/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(35053/50000)⟩, ⟨0,13,true,(412283/500000)⟩, ⟨1,0,false,(86973/250000)⟩, ⟨1,5,true,(163027/250000)⟩, ⟨2,11,false,(71019/125000)⟩, ⟨3,10,true,(773459/1000000)⟩, ⟨4,3,false,(771477/1000000)⟩, ⟨5,4,true,(76913/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(60331/200000)), ((31/251),(15323/50000)), ((35053/50000),(220/251)), ((23343/55000),(771477/1000000)), ((143681/200000),(220/251)), ((139669/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((773459/1000000),1), ((31/251),(70727/125000)), ((87881/200000),(31657/55000)), ((412283/500000),1)]
def cutGroup1 : List Cut := [⟨6,0,false,(60331/200000)⟩, ⟨6,5,true,(139669/200000)⟩, ⟨6,12,true,(87881/200000)⟩, ⟨7,1,false,(522821/1000000)⟩, ⟨8,1,false,(9367/25000)⟩, ⟨9,1,false,(15323/50000)⟩, ⟨10,11,false,(70727/125000)⟩, ⟨11,4,true,(143681/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(60331/200000)), ((31/251),(15323/50000)), ((35053/50000),(214119/250000)), ((86921/200000),(771477/1000000)), ((389239/500000),(220/251)), ((362891/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((220529/250000),1), ((31/251),(230189/500000)), ((487041/1000000),(31657/55000)), ((412283/500000),1)]
def cutGroup2 : List Cut := [⟨12,4,true,(389239/500000)⟩, ⟨12,5,true,(362891/500000)⟩, ⟨13,12,true,(487041/1000000)⟩, ⟨14,2,false,(214119/250000)⟩, ⟨14,3,true,(86921/200000)⟩, ⟨14,10,true,(173893/200000)⟩, ⟨14,11,false,(230189/500000)⟩, ⟨15,10,true,(220529/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(60331/200000)), ((31/251),(15323/50000)), ((35053/50000),(214119/250000)), ((86921/200000),(92707/200000)), ((389239/500000),(217841/250000)), ((362891/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((220529/250000),(248383/250000)), ((31/251),(18177/62500)), ((487041/1000000),(31657/55000)), ((452287/500000),1)]
def cutGroup3 : List Cut := [⟨16,3,false,(529593/1000000)⟩, ⟨17,4,false,(217841/250000)⟩, ⟨18,13,true,(452287/500000)⟩, ⟨19,10,false,(248383/250000)⟩, ⟨19,11,false,(3601/10000)⟩, ⟨20,11,false,(335627/1000000)⟩, ⟨21,11,false,(18177/62500)⟩, ⟨22,3,false,(92707/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(60331/200000)), ((31/251),(15323/50000)), ((35053/50000),(214119/250000)), ((86921/200000),(92707/200000)), ((428771/500000),(217841/250000)), ((362891/500000),(736521/1000000)), ((31/251),(208637/500000)), ((427891/1000000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((220529/250000),(248383/250000)), ((31/251),(18177/62500)), ((129599/250000),(266109/500000)), ((19913/20000),1)]
def cutGroup4 : List Cut := [⟨22,5,false,(153003/200000)⟩, ⟨22,12,true,(129599/250000)⟩, ⟨22,13,true,(245837/250000)⟩, ⟨23,4,true,(428771/500000)⟩, ⟨23,5,false,(736521/1000000)⟩, ⟨23,12,false,(266109/500000)⟩, ⟨23,13,true,(19913/20000)⟩, ⟨24,7,true,(427891/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(47183/250000)), ((31/251),(15323/50000)), ((35053/50000),(214119/250000)), ((86921/200000),(92707/200000)), ((428771/500000),(217841/250000)), ((362891/500000),(736521/1000000)), ((151709/1000000),(232627/1000000)), ((427891/1000000),(124369/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((220529/250000),(248383/250000)), ((31/251),(134549/500000)), ((129599/250000),(266109/500000)), ((19913/20000),1)]
def cutGroup5 : List Cut := [⟨25,11,false,(134549/500000)⟩, ⟨26,6,false,(137973/500000)⟩, ⟨27,7,false,(638463/1000000)⟩, ⟨28,7,false,(598939/1000000)⟩, ⟨29,6,true,(151709/1000000)⟩, ⟨30,6,false,(232627/1000000)⟩, ⟨30,7,false,(124369/250000)⟩, ⟨31,0,false,(47183/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(47183/250000)), ((153433/1000000),(15323/50000)), ((35053/50000),(214119/250000)), ((86921/200000),(92707/200000)), ((428771/500000),(217841/250000)), ((362891/500000),(736521/1000000)), ((151709/1000000),(232627/1000000)), ((88429/200000),(124369/250000)), ((46793/125000),(34447/50000)), ((533069/1000000),(358247/500000)), ((220529/250000),(248383/250000)), ((31/251),(134549/500000)), ((129599/250000),(266109/500000)), ((19913/20000),1)]
def cutGroup6 : List Cut := [⟨31,7,true,(88429/200000)⟩, ⟨32,1,true,(153433/1000000)⟩, ⟨32,9,true,(533069/1000000)⟩, ⟨33,8,false,(382921/500000)⟩, ⟨34,8,false,(34447/50000)⟩, ⟨35,8,true,(46793/125000)⟩, ⟨36,9,false,(736521/1000000)⟩, ⟨37,9,false,(358247/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨38,8,true,(512909/1000000)⟩, ⟨39,9,true,(275899/500000)⟩, ⟨40,9,true,(56247/100000)⟩, ⟨41,8,true,(68499/125000)⟩, ⟨42,9,true,(600743/1000000)⟩, ⟨43,9,true,(309089/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state132, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state132, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor44.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor44 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCQS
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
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
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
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
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hkept123 := retain_endpoints hstate122 retainChecked123
  have hstate123 := replayWithCorners_sound hs hx hr hkept123 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hkept127 := retain_endpoints hstate126 retainChecked127
  have hstate127 := replayWithCorners_sound hs hx hr hkept127 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  have hstate129 := replayWithCorners_sound hs hx hr hstate128 checked129
  have hkept130 := retain_endpoints hstate129 retainChecked130
  have hstate130 := replayWithCorners_sound hs hx hr hkept130 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  have hstate132 := replayWithCorners_sound hs hx hr hstate131 checked132
  exact coordinate_false p hbox hs hstate132


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmpmm
