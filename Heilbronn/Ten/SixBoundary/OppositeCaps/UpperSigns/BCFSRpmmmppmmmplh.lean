module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmpl

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmplh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmplh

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

open UpperSigns.BC_FS (base)

def splitBox : Box := [((15529/125000),(574467/1000000)), ((125803/1000000),(136053/250000)), ((455787/1000000),(874197/1000000)), ((425533/1000000),(863479/1000000)), ((450547/1000000),(874197/1000000)), ((425483/1000000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((8197/10000),1), ((240561/687500),(31657/55000)), ((125803/1000000),(411921/1000000)), ((793777/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-597730539/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-16574965077/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((12854972747/4400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-361503618631/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-69151416419/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-240061855327/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-14318563707/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-15166200859/687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-56363256803/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((473581972047/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((169376605173/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨358, false, (376219971/687500000)⟩, ⟨135, false, (874197/1000000)⟩, ⟨345, false, (13718440749/25000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨279, false, (739739/2000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨128, false, (9099867379193/11000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (374197/500000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨49, false, (837863430297/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨34, false, (206780105841/250000000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨345, true, (125803/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (222267631159/687500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (6662132168377/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((6662132168377/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (7046439311389/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((7046439311389/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11490214197/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11490214197/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11489889453/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11489889453/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (169376605173/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((169376605173/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (376219971/687500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((376219971/687500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (13718440749/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((13718440749/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (739739/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((739739/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (487924428447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((487924428447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9099867379193/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9099867379193/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (374197/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((374197/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (1064374914259/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((1064374914259/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (837863430297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((837863430297/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (6329857277811/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6329857277811/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (206780105841/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((206780105841/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1581452667939/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1581452667939/2750000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (93218524301/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-93218524301/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (8510115787/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-8510115787/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125803/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125803/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (8509785803/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-8509785803/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (222267631159/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-222267631159/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (8,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (8,2,0,1,9) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 2 0 1 9 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    signed_clause hs C94.terms (by simpa [C94.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [51, 42, 33], ⟨349, true, (209523/500000)⟩⟩, ⟨.polynomial 1, [88, 80, 86, 83, 24], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [87, 56, 85, 60, 14], ⟨29, true, (109383/1000000)⟩⟩, ⟨.polynomial 3, [68, 62, 65, 64, 17], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [86, 54, 84, 57, 25], ⟨358, true, (120467/1000000)⟩⟩, ⟨.polynomial 5, [54, 48, 53, 52, 10], ⟨356, true, (133561/1000000)⟩⟩, ⟨.polynomial 6, [69, 44, 68, 45, 20], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [59, 46, 57, 48, 15], ⟨148, true, (119399/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (119399/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (133561/1000000)⟩, ⟨358, true, (120467/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (109383/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (209523/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 68, 85, 80, 31], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [58, 48, 4, 50, 10], ⟨345, true, (76611/500000)⟩⟩, ⟨.polynomial 10, [95, 46, 84, 76, 21], ⟨14, true, (134277/1000000)⟩⟩, ⟨.polynomial 11, [9, 41, 85, 60, 16], ⟨15, true, (1716/15625)⟩⟩, ⟨.polynomial 12, [82, 37, 67, 54, 22], ⟨378, true, (140303/1000000)⟩⟩, ⟨.polynomial 13, [70, 38, 68, 39, 23], ⟨678, true, (18707/200000)⟩⟩, ⟨.polynomial 14, [94, 53, 90, 64, 20], ⟨48, true, (51179/500000)⟩⟩, ⟨.polynomial 15, [84, 8, 69, 65, 19], ⟨248, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (21567/200000)⟩, ⟨48, true, (51179/500000)⟩, ⟨678, true, (18707/200000)⟩, ⟨378, true, (140303/1000000)⟩, ⟨15, true, (1716/15625)⟩, ⟨14, true, (134277/1000000)⟩, ⟨345, true, (76611/500000)⟩, ⟨357, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 52, 90, 78, 33], ⟨129, true, (22691/200000)⟩⟩, ⟨.polynomial 17, [85, 42, 71, 59, 21], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 18, [53, 15, 91, 80, 3, 14, 27], ⟨46, true, (100821/1000000)⟩⟩, ⟨.polynomial 19, [56, 73, 53, 2, 11, 1, 32], ⟨178, true, (103811/1000000)⟩⟩, ⟨.polynomial 20, [87, 63, 81, 19, 85, 68, 35], ⟨456, true, (121413/1000000)⟩⟩, ⟨.polynomial 21, [86, 63, 78, 20, 85, 64, 36], ⟨467, true, (983/10000)⟩⟩, ⟨.polynomial 22, [108, 59, 82, 11, 99, 88, 25], ⟨27, true, (6789/50000)⟩⟩, ⟨.polynomial 23, [105, 60, 11, 74, 21, 63, 30], ⟨47, true, (114391/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (114391/1000000)⟩, ⟨27, true, (6789/50000)⟩, ⟨467, true, (983/10000)⟩, ⟨456, true, (121413/1000000)⟩, ⟨178, true, (103811/1000000)⟩, ⟨46, true, (100821/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (22691/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 98, 102, 69, 105, 54, 44], ⟨169, true, (22629/200000)⟩⟩, ⟨.polynomial 25, [2, 102, 85], ⟨25, true, (16089/50000)⟩⟩, ⟨.polynomial 26, [2, 103, 66], ⟨45, true, (300391/1000000)⟩⟩, ⟨.polynomial 27, [98, 88, 21], ⟨235, true, (319561/1000000)⟩⟩, ⟨.polynomial 28, [93, 89, 7], ⟨245, true, (307413/1000000)⟩⟩, ⟨.polynomial 29, [94, 86, 7], ⟨247, true, (2843/10000)⟩⟩, ⟨.polynomial 30, [90, 12, 57], ⟨259, true, (317143/1000000)⟩⟩, ⟨.polynomial 31, [88, 87, 17], ⟨278, true, (55907/200000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (55907/200000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨247, true, (2843/10000)⟩, ⟨245, true, (307413/1000000)⟩, ⟨235, true, (319561/1000000)⟩, ⟨45, true, (300391/1000000)⟩, ⟨25, true, (16089/50000)⟩, ⟨169, true, (22629/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨278, true, (55907/200000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨247, true, (2843/10000)⟩, ⟨245, true, (307413/1000000)⟩, ⟨235, true, (319561/1000000)⟩, ⟨45, true, (300391/1000000)⟩, ⟨25, true, (16089/50000)⟩, ⟨169, true, (22629/200000)⟩, ⟨47, true, (114391/1000000)⟩, ⟨27, true, (6789/50000)⟩, ⟨178, true, (103811/1000000)⟩, ⟨46, true, (100821/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (51179/500000)⟩, ⟨678, true, (18707/200000)⟩, ⟨378, true, (140303/1000000)⟩, ⟨15, true, (1716/15625)⟩, ⟨14, true, (134277/1000000)⟩, ⟨345, true, (76611/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (119399/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (133561/1000000)⟩, ⟨349, true, (209523/500000)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 32, 33, 34, 35, 36, 37, 41, 43, 45, 46, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 88, 89, 92, 93, 94, 97, 98, 101, 102, 103, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 119] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [20, 57, 44], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 33, [62, 59, 8], ⟨139, true, (59829/200000)⟩⟩, ⟨.polynomial 34, [18, 59, 44], ⟨389, true, (326303/1000000)⟩⟩, ⟨.polynomial 35, [18, 46, 45], ⟨689, true, (55907/200000)⟩⟩, ⟨.polynomial 36, [0, 29], ⟨168, true, (114041/1000000)⟩⟩, ⟨.polynomial 37, [22], ⟨13, true, (1716/15625)⟩⟩, ⟨.polynomial 38, [62], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (423389/500000)⟩⟩]
def state4 : List Endpoint := [⟨135, false, (423389/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (1716/15625)⟩, ⟨168, true, (114041/1000000)⟩, ⟨689, true, (55907/200000)⟩, ⟨389, true, (326303/1000000)⟩, ⟨139, true, (59829/200000)⟩, ⟨359, true, (317143/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [70], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 81, 20, 94, 91, 83, 72], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 79, 90, 19, 94, 14], ⟨357, true, (13661/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 80, 91, 20, 25, 24, 65], ⟨478, true, (4813/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [51, 79, 89, 97, 17, 15, 66], ⟨456, true, (161213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 80, 90, 98, 21, 15, 1], ⟨467, true, (129601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 37, 95, 97, 92, 12, 61], ⟨169, true, (158791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 5, 92, 98, 94, 75, 25], ⟨167, true, (124807/1000000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (124807/1000000)⟩, ⟨169, true, (158791/1000000)⟩, ⟨467, true, (129601/1000000)⟩, ⟨456, true, (161213/1000000)⟩, ⟨478, true, (4813/50000)⟩, ⟨357, true, (13661/100000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 71, 96, 24, 94, 67, 63], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [51, 4, 87, 89, 103, 35, 34], ⟨16, true, (100831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [52, 5, 88, 90, 89, 19], ⟨269, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [53, 6, 89, 91, 52, 72], ⟨469, false, (62601/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 70, 32, 22, 94, 83, 17], ⟨378, true, (168873/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 17, 2, 88, 24, 75, 74], ⟨456, true, (161561/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 64, 34, 22, 25, 76, 75], ⟨457, true, (115809/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 72, 84, 46, 110, 29, 109], ⟨26, true, (59063/500000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (59063/500000)⟩, ⟨457, true, (115809/1000000)⟩, ⟨456, true, (161561/1000000)⟩, ⟨378, true, (168873/1000000)⟩, ⟨469, false, (62601/100000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (100831/1000000)⟩, ⟨179, true, (118069/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [16, 73, 85, 47, 108, 18], ⟨36, true, (93543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 73, 85, 14, 112, 31, 111], ⟨27, true, (168379/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 11, 84, 87, 88, 25], ⟨356, true, (138797/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 12, 85, 88, 90, 48, 49], ⟨468, true, (49209/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [57, 70, 85, 7, 102, 59], ⟨278, false, (62601/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 77, 81, 6, 40, 110, 11], ⟨67, true, (64833/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 13, 80, 82, 2, 25, 26], ⟨678, true, (26053/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 74, 81, 17, 49, 13, 109], ⟨17, true, (20059/200000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (20059/200000)⟩, ⟨678, true, (26053/200000)⟩, ⟨67, true, (64833/500000)⟩, ⟨278, false, (62601/100000)⟩, ⟨468, true, (49209/500000)⟩, ⟨356, true, (138797/1000000)⟩, ⟨27, true, (168379/1000000)⟩, ⟨36, true, (93543/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨17, true, (20059/200000)⟩, ⟨678, true, (26053/200000)⟩, ⟨67, true, (64833/500000)⟩, ⟨278, false, (62601/100000)⟩, ⟨356, true, (138797/1000000)⟩, ⟨27, true, (168379/1000000)⟩, ⟨36, true, (93543/1000000)⟩, ⟨26, true, (59063/500000)⟩, ⟨456, true, (161561/1000000)⟩, ⟨378, true, (168873/1000000)⟩, ⟨469, false, (62601/100000)⟩, ⟨269, true, (34071/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (124807/1000000)⟩, ⟨169, true, (158791/1000000)⟩, ⟨467, true, (129601/1000000)⟩, ⟨357, true, (13661/100000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (423389/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (1716/15625)⟩, ⟨168, true, (114041/1000000)⟩, ⟨47, true, (114391/1000000)⟩, ⟨178, true, (103811/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨345, true, (76611/500000)⟩, ⟨349, true, (209523/500000)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 40, 42, 45, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 116, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [28, 45, 12, 24, 56, 55, 54], ⟨457, true, (121561/1000000)⟩⟩, ⟨.polynomial 40, [66, 29], ⟨128, true, (73659/200000)⟩⟩, ⟨.polynomial 41, [80, 41], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 42, [8, 80, 70], ⟨25, true, (354379/1000000)⟩⟩, ⟨.polynomial 43, [10, 6, 63], ⟨37, true, (316209/1000000)⟩⟩, ⟨.polynomial 44, [28, 82, 4], ⟨45, true, (41119/125000)⟩⟩, ⟨.polynomial 45, [83, 8, 55], ⟨56, true, (157833/500000)⟩⟩, ⟨.polynomial 46, [81, 75, 11], ⟨235, true, (324797/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (324797/1000000)⟩, ⟨56, true, (157833/500000)⟩, ⟨45, true, (41119/125000)⟩, ⟨37, true, (316209/1000000)⟩, ⟨25, true, (354379/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨128, true, (73659/200000)⟩, ⟨457, true, (121561/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [82, 19, 66], ⟨239, true, (80571/250000)⟩⟩, ⟨.polynomial 48, [79, 77, 17], ⟨245, true, (347561/1000000)⟩⟩, ⟨.polynomial 49, [80, 76, 25], ⟨247, true, (315601/1000000)⟩⟩, ⟨.polynomial 50, [27, 68, 58], ⟨359, true, (32261/100000)⟩⟩, ⟨.polynomial 51, [72, 71, 25], ⟨137, true, (310807/1000000)⟩⟩, ⟨.polynomial 52, [73, 30, 35], ⟨138, true, (32511/100000)⟩⟩, ⟨.polynomial 53, [74, 72, 28], ⟨139, true, (344791/1000000)⟩⟩, ⟨.polynomial 54, [24, 72, 60], ⟨389, true, (354873/1000000)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (354873/1000000)⟩, ⟨139, true, (344791/1000000)⟩, ⟨138, true, (32511/100000)⟩, ⟨137, true, (310807/1000000)⟩, ⟨359, true, (32261/100000)⟩, ⟨247, true, (315601/1000000)⟩, ⟨245, true, (347561/1000000)⟩, ⟨239, true, (80571/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [15, 69, 67], ⟨145, true, (307561/1000000)⟩⟩, ⟨.polynomial 56, [70, 69, 29], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 57, [69, 67, 31], ⟨156, true, (310807/1000000)⟩⟩, ⟨.polynomial 58, [20, 65, 64], ⟨689, true, (63253/200000)⟩⟩, ⟨.polynomial 59, [92, 89, 11, 45, 54], ⟨234, true, (7099/62500)⟩⟩, ⟨.polynomial 60, [99, 81, 42, 25, 40], ⟨36, true, (47111/500000)⟩⟩, ⟨.polynomial 61, [48, 8, 84, 83, 42], ⟨358, true, (158607/1000000)⟩⟩, ⟨.polynomial 5, [84, 81, 11, 83, 56], ⟨356, true, (34887/250000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (34887/250000)⟩, ⟨358, true, (158607/1000000)⟩, ⟨36, true, (47111/500000)⟩, ⟨234, true, (7099/62500)⟩, ⟨689, true, (63253/200000)⟩, ⟨156, true, (310807/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (307561/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [21, 79, 18, 86, 42], ⟨48, true, (198121/1000000)⟩⟩, ⟨.polynomial 63, [4, 80, 15, 87, 43], ⟨248, true, (140151/1000000)⟩⟩, ⟨.polynomial 7, [90, 81, 88, 9, 44], ⟨148, true, (111397/500000)⟩⟩, ⟨.polynomial 64, [89, 81, 54, 82, 45], ⟨489, true, (155621/1000000)⟩⟩, ⟨.polynomial 8, [106, 95, 105, 20, 71], ⟨357, true, (34329/250000)⟩⟩, ⟨.polynomial 9, [90, 84, 6, 12, 58], ⟨345, true, (35381/200000)⟩⟩, ⟨.polynomial 9, [48, 59, 91, 85, 13], ⟨358, false, (106871/250000)⟩⟩, ⟨.polynomial 10, [110, 13, 107, 102, 66], ⟨14, true, (8691/62500)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (8691/62500)⟩, ⟨358, false, (106871/250000)⟩, ⟨345, true, (35381/200000)⟩, ⟨357, true, (34329/250000)⟩, ⟨489, true, (155621/1000000)⟩, ⟨148, true, (111397/500000)⟩, ⟨248, true, (140151/1000000)⟩, ⟨48, true, (198121/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [53, 82, 108, 93, 65], ⟨15, true, (110339/1000000)⟩⟩, ⟨.polynomial 17, [24, 78, 98, 90, 65], ⟨279, true, (136977/1000000)⟩⟩, ⟨.polynomial 65, [103, 79, 0, 6, 68], ⟨479, true, (49107/500000)⟩⟩, ⟨.polynomial 66, [5, 110, 90, 13, 97, 28, 4], ⟨46, true, (127657/1000000)⟩⟩, ⟨.polynomial 67, [91, 31, 13, 59, 98, 113, 54], ⟨78, true, (91829/500000)⟩⟩, ⟨.polynomial 68, [92, 111, 14, 107, 99, 105, 55], ⟨268, true, (104733/1000000)⟩⟩, ⟨.polynomial 69, [12, 96, 10, 112, 107, 55, 72], ⟨346, true, (31299/250000)⟩⟩, ⟨.polynomial 23, [117, 92, 6, 102, 60, 38, 58], ⟨47, true, (122353/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (122353/1000000)⟩, ⟨346, true, (31299/250000)⟩, ⟨268, true, (104733/1000000)⟩, ⟨78, true, (91829/500000)⟩, ⟨46, true, (127657/1000000)⟩, ⟨479, true, (49107/500000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (110339/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (122353/1000000)⟩, ⟨346, true, (31299/250000)⟩, ⟨268, true, (104733/1000000)⟩, ⟨78, true, (91829/500000)⟩, ⟨46, true, (127657/1000000)⟩, ⟨479, true, (49107/500000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (110339/1000000)⟩, ⟨14, true, (8691/62500)⟩, ⟨345, true, (35381/200000)⟩, ⟨357, true, (34329/250000)⟩, ⟨489, true, (155621/1000000)⟩, ⟨148, true, (111397/500000)⟩, ⟨248, true, (140151/1000000)⟩, ⟨48, true, (198121/1000000)⟩, ⟨356, true, (34887/250000)⟩, ⟨358, true, (158607/1000000)⟩, ⟨36, true, (47111/500000)⟩, ⟨689, true, (63253/200000)⟩, ⟨156, true, (310807/1000000)⟩, ⟨145, true, (307561/1000000)⟩, ⟨389, true, (354873/1000000)⟩, ⟨139, true, (344791/1000000)⟩, ⟨137, true, (310807/1000000)⟩, ⟨247, true, (315601/1000000)⟩, ⟨245, true, (347561/1000000)⟩, ⟨56, true, (157833/500000)⟩, ⟨25, true, (354379/1000000)⟩, ⟨128, true, (73659/200000)⟩, ⟨457, true, (121561/1000000)⟩, ⟨17, true, (20059/200000)⟩, ⟨278, false, (62601/100000)⟩, ⟨27, true, (168379/1000000)⟩, ⟨26, true, (59063/500000)⟩, ⟨469, false, (62601/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 29, 30, 33, 36, 38, 39, 40, 43, 45, 47, 50, 52, 57, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [13, 56, 11, 74, 72, 29, 46], ⟨578, true, (127969/1000000)⟩⟩, ⟨.polynomial 71, [64, 24, 17, 62, 70, 61, 38], ⟨178, true, (170929/1000000)⟩⟩, ⟨.polynomial 72, [35, 6, 79], ⟨24, true, (338783/1000000)⟩⟩, ⟨.polynomial 73, [36, 85, 5], ⟨28, true, (315859/1000000)⟩⟩, ⟨.polynomial 74, [21, 86, 40], ⟨38, true, (305291/1000000)⟩⟩, ⟨.polynomial 26, [5, 89, 34], ⟨45, true, (168457/500000)⟩⟩, ⟨.polynomial 27, [87, 81, 21], ⟨235, true, (81387/250000)⟩⟩, ⟨.polynomial 30, [81, 13, 63], ⟨259, true, (322977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (322977/1000000)⟩, ⟨235, true, (81387/250000)⟩, ⟨45, true, (168457/500000)⟩, ⟨38, true, (305291/1000000)⟩, ⟨28, true, (315859/1000000)⟩, ⟨24, true, (338783/1000000)⟩, ⟨178, true, (170929/1000000)⟩, ⟨578, true, (127969/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [78, 72, 13], ⟨349, true, (21213/50000)⟩⟩, ⟨.polynomial 32, [19, 73, 65], ⟨359, true, (80829/250000)⟩⟩, ⟨.polynomial 76, [8, 45, 64], ⟨189, true, (190999/500000)⟩⟩, ⟨.polynomial 36, [29, 49], ⟨168, true, (64513/500000)⟩⟩, ⟨.polynomial 37, [19], ⟨13, true, (110339/1000000)⟩⟩, ⟨.polynomial 38, [33], ⟨134, false, (692439/1000000)⟩⟩, ⟨.polynomial 39, [23], ⟨135, false, (164619/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 92, 19, 48, 10, 94, 84], ⟨368, true, (121613/1000000)⟩⟩]
def state14 : List Endpoint := [⟨368, true, (121613/1000000)⟩, ⟨135, false, (164619/200000)⟩, ⟨134, false, (692439/1000000)⟩, ⟨13, true, (110339/1000000)⟩, ⟨168, true, (64513/500000)⟩, ⟨189, true, (190999/500000)⟩, ⟨359, true, (80829/250000)⟩, ⟨349, true, (21213/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 90, 100, 48, 101, 9], ⟨357, true, (137417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 91, 101, 49, 31, 30, 80], ⟨478, true, (113523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 20, 100, 51, 12, 43, 81], ⟨456, true, (178589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 21, 101, 52, 27, 97, 31], ⟨146, true, (101289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 22, 102, 53, 20, 44, 2], ⟨467, true, (14781/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 36, 47, 38, 104, 43, 80], ⟨169, true, (183919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 6, 104, 39, 52, 45, 20], ⟨167, true, (72941/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 22, 26, 107, 106, 82, 12], ⟨179, true, (3193/25000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (3193/25000)⟩, ⟨167, true, (72941/500000)⟩, ⟨169, true, (183919/1000000)⟩, ⟨467, true, (14781/100000)⟩, ⟨146, true, (101289/500000)⟩, ⟨456, true, (178589/1000000)⟩, ⟨478, true, (113523/1000000)⟩, ⟨357, true, (137417/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 5, 99, 101, 110, 32, 31], ⟨16, true, (12693/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 6, 100, 102, 101, 17], ⟨269, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 31, 32, 50, 105, 95, 47], ⟨378, true, (9377/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [71, 45, 1, 29, 52, 90, 89], ⟨456, true, (92547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 95, 29, 115, 25, 114], ⟨26, true, (12601/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [15, 9, 96, 30, 71, 40, 67], ⟨689, false, (70147/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 49, 97, 45, 115, 17], ⟨36, true, (607/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 50, 98, 46, 68, 72], ⟨456, false, (204099/500000)⟩⟩]
def state16 : List Endpoint := [⟨456, false, (204099/500000)⟩, ⟨36, true, (607/6250)⟩, ⟨689, false, (70147/125000)⟩, ⟨26, true, (12601/100000)⟩, ⟨456, true, (92547/500000)⟩, ⟨378, true, (9377/50000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (12693/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨456, false, (204099/500000)⟩, ⟨36, true, (607/6250)⟩, ⟨689, false, (70147/125000)⟩, ⟨26, true, (12601/100000)⟩, ⟨456, true, (92547/500000)⟩, ⟨378, true, (9377/50000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (12693/125000)⟩, ⟨179, true, (3193/25000)⟩, ⟨167, true, (72941/500000)⟩, ⟨169, true, (183919/1000000)⟩, ⟨467, true, (14781/100000)⟩, ⟨357, true, (137417/1000000)⟩, ⟨368, true, (121613/1000000)⟩, ⟨135, false, (164619/200000)⟩, ⟨134, false, (692439/1000000)⟩, ⟨13, true, (110339/1000000)⟩, ⟨168, true, (64513/500000)⟩, ⟨359, true, (80829/250000)⟩, ⟨349, true, (21213/50000)⟩, ⟨28, true, (315859/1000000)⟩, ⟨178, true, (170929/1000000)⟩, ⟨578, true, (127969/1000000)⟩, ⟨47, true, (122353/1000000)⟩, ⟨479, true, (49107/500000)⟩, ⟨14, true, (8691/62500)⟩, ⟨345, true, (35381/200000)⟩, ⟨489, true, (155621/1000000)⟩, ⟨148, true, (111397/500000)⟩, ⟨248, true, (140151/1000000)⟩, ⟨689, true, (63253/200000)⟩, ⟨145, true, (307561/1000000)⟩, ⟨56, true, (157833/500000)⟩, ⟨25, true, (354379/1000000)⟩, ⟨128, true, (73659/200000)⟩, ⟨278, false, (62601/100000)⟩, ⟨469, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22, 23, 28, 30, 31, 32, 37, 40, 41, 43, 44, 45, 50, 52, 58, 59, 60, 63, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [43, 10, 64, 66, 67, 18], ⟨356, true, (27929/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [44, 11, 65, 67, 69, 29, 28], ⟨468, true, (29853/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 12, 66, 68, 16, 60], ⟨156, false, (14609/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 11, 27, 63, 1, 20, 33], ⟨678, true, (152921/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [40, 58, 28, 15, 29, 11, 86], ⟨17, true, (50591/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 14, 62, 64, 67, 33, 3], ⟨478, true, (117859/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [45, 27, 28, 65, 39, 91, 26], ⟨27, true, (195099/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 28, 29, 66, 39, 14, 88], ⟨67, true, (154121/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (154121/1000000)⟩, ⟨27, true, (195099/1000000)⟩, ⟨478, true, (117859/1000000)⟩, ⟨17, true, (50591/500000)⟩, ⟨678, true, (152921/1000000)⟩, ⟨156, false, (14609/25000)⟩, ⟨468, true, (29853/250000)⟩, ⟨356, true, (27929/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [46, 61, 16, 29, 39, 70, 69], ⟨457, true, (62973/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [11, 62, 63, 5, 15, 80], ⟨279, true, (137727/1000000)⟩⟩, ⟨.polynomial 42, [3, 93, 83], ⟨25, true, (381099/1000000)⟩⟩, ⟨.polynomial 43, [12, 3, 76], ⟨37, true, (344241/1000000)⟩⟩, ⟨.polynomial 45, [95, 4, 69], ⟨56, true, (340121/1000000)⟩⟩, ⟨.polynomial 46, [93, 87, 12], ⟨235, true, (65129/200000)⟩⟩, ⟨.polynomial 47, [94, 20, 78], ⟨239, true, (32307/100000)⟩⟩, ⟨.polynomial 48, [91, 89, 19], ⟨245, true, (185547/500000)⟩⟩]
def state18 : List Endpoint := [⟨245, true, (185547/500000)⟩, ⟨239, true, (32307/100000)⟩, ⟨235, true, (65129/200000)⟩, ⟨56, true, (340121/1000000)⟩, ⟨37, true, (344241/1000000)⟩, ⟨25, true, (381099/1000000)⟩, ⟨279, true, (137727/1000000)⟩, ⟨457, true, (62973/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [92, 88, 27], ⟨247, true, (33381/100000)⟩⟩, ⟨.polynomial 50, [29, 80, 72], ⟨359, true, (323417/1000000)⟩⟩, ⟨.polynomial 51, [84, 83, 27], ⟨137, true, (165941/500000)⟩⟩, ⟨.polynomial 52, [85, 32, 36], ⟨138, true, (343639/1000000)⟩⟩, ⟨.polynomial 53, [86, 84, 30], ⟨139, true, (369919/1000000)⟩⟩, ⟨.polynomial 54, [26, 84, 74], ⟨389, true, (18677/50000)⟩⟩, ⟨.polynomial 55, [13, 82, 81], ⟨145, true, (155973/500000)⟩⟩, ⟨.polynomial 56, [83, 47, 31], ⟨149, true, (159467/500000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (159467/500000)⟩, ⟨145, true, (155973/500000)⟩, ⟨389, true, (18677/50000)⟩, ⟨139, true, (369919/1000000)⟩, ⟨138, true, (343639/1000000)⟩, ⟨137, true, (165941/500000)⟩, ⟨359, true, (323417/1000000)⟩, ⟨247, true, (33381/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 77, [35, 48, 78], ⟨469, true, (21189/62500)⟩⟩, ⟨.polynomial 57, [84, 82, 34], ⟨156, true, (165941/500000)⟩⟩, ⟨.polynomial 78, [47, 34, 79], ⟨189, true, (391649/1000000)⟩⟩, ⟨.polynomial 58, [23, 81, 80], ⟨689, true, (338921/1000000)⟩⟩, ⟨.polynomial 59, [106, 103, 13, 57, 72], ⟨234, true, (15703/125000)⟩⟩, ⟨.polynomial 60, [113, 95, 45, 28, 43], ⟨36, true, (97133/1000000)⟩⟩, ⟨.polynomial 61, [56, 10, 98, 97, 45], ⟨358, true, (90501/500000)⟩⟩, ⟨.polynomial 5, [98, 95, 13, 97, 74], ⟨356, true, (69829/500000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (69829/500000)⟩, ⟨358, true, (90501/500000)⟩, ⟨36, true, (97133/1000000)⟩, ⟨234, true, (15703/125000)⟩, ⟨689, true, (338921/1000000)⟩, ⟨189, true, (391649/1000000)⟩, ⟨156, true, (165941/500000)⟩, ⟨469, true, (21189/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨356, true, (69829/500000)⟩, ⟨358, true, (90501/500000)⟩, ⟨36, true, (97133/1000000)⟩, ⟨234, true, (15703/125000)⟩, ⟨689, true, (338921/1000000)⟩, ⟨189, true, (391649/1000000)⟩, ⟨156, true, (165941/500000)⟩, ⟨469, true, (21189/62500)⟩, ⟨149, true, (159467/500000)⟩, ⟨145, true, (155973/500000)⟩, ⟨389, true, (18677/50000)⟩, ⟨139, true, (369919/1000000)⟩, ⟨137, true, (165941/500000)⟩, ⟨247, true, (33381/100000)⟩, ⟨245, true, (185547/500000)⟩, ⟨235, true, (65129/200000)⟩, ⟨56, true, (340121/1000000)⟩, ⟨37, true, (344241/1000000)⟩, ⟨25, true, (381099/1000000)⟩, ⟨279, true, (137727/1000000)⟩, ⟨457, true, (62973/500000)⟩, ⟨27, true, (195099/1000000)⟩, ⟨478, true, (117859/1000000)⟩, ⟨17, true, (50591/500000)⟩, ⟨678, true, (152921/1000000)⟩, ⟨456, false, (204099/500000)⟩, ⟨689, false, (70147/125000)⟩, ⟨26, true, (12601/100000)⟩, ⟨179, true, (3193/25000)⟩, ⟨467, true, (14781/100000)⟩, ⟨368, true, (121613/1000000)⟩, ⟨135, false, (164619/200000)⟩, ⟨13, true, (110339/1000000)⟩, ⟨349, true, (21213/50000)⟩, ⟨47, true, (122353/1000000)⟩, ⟨128, true, (73659/200000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 32, 34, 35, 40, 43, 45, 46, 48, 51, 55, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [3, 62, 14, 68, 37], ⟨248, true, (150963/1000000)⟩⟩, ⟨.polynomial 7, [71, 63, 69, 10, 38], ⟨148, true, (224127/1000000)⟩⟩, ⟨.polynomial 64, [70, 63, 35, 64, 39], ⟨489, true, (78603/500000)⟩⟩, ⟨.polynomial 8, [87, 76, 86, 18, 54], ⟨357, true, (13743/100000)⟩⟩, ⟨.polynomial 9, [71, 66, 5, 13, 43], ⟨345, true, (188897/1000000)⟩⟩, ⟨.polynomial 9, [42, 44, 72, 67, 14], ⟨358, false, (16859/40000)⟩⟩, ⟨.polynomial 10, [91, 14, 88, 83, 51], ⟨14, true, (141889/1000000)⟩⟩, ⟨.polynomial 79, [92, 12, 89, 42, 52], ⟨18, true, (144847/1000000)⟩⟩]
def state21 : List Endpoint := [⟨18, true, (144847/1000000)⟩, ⟨14, true, (141889/1000000)⟩, ⟨358, false, (16859/40000)⟩, ⟨345, true, (188897/1000000)⟩, ⟨357, true, (13743/100000)⟩, ⟨489, true, (78603/500000)⟩, ⟨148, true, (224127/1000000)⟩, ⟨248, true, (150963/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [40, 66, 90, 75, 51], ⟨15, true, (11041/100000)⟩⟩, ⟨.polynomial 80, [85, 65, 83, 16, 34], ⟨269, true, (35201/250000)⟩⟩, ⟨.polynomial 65, [85, 63, 29, 7, 54], ⟨479, true, (98597/1000000)⟩⟩, ⟨.polynomial 81, [1, 64, 82, 65, 37], ⟨279, true, (69173/500000)⟩⟩, ⟨.polynomial 66, [7, 93, 74, 14, 80, 28, 6], ⟨46, true, (69081/500000)⟩⟩, ⟨.polynomial 67, [75, 30, 14, 47, 81, 96, 50], ⟨78, true, (205259/1000000)⟩⟩, ⟨.polynomial 82, [81, 41, 5, 94, 46, 88, 63], ⟨126, true, (123519/1000000)⟩⟩, ⟨.polynomial 68, [77, 95, 16, 91, 83, 89, 52], ⟨268, true, (111539/1000000)⟩⟩]
def state22 : List Endpoint := [⟨268, true, (111539/1000000)⟩, ⟨126, true, (123519/1000000)⟩, ⟨78, true, (205259/1000000)⟩, ⟨46, true, (69081/500000)⟩, ⟨279, true, (69173/500000)⟩, ⟨479, true, (98597/1000000)⟩, ⟨269, true, (35201/250000)⟩, ⟨15, true, (11041/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [15, 80, 13, 96, 91, 46, 60], ⟨346, true, (129329/1000000)⟩⟩, ⟨.polynomial 23, [101, 77, 8, 86, 49, 37, 48], ⟨47, true, (63279/500000)⟩⟩, ⟨.polynomial 70, [17, 73, 15, 91, 89, 38, 64], ⟨578, true, (4149/31250)⟩⟩, ⟨.polynomial 71, [81, 31, 20, 79, 87, 78, 56], ⟨178, true, (184141/1000000)⟩⟩, ⟨.polynomial 72, [47, 7, 96], ⟨24, true, (89293/250000)⟩⟩, ⟨.polynomial 74, [23, 102, 51], ⟨38, true, (155873/500000)⟩⟩, ⟨.polynomial 27, [102, 96, 22], ⟨235, true, (162829/500000)⟩⟩, ⟨.polynomial 83, [103, 13, 87], ⟨239, true, (81701/250000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (81701/250000)⟩, ⟨235, true, (162829/500000)⟩, ⟨38, true, (155873/500000)⟩, ⟨24, true, (89293/250000)⟩, ⟨178, true, (184141/1000000)⟩, ⟨578, true, (4149/31250)⟩, ⟨47, true, (63279/500000)⟩, ⟨346, true, (129329/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [96, 8, 48], ⟨278, true, (17873/50000)⟩⟩, ⟨.polynomial 32, [21, 88, 80], ⟨359, true, (32343/100000)⟩⟩, ⟨.polynomial 84, [55, 15, 80], ⟨469, true, (339407/1000000)⟩⟩, ⟨.polynomial 76, [7, 55, 80], ⟨189, true, (404861/1000000)⟩⟩, ⟨.polynomial 36, [32, 66], ⟨168, true, (138269/1000000)⟩⟩, ⟨.polynomial 37, [20], ⟨13, true, (11041/100000)⟩⟩, ⟨.polynomial 38, [39], ⟨134, false, (344027/500000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (811103/1000000)⟩⟩]
def state24 : List Endpoint := [⟨135, false, (811103/1000000)⟩, ⟨134, false, (344027/500000)⟩, ⟨13, true, (11041/100000)⟩, ⟨168, true, (138269/1000000)⟩, ⟨189, true, (404861/1000000)⟩, ⟨469, true, (339407/1000000)⟩, ⟨359, true, (32343/100000)⟩, ⟨278, true, (17873/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 108, 19, 59, 10, 110, 100], ⟨368, true, (122483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 106, 116, 54, 117, 10], ⟨357, true, (17179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 18, 115, 61, 27, 111, 32], ⟨146, true, (51443/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 19, 116, 62, 17, 48, 57], ⟨467, true, (154469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 36, 52, 38, 118, 47, 94], ⟨169, true, (200739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 4, 118, 39, 60, 49, 17], ⟨167, true, (152469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 19, 24, 121, 120, 96, 10], ⟨179, true, (130467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 12, 29, 115, 117, 107, 49], ⟨368, true, (30711/250000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (30711/250000)⟩, ⟨179, true, (130467/1000000)⟩, ⟨167, true, (152469/1000000)⟩, ⟨169, true, (200739/1000000)⟩, ⟨467, true, (154469/1000000)⟩, ⟨146, true, (51443/250000)⟩, ⟨357, true, (17179/125000)⟩, ⟨368, true, (122483/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨368, true, (30711/250000)⟩, ⟨179, true, (130467/1000000)⟩, ⟨167, true, (152469/1000000)⟩, ⟨169, true, (200739/1000000)⟩, ⟨467, true, (154469/1000000)⟩, ⟨146, true, (51443/250000)⟩, ⟨357, true, (17179/125000)⟩, ⟨135, false, (811103/1000000)⟩, ⟨134, false, (344027/500000)⟩, ⟨13, true, (11041/100000)⟩, ⟨168, true, (138269/1000000)⟩, ⟨359, true, (32343/100000)⟩, ⟨278, true, (17873/50000)⟩, ⟨239, true, (81701/250000)⟩, ⟨24, true, (89293/250000)⟩, ⟨178, true, (184141/1000000)⟩, ⟨578, true, (4149/31250)⟩, ⟨47, true, (63279/500000)⟩, ⟨346, true, (129329/1000000)⟩, ⟨268, true, (111539/1000000)⟩, ⟨126, true, (123519/1000000)⟩, ⟨279, true, (69173/500000)⟩, ⟨479, true, (98597/1000000)⟩, ⟨269, true, (35201/250000)⟩, ⟨18, true, (144847/1000000)⟩, ⟨345, true, (188897/1000000)⟩, ⟨489, true, (78603/500000)⟩, ⟨148, true, (224127/1000000)⟩, ⟨248, true, (150963/1000000)⟩, ⟨356, true, (69829/500000)⟩, ⟨689, true, (338921/1000000)⟩, ⟨156, true, (165941/500000)⟩, ⟨145, true, (155973/500000)⟩, ⟨389, true, (18677/50000)⟩, ⟨137, true, (165941/500000)⟩, ⟨247, true, (33381/100000)⟩, ⟨245, true, (185547/500000)⟩, ⟨56, true, (340121/1000000)⟩, ⟨25, true, (381099/1000000)⟩, ⟨17, true, (50591/500000)⟩, ⟨678, true, (152921/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 35, 37, 38, 39, 40, 44, 46, 49, 50, 52, 53, 54, 56, 58, 63, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [51, 22, 21, 35, 81, 72, 33], ⟨378, true, (200123/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [42, 41, 20, 76, 89, 40, 25], ⟨16, true, (1277/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [51, 32, 25, 21, 38, 68, 67], ⟨456, true, (40163/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [52, 60, 24, 15, 81, 29], ⟨479, true, (24677/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 74, 22, 93, 18, 92], ⟨26, true, (64353/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 10, 75, 23, 52, 31, 48], ⟨689, false, (279817/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 37, 76, 35, 93, 15], ⟨36, true, (98583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 38, 77, 36, 49, 53], ⟨456, false, (398763/1000000)⟩⟩]
def state26 : List Endpoint := [⟨456, false, (398763/1000000)⟩, ⟨36, true, (98583/1000000)⟩, ⟨689, false, (279817/500000)⟩, ⟨26, true, (64353/500000)⟩, ⟨479, true, (24677/250000)⟩, ⟨456, true, (40163/200000)⟩, ⟨16, true, (1277/12500)⟩, ⟨378, true, (200123/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 71, 42, 14, 97, 46, 96], ⟨27, true, (105441/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 12, 77, 79, 80, 20], ⟨356, true, (6983/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 13, 78, 80, 82, 37, 36], ⟨468, true, (29953/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [59, 14, 79, 81, 18, 73], ⟨156, false, (28783/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 13, 8, 76, 1, 22, 42], ⟨678, true, (158451/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [1, 15, 74, 76, 79, 40, 2], ⟨478, true, (23703/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 29, 30, 77, 51, 12, 98], ⟨67, true, (33187/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [58, 72, 16, 30, 47, 81, 80], ⟨457, true, (6331/50000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (6331/50000)⟩, ⟨67, true, (33187/200000)⟩, ⟨478, true, (23703/200000)⟩, ⟨678, true, (158451/1000000)⟩, ⟨156, false, (28783/50000)⟩, ⟨468, true, (29953/250000)⟩, ⟨356, true, (6983/50000)⟩, ⟨27, true, (105441/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [10, 73, 74, 3, 14, 40, 101], ⟨17, true, (51569/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [11, 74, 75, 4, 40, 91], ⟨279, true, (138727/1000000)⟩⟩, ⟨.polynomial 42, [9, 104, 94], ⟨25, true, (198441/500000)⟩⟩, ⟨.polynomial 43, [12, 4, 88], ⟨37, true, (178759/500000)⟩⟩, ⟨.polynomial 45, [106, 5, 81], ⟨56, true, (70387/200000)⟩⟩, ⟨.polynomial 48, [100, 98, 18], ⟨245, true, (77363/200000)⟩⟩, ⟨.polynomial 49, [101, 97, 26], ⟨247, true, (340469/1000000)⟩⟩, ⟨.polynomial 85, [43, 42, 33], ⟨128, true, (373327/1000000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (373327/1000000)⟩, ⟨247, true, (340469/1000000)⟩, ⟨245, true, (77363/200000)⟩, ⟨56, true, (70387/200000)⟩, ⟨37, true, (178759/500000)⟩, ⟨25, true, (198441/500000)⟩, ⟨279, true, (138727/1000000)⟩, ⟨17, true, (51569/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨128, true, (373327/1000000)⟩, ⟨247, true, (340469/1000000)⟩, ⟨245, true, (77363/200000)⟩, ⟨56, true, (70387/200000)⟩, ⟨37, true, (178759/500000)⟩, ⟨25, true, (198441/500000)⟩, ⟨279, true, (138727/1000000)⟩, ⟨17, true, (51569/500000)⟩, ⟨457, true, (6331/50000)⟩, ⟨478, true, (23703/200000)⟩, ⟨678, true, (158451/1000000)⟩, ⟨356, true, (6983/50000)⟩, ⟨456, false, (398763/1000000)⟩, ⟨689, false, (279817/500000)⟩, ⟨26, true, (64353/500000)⟩, ⟨479, true, (24677/250000)⟩, ⟨378, true, (200123/1000000)⟩, ⟨368, true, (30711/250000)⟩, ⟨179, true, (130467/1000000)⟩, ⟨167, true, (152469/1000000)⟩, ⟨169, true, (200739/1000000)⟩, ⟨467, true, (154469/1000000)⟩, ⟨146, true, (51443/250000)⟩, ⟨357, true, (17179/125000)⟩, ⟨135, false, (811103/1000000)⟩, ⟨134, false, (344027/500000)⟩, ⟨13, true, (11041/100000)⟩, ⟨168, true, (138269/1000000)⟩, ⟨239, true, (81701/250000)⟩, ⟨178, true, (184141/1000000)⟩, ⟨47, true, (63279/500000)⟩, ⟨346, true, (129329/1000000)⟩, ⟨345, true, (188897/1000000)⟩, ⟨248, true, (150963/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 39, 41, 42, 49, 52, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 86, [31, 62, 22], ⟨134, true, (428101/1000000)⟩⟩, ⟨.polynomial 0, [66, 60, 16], ⟨349, true, (212377/500000)⟩⟩, ⟨.polynomial 51, [64, 63, 21], ⟨137, true, (338469/1000000)⟩⟩, ⟨.polynomial 52, [65, 20, 30], ⟨138, true, (354113/1000000)⟩⟩, ⟨.polynomial 53, [66, 64, 24], ⟨139, true, (386739/1000000)⟩⟩, ⟨.polynomial 54, [21, 64, 54], ⟨389, true, (386123/1000000)⟩⟩, ⟨.polynomial 55, [14, 62, 61], ⟨145, true, (15631/50000)⟩⟩, ⟨.polynomial 56, [63, 22, 25], ⟨149, true, (12887/40000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (12887/40000)⟩, ⟨145, true, (15631/50000)⟩, ⟨389, true, (386123/1000000)⟩, ⟨139, true, (386739/1000000)⟩, ⟨138, true, (354113/1000000)⟩, ⟨137, true, (338469/1000000)⟩, ⟨349, true, (212377/500000)⟩, ⟨134, true, (428101/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 77, [29, 23, 58], ⟨469, true, (346177/1000000)⟩⟩, ⟨.polynomial 57, [64, 62, 28], ⟨156, true, (338469/1000000)⟩⟩, ⟨.polynomial 78, [39, 28, 59], ⟨189, true, (50951/125000)⟩⟩, ⟨.polynomial 58, [21, 61, 60], ⟨689, true, (344451/1000000)⟩⟩, ⟨.polynomial 59, [85, 82, 40, 45, 53], ⟨234, true, (26053/200000)⟩⟩, ⟨.polynomial 60, [92, 75, 39, 24, 37], ⟨36, true, (12323/125000)⟩⟩, ⟨.polynomial 61, [46, 10, 78, 77, 39], ⟨358, true, (191021/1000000)⟩⟩, ⟨.polynomial 63, [2, 73, 17, 79, 50], ⟨248, true, (157151/1000000)⟩⟩]
def state30 : List Endpoint := [⟨248, true, (157151/1000000)⟩, ⟨358, true, (191021/1000000)⟩, ⟨36, true, (12323/125000)⟩, ⟨234, true, (26053/200000)⟩, ⟨689, true, (344451/1000000)⟩, ⟨189, true, (50951/125000)⟩, ⟨156, true, (338469/1000000)⟩, ⟨469, true, (346177/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [15, 74, 80, 9, 51], ⟨148, true, (225121/1000000)⟩⟩, ⟨.polynomial 64, [81, 74, 15, 75, 52], ⟨489, true, (39339/250000)⟩⟩, ⟨.polynomial 9, [81, 76, 3, 11, 55], ⟨345, true, (193977/1000000)⟩⟩, ⟨.polynomial 9, [54, 56, 82, 77, 12], ⟨358, false, (210283/500000)⟩⟩, ⟨.polynomial 10, [100, 12, 97, 92, 62], ⟨14, true, (142507/1000000)⟩⟩, ⟨.polynomial 79, [101, 10, 98, 21, 63], ⟨18, true, (9303/62500)⟩⟩, ⟨.polynomial 11, [48, 76, 99, 85, 62], ⟨15, true, (110419/1000000)⟩⟩, ⟨.polynomial 87, [94, 13, 92, 45, 35], ⟨126, true, (7933/62500)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (7933/62500)⟩, ⟨15, true, (110419/1000000)⟩, ⟨18, true, (9303/62500)⟩, ⟨14, true, (142507/1000000)⟩, ⟨358, false, (210283/500000)⟩, ⟨345, true, (193977/1000000)⟩, ⟨489, true, (39339/250000)⟩, ⟨148, true, (225121/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 80, [95, 76, 93, 15, 36], ⟨269, true, (36451/250000)⟩⟩, ⟨.polynomial 65, [95, 74, 31, 7, 66], ⟨479, true, (247/2500)⟩⟩, ⟨.polynomial 81, [1, 75, 92, 76, 39], ⟨279, true, (69779/500000)⟩⟩, ⟨.polynomial 66, [8, 103, 85, 13, 91, 30, 7], ⟨46, true, (142517/1000000)⟩⟩, ⟨.polynomial 67, [86, 32, 13, 58, 92, 106, 63], ⟨78, true, (107963/500000)⟩⟩, ⟨.polynomial 68, [87, 104, 14, 100, 93, 98, 64], ⟨268, true, (14323/125000)⟩⟩, ⟨.polynomial 69, [14, 90, 12, 105, 100, 47, 71], ⟨346, true, (6549/50000)⟩⟩, ⟨.polynomial 23, [110, 87, 8, 96, 57, 39, 55], ⟨47, true, (64267/500000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (64267/500000)⟩, ⟨346, true, (6549/50000)⟩, ⟨268, true, (14323/125000)⟩, ⟨78, true, (107963/500000)⟩, ⟨46, true, (142517/1000000)⟩, ⟨279, true, (69779/500000)⟩, ⟨479, true, (247/2500)⟩, ⟨269, true, (36451/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [16, 83, 14, 100, 98, 40, 75], ⟨578, true, (66989/500000)⟩⟩, ⟨.polynomial 71, [91, 30, 18, 89, 97, 88, 68], ⟨178, true, (47297/250000)⟩⟩, ⟨.polynomial 72, [48, 6, 105], ⟨24, true, (364223/1000000)⟩⟩, ⟨.polynomial 83, [110, 10, 95], ⟨239, true, (82951/250000)⟩⟩, ⟨.polynomial 88, [107, 12, 58], ⟨124, true, (4257/10000)⟩⟩, ⟨.polynomial 31, [104, 7, 47], ⟨278, true, (73207/200000)⟩⟩, ⟨.polynomial 89, [7, 100, 60], ⟨134, true, (53719/125000)⟩⟩, ⟨.polynomial 84, [60, 13, 89], ⟨469, true, (346269/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (346269/1000000)⟩, ⟨134, true, (53719/125000)⟩, ⟨278, true, (73207/200000)⟩, ⟨124, true, (4257/10000)⟩, ⟨239, true, (82951/250000)⟩, ⟨24, true, (364223/1000000)⟩, ⟨178, true, (47297/250000)⟩, ⟨578, true, (66989/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨469, true, (346269/1000000)⟩, ⟨134, true, (53719/125000)⟩, ⟨278, true, (73207/200000)⟩, ⟨124, true, (4257/10000)⟩, ⟨239, true, (82951/250000)⟩, ⟨24, true, (364223/1000000)⟩, ⟨178, true, (47297/250000)⟩, ⟨578, true, (66989/500000)⟩, ⟨47, true, (64267/500000)⟩, ⟨346, true, (6549/50000)⟩, ⟨268, true, (14323/125000)⟩, ⟨78, true, (107963/500000)⟩, ⟨46, true, (142517/1000000)⟩, ⟨279, true, (69779/500000)⟩, ⟨479, true, (247/2500)⟩, ⟨269, true, (36451/250000)⟩, ⟨126, true, (7933/62500)⟩, ⟨15, true, (110419/1000000)⟩, ⟨18, true, (9303/62500)⟩, ⟨14, true, (142507/1000000)⟩, ⟨345, true, (193977/1000000)⟩, ⟨489, true, (39339/250000)⟩, ⟨148, true, (225121/1000000)⟩, ⟨248, true, (157151/1000000)⟩, ⟨36, true, (12323/125000)⟩, ⟨689, true, (344451/1000000)⟩, ⟨156, true, (338469/1000000)⟩, ⟨145, true, (15631/50000)⟩, ⟨389, true, (386123/1000000)⟩, ⟨139, true, (386739/1000000)⟩, ⟨137, true, (338469/1000000)⟩, ⟨247, true, (340469/1000000)⟩, ⟨245, true, (77363/200000)⟩, ⟨56, true, (70387/200000)⟩, ⟨25, true, (198441/500000)⟩, ⟨17, true, (51569/500000)⟩, ⟨478, true, (23703/200000)⟩, ⟨678, true, (158451/1000000)⟩, ⟨356, true, (6983/50000)⟩, ⟨26, true, (64353/500000)⟩, ⟨368, true, (30711/250000)⟩, ⟨179, true, (130467/1000000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 30, 33, 34, 35, 37, 41, 42, 43, 45, 47, 49, 50, 51, 54, 57, 58, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 76, [6, 41, 58], ⟨189, true, (82531/200000)⟩⟩, ⟨.polynomial 36, [26, 46], ⟨168, true, (5621/40000)⟩⟩, ⟨.polynomial 37, [19], ⟨13, true, (110419/1000000)⟩⟩, ⟨.polynomial 38, [30], ⟨134, false, (34369/50000)⟩⟩, ⟨.polynomial 38, [5], ⟨145, false, (71281/125000)⟩⟩, ⟨.polynomial 39, [25], ⟨135, false, (806023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 16, 90, 45, 25, 9, 28], ⟨146, true, (103397/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 17, 91, 46, 15, 38, 43], ⟨467, true, (31281/200000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (31281/200000)⟩, ⟨146, true, (103397/500000)⟩, ⟨135, false, (806023/1000000)⟩, ⟨145, false, (71281/125000)⟩, ⟨134, false, (34369/50000)⟩, ⟨13, true, (110419/1000000)⟩, ⟨168, true, (5621/40000)⟩, ⟨189, true, (82531/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 46, 41, 32, 93, 37, 71], ⟨169, true, (211253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 49, 93, 33, 44, 39, 15], ⟨167, true, (155913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 17, 21, 96, 95, 73, 9], ⟨179, true, (131403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 11, 26, 91, 92, 84, 39], ⟨368, true, (124183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 26, 25, 43, 93, 85, 40], ⟨378, true, (207161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [56, 50, 23, 89, 101, 48, 31], ⟨16, true, (6447/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 39, 29, 24, 46, 81, 80], ⟨456, true, (3262/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [65, 73, 28, 17, 94, 36], ⟨479, true, (1979/20000)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (1979/20000)⟩, ⟨456, true, (3262/15625)⟩, ⟨16, true, (6447/62500)⟩, ⟨378, true, (207161/1000000)⟩, ⟨368, true, (124183/1000000)⟩, ⟨179, true, (131403/1000000)⟩, ⟨167, true, (155913/1000000)⟩, ⟨169, true, (211253/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 87, 25, 105, 21, 104], ⟨26, true, (25939/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 10, 88, 26, 65, 38, 62], ⟨689, false, (559283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 44, 89, 56, 105, 15], ⟨36, true, (49603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 45, 90, 57, 63, 14], ⟨456, false, (24593/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 84, 50, 62, 109, 54, 108], ⟨27, true, (220607/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [70, 12, 90, 92, 94, 43, 42], ⟨468, true, (11997/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 11, 6, 87, 0, 20, 47], ⟨678, true, (19981/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 29, 30, 87, 56, 9, 107], ⟨67, true, (42899/250000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (42899/250000)⟩, ⟨678, true, (19981/125000)⟩, ⟨468, true, (11997/100000)⟩, ⟨27, true, (220607/1000000)⟩, ⟨456, false, (24593/62500)⟩, ⟨36, true, (49603/500000)⟩, ⟨689, false, (559283/1000000)⟩, ⟨26, true, (25939/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨67, true, (42899/250000)⟩, ⟨678, true, (19981/125000)⟩, ⟨27, true, (220607/1000000)⟩, ⟨456, false, (24593/62500)⟩, ⟨36, true, (49603/500000)⟩, ⟨689, false, (559283/1000000)⟩, ⟨26, true, (25939/200000)⟩, ⟨479, true, (1979/20000)⟩, ⟨456, true, (3262/15625)⟩, ⟨16, true, (6447/62500)⟩, ⟨378, true, (207161/1000000)⟩, ⟨368, true, (124183/1000000)⟩, ⟨179, true, (131403/1000000)⟩, ⟨167, true, (155913/1000000)⟩, ⟨169, true, (211253/1000000)⟩, ⟨467, true, (31281/200000)⟩, ⟨146, true, (103397/500000)⟩, ⟨135, false, (806023/1000000)⟩, ⟨134, false, (34369/50000)⟩, ⟨13, true, (110419/1000000)⟩, ⟨168, true, (5621/40000)⟩, ⟨239, true, (82951/250000)⟩, ⟨178, true, (47297/250000)⟩, ⟨47, true, (64267/500000)⟩, ⟨346, true, (6549/50000)⟩, ⟨268, true, (14323/125000)⟩, ⟨46, true, (142517/1000000)⟩, ⟨269, true, (36451/250000)⟩, ⟨126, true, (7933/62500)⟩, ⟨18, true, (9303/62500)⟩, ⟨345, true, (193977/1000000)⟩, ⟨248, true, (157151/1000000)⟩, ⟨145, true, (15631/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 28, 30, 32, 33, 34, 36, 39, 40, 42, 44, 47, 51, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [37, 50, 12, 22, 32, 59, 58], ⟨457, true, (126723/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [6, 51, 52, 2, 10, 30, 78], ⟨17, true, (51987/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [7, 52, 53, 3, 29, 69], ⟨279, true, (69823/500000)⟩⟩, ⟨.polynomial 42, [5, 81, 72], ⟨25, true, (406607/1000000)⟩⟩, ⟨.polynomial 90, [8, 30, 28], ⟨34, true, (372703/1000000)⟩⟩, ⟨.polynomial 43, [9, 5, 67], ⟨37, true, (181901/500000)⟩⟩, ⟨.polynomial 44, [29, 84, 5], ⟨45, true, (348257/1000000)⟩⟩, ⟨.polynomial 45, [85, 7, 61], ⟨56, true, (89399/250000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (89399/250000)⟩, ⟨45, true, (348257/1000000)⟩, ⟨37, true, (181901/500000)⟩, ⟨34, true, (372703/1000000)⟩, ⟨25, true, (406607/1000000)⟩, ⟨279, true, (69823/500000)⟩, ⟨17, true, (51987/500000)⟩, ⟨457, true, (126723/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [80, 78, 16], ⟨245, true, (24673/62500)⟩⟩, ⟨.polynomial 91, [81, 37, 25], ⟨124, true, (213361/500000)⟩⟩, ⟨.polynomial 49, [82, 78, 25], ⟨247, true, (68481/200000)⟩⟩, ⟨.polynomial 85, [39, 36, 31], ⟨128, true, (382037/1000000)⟩⟩, ⟨.polynomial 86, [36, 75, 28], ⟨134, true, (215387/500000)⟩⟩, ⟨.polynomial 0, [79, 73, 20], ⟨349, true, (106249/250000)⟩⟩, ⟨.polynomial 51, [77, 76, 27], ⟨137, true, (341913/1000000)⟩⟩, ⟨.polynomial 52, [78, 26, 35], ⟨138, true, (89427/250000)⟩⟩]
def state38 : List Endpoint := [⟨138, true, (89427/250000)⟩, ⟨137, true, (341913/1000000)⟩, ⟨349, true, (106249/250000)⟩, ⟨134, true, (215387/500000)⟩, ⟨128, true, (382037/1000000)⟩, ⟨247, true, (68481/200000)⟩, ⟨124, true, (213361/500000)⟩, ⟨245, true, (24673/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [79, 77, 30], ⟨139, true, (397253/1000000)⟩⟩, ⟨.polynomial 54, [27, 77, 67], ⟨389, true, (393161/1000000)⟩⟩, ⟨.polynomial 55, [17, 75, 74], ⟨145, true, (312723/1000000)⟩⟩, ⟨.polynomial 56, [76, 26, 31], ⟨149, true, (323353/1000000)⟩⟩, ⟨.polynomial 77, [35, 27, 71], ⟨469, true, (69671/200000)⟩⟩, ⟨.polynomial 57, [77, 75, 34], ⟨156, true, (341913/1000000)⟩⟩, ⟨.polynomial 78, [44, 34, 72], ⟨189, true, (413591/1000000)⟩⟩, ⟨.polynomial 58, [24, 74, 73], ⟨689, true, (43231/125000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (43231/125000)⟩, ⟨189, true, (413591/1000000)⟩, ⟨156, true, (341913/1000000)⟩, ⟨469, true, (69671/200000)⟩, ⟨149, true, (323353/1000000)⟩, ⟨145, true, (312723/1000000)⟩, ⟨389, true, (393161/1000000)⟩, ⟨139, true, (397253/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [97, 95, 45, 55, 66], ⟨234, true, (133477/1000000)⟩⟩, ⟨.polynomial 61, [55, 9, 90, 89, 43], ⟨358, true, (4871/25000)⟩⟩, ⟨.polynomial 62, [21, 85, 19, 91, 62], ⟨48, true, (43823/200000)⟩⟩, ⟨.polynomial 63, [2, 86, 18, 92, 63], ⟨248, true, (32109/200000)⟩⟩, ⟨.polynomial 7, [15, 87, 93, 9, 64], ⟨148, true, (56491/250000)⟩⟩, ⟨.polynomial 64, [94, 87, 15, 88, 65], ⟨489, true, (15743/100000)⟩⟩, ⟨.polynomial 9, [94, 89, 4, 11, 68], ⟨345, true, (6121/31250)⟩⟩, ⟨.polynomial 9, [67, 69, 95, 90, 12], ⟨358, false, (420427/1000000)⟩⟩]
def state40 : List Endpoint := [⟨358, false, (420427/1000000)⟩, ⟨345, true, (6121/31250)⟩, ⟨489, true, (15743/100000)⟩, ⟨148, true, (56491/250000)⟩, ⟨248, true, (32109/200000)⟩, ⟨48, true, (43823/200000)⟩, ⟨358, true, (4871/25000)⟩, ⟨234, true, (133477/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 10, [112, 12, 109, 22, 75], ⟨14, true, (71483/500000)⟩⟩, ⟨.polynomial 79, [113, 10, 110, 21, 76], ⟨18, true, (151649/1000000)⟩⟩, ⟨.polynomial 11, [53, 89, 111, 98, 75], ⟨15, true, (110421/1000000)⟩⟩, ⟨.polynomial 87, [107, 13, 105, 51, 38], ⟨126, true, (25937/200000)⟩⟩, ⟨.polynomial 80, [108, 89, 106, 15, 39], ⟨269, true, (148273/1000000)⟩⟩, ⟨.polynomial 65, [108, 87, 34, 7, 79], ⟨479, true, (49489/500000)⟩⟩, ⟨.polynomial 81, [1, 88, 105, 89, 43], ⟨279, true, (17507/125000)⟩⟩, ⟨.polynomial 66, [8, 115, 98, 43, 104, 31, 7], ⟨46, true, (144373/1000000)⟩⟩]
def state41 : List Endpoint := [⟨46, true, (144373/1000000)⟩, ⟨279, true, (17507/125000)⟩, ⟨479, true, (49489/500000)⟩, ⟨269, true, (148273/1000000)⟩, ⟨126, true, (25937/200000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨18, true, (151649/1000000)⟩, ⟨14, true, (71483/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨46, true, (144373/1000000)⟩, ⟨279, true, (17507/125000)⟩, ⟨479, true, (49489/500000)⟩, ⟨269, true, (148273/1000000)⟩, ⟨126, true, (25937/200000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨18, true, (151649/1000000)⟩, ⟨14, true, (71483/500000)⟩, ⟨345, true, (6121/31250)⟩, ⟨489, true, (15743/100000)⟩, ⟨148, true, (56491/250000)⟩, ⟨248, true, (32109/200000)⟩, ⟨48, true, (43823/200000)⟩, ⟨358, true, (4871/25000)⟩, ⟨689, true, (43231/125000)⟩, ⟨156, true, (341913/1000000)⟩, ⟨145, true, (312723/1000000)⟩, ⟨389, true, (393161/1000000)⟩, ⟨139, true, (397253/1000000)⟩, ⟨137, true, (341913/1000000)⟩, ⟨247, true, (68481/200000)⟩, ⟨245, true, (24673/62500)⟩, ⟨56, true, (89399/250000)⟩, ⟨37, true, (181901/500000)⟩, ⟨25, true, (406607/1000000)⟩, ⟨17, true, (51987/500000)⟩, ⟨457, true, (126723/1000000)⟩, ⟨678, true, (19981/125000)⟩, ⟨27, true, (220607/1000000)⟩, ⟨36, true, (49603/500000)⟩, ⟨26, true, (25939/200000)⟩, ⟨368, true, (124183/1000000)⟩, ⟨179, true, (131403/1000000)⟩, ⟨467, true, (31281/200000)⟩, ⟨146, true, (103397/500000)⟩, ⟨135, false, (806023/1000000)⟩, ⟨47, true, (64267/500000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 23, 25, 29, 31, 32, 34, 36, 38, 39, 41, 42, 44, 46, 51, 52, 55, 56, 57, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [63, 23, 13, 36, 69, 82, 40], ⟨78, true, (220673/1000000)⟩⟩, ⟨.polynomial 68, [64, 80, 14, 77, 70, 75, 41], ⟨268, true, (23149/200000)⟩⟩, ⟨.polynomial 92, [9, 40, 63, 85, 27, 10, 37], ⟨47, true, (64859/500000)⟩⟩, ⟨.polynomial 69, [14, 68, 12, 82, 78, 34, 49], ⟨346, true, (33103/250000)⟩⟩, ⟨.polynomial 70, [15, 60, 13, 77, 75, 30, 52], ⟨578, true, (134429/1000000)⟩⟩, ⟨.polynomial 71, [68, 24, 18, 66, 74, 65, 45], ⟨178, true, (38279/200000)⟩⟩, ⟨.polynomial 72, [36, 6, 82], ⟨24, true, (91767/250000)⟩⟩, ⟨.polynomial 83, [86, 10, 72], ⟨239, true, (334273/1000000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (334273/1000000)⟩, ⟨24, true, (91767/250000)⟩, ⟨178, true, (38279/200000)⟩, ⟨578, true, (134429/1000000)⟩, ⟨346, true, (33103/250000)⟩, ⟨47, true, (64859/500000)⟩, ⟨268, true, (23149/200000)⟩, ⟨78, true, (220673/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 88, [84, 12, 42], ⟨124, true, (429479/1000000)⟩⟩, ⟨.polynomial 31, [81, 7, 36], ⟨278, true, (368593/1000000)⟩⟩, ⟨.polynomial 89, [6, 77, 44], ⟨134, true, (216103/500000)⟩⟩, ⟨.polynomial 84, [44, 13, 66], ⟨469, true, (348383/1000000)⟩⟩, ⟨.polynomial 76, [6, 44, 66], ⟨189, true, (207899/500000)⟩⟩, ⟨.polynomial 36, [27, 54], ⟨168, true, (28219/200000)⟩⟩, ⟨.polynomial 37, [19], ⟨13, true, (110421/1000000)⟩⟩, ⟨.polynomial 38, [31], ⟨134, false, (687277/1000000)⟩⟩]
def state43 : List Endpoint := [⟨134, false, (687277/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨168, true, (28219/200000)⟩, ⟨189, true, (207899/500000)⟩, ⟨469, true, (348383/1000000)⟩, ⟨134, true, (216103/500000)⟩, ⟨278, true, (368593/1000000)⟩, ⟨124, true, (429479/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [5], ⟨145, false, (283897/500000)⟩⟩, ⟨.polynomial 39, [25], ⟨135, false, (25129/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 91, 100, 46, 30, 29, 81], ⟨478, true, (59551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 17, 99, 49, 26, 10, 29], ⟨146, true, (104009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 18, 100, 50, 17, 40, 1], ⟨467, true, (3147/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 58, 43, 50, 102, 39, 80], ⟨169, true, (13591/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 53, 102, 51, 47, 41, 16], ⟨167, true, (157499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 18, 22, 105, 104, 82, 10], ⟨179, true, (131781/1000000)⟩⟩]
def state44 : List Endpoint := [⟨179, true, (131781/1000000)⟩, ⟨167, true, (157499/1000000)⟩, ⟨169, true, (13591/62500)⟩, ⟨467, true, (3147/20000)⟩, ⟨146, true, (104009/500000)⟩, ⟨478, true, (59551/500000)⟩, ⟨135, false, (25129/31250)⟩, ⟨145, false, (283897/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 12, 27, 100, 101, 93, 41], ⟨368, true, (31233/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 27, 26, 45, 102, 94, 42], ⟨378, true, (105283/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [65, 53, 24, 98, 110, 51, 32], ⟨16, true, (103741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 41, 30, 25, 48, 90, 89], ⟨456, true, (6637/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [74, 82, 29, 18, 103, 37], ⟨479, true, (24763/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 96, 25, 114, 22, 113], ⟨26, true, (26017/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 10, 97, 26, 74, 39, 71], ⟨689, false, (279539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 46, 98, 68, 114, 16], ⟨36, true, (99441/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (99441/1000000)⟩, ⟨689, false, (279539/500000)⟩, ⟨26, true, (26017/200000)⟩, ⟨479, true, (24763/250000)⟩, ⟨456, true, (6637/31250)⟩, ⟨16, true, (103741/1000000)⟩, ⟨378, true, (105283/500000)⟩, ⟨368, true, (31233/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 47, 99, 69, 72, 15], ⟨456, false, (390813/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 93, 52, 71, 118, 57, 117], ⟨27, true, (28293/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [79, 12, 99, 101, 103, 44, 43], ⟨468, true, (24019/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [78, 11, 6, 96, 0, 21, 49], ⟨678, true, (160259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [78, 30, 31, 96, 58, 9, 116], ⟨67, true, (17431/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [78, 91, 13, 31, 53, 100, 99], ⟨457, true, (126739/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 92, 93, 2, 11, 44, 119], ⟨17, true, (52271/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [8, 93, 94, 3, 42, 110], ⟨279, true, (35027/250000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (35027/250000)⟩, ⟨17, true, (52271/500000)⟩, ⟨457, true, (126739/1000000)⟩, ⟨67, true, (17431/100000)⟩, ⟨678, true, (160259/1000000)⟩, ⟨468, true, (24019/200000)⟩, ⟨27, true, (28293/125000)⟩, ⟨456, false, (390813/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨279, true, (35027/250000)⟩, ⟨17, true, (52271/500000)⟩, ⟨457, true, (126739/1000000)⟩, ⟨67, true, (17431/100000)⟩, ⟨678, true, (160259/1000000)⟩, ⟨27, true, (28293/125000)⟩, ⟨456, false, (390813/1000000)⟩, ⟨36, true, (99441/1000000)⟩, ⟨26, true, (26017/200000)⟩, ⟨479, true, (24763/250000)⟩, ⟨456, true, (6637/31250)⟩, ⟨378, true, (105283/500000)⟩, ⟨368, true, (31233/250000)⟩, ⟨179, true, (131781/1000000)⟩, ⟨167, true, (157499/1000000)⟩, ⟨169, true, (13591/62500)⟩, ⟨467, true, (3147/20000)⟩, ⟨146, true, (104009/500000)⟩, ⟨135, false, (25129/31250)⟩, ⟨134, false, (687277/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨168, true, (28219/200000)⟩, ⟨239, true, (334273/1000000)⟩, ⟨178, true, (38279/200000)⟩, ⟨346, true, (33103/250000)⟩, ⟨47, true, (64859/500000)⟩, ⟨268, true, (23149/200000)⟩, ⟨46, true, (144373/1000000)⟩, ⟨126, true, (25937/200000)⟩, ⟨345, true, (6121/31250)⟩, ⟨248, true, (32109/200000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 32, 34, 36, 37, 38, 40, 44, 48, 51, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [5, 76, 67], ⟨25, true, (51543/125000)⟩⟩, ⟨.polynomial 90, [8, 28, 25], ⟨34, true, (188113/500000)⟩⟩, ⟨.polynomial 43, [9, 5, 62], ⟨37, true, (366751/1000000)⟩⟩, ⟨.polynomial 44, [28, 79, 5], ⟨45, true, (349457/1000000)⟩⟩, ⟨.polynomial 45, [80, 7, 56], ⟨56, true, (36031/100000)⟩⟩, ⟨.polynomial 48, [75, 73, 15], ⟨245, true, (24899/62500)⟩⟩, ⟨.polynomial 91, [76, 34, 23], ⟨124, true, (430703/1000000)⟩⟩, ⟨.polynomial 49, [77, 73, 23], ⟨247, true, (6867/20000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (6867/20000)⟩, ⟨124, true, (430703/1000000)⟩, ⟨245, true, (24899/62500)⟩, ⟨56, true, (36031/100000)⟩, ⟨45, true, (349457/1000000)⟩, ⟨37, true, (366751/1000000)⟩, ⟨34, true, (188113/500000)⟩, ⟨25, true, (51543/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 85, [36, 34, 29], ⟨128, true, (15461/40000)⟩⟩, ⟨.polynomial 86, [33, 70, 26], ⟨134, true, (43343/100000)⟩⟩, ⟨.polynomial 0, [74, 68, 19], ⟨349, true, (212549/500000)⟩⟩, ⟨.polynomial 51, [72, 71, 25], ⟨137, true, (343499/1000000)⟩⟩, ⟨.polynomial 52, [73, 24, 33], ⟨138, true, (359027/1000000)⟩⟩, ⟨.polynomial 53, [74, 72, 28], ⟨139, true, (6304/15625)⟩⟩, ⟨.polynomial 54, [25, 72, 62], ⟨389, true, (198283/500000)⟩⟩, ⟨.polynomial 55, [17, 70, 69], ⟨145, true, (312739/1000000)⟩⟩]
def state48 : List Endpoint := [⟨145, true, (312739/1000000)⟩, ⟨389, true, (198283/500000)⟩, ⟨139, true, (6304/15625)⟩, ⟨138, true, (359027/1000000)⟩, ⟨137, true, (343499/1000000)⟩, ⟨349, true, (212549/500000)⟩, ⟨134, true, (43343/100000)⟩, ⟨128, true, (15461/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 56, [71, 25, 29], ⟨149, true, (323833/1000000)⟩⟩, ⟨.polynomial 77, [33, 26, 66], ⟨469, true, (174701/500000)⟩⟩, ⟨.polynomial 57, [72, 70, 32], ⟨156, true, (343499/1000000)⟩⟩, ⟨.polynomial 78, [42, 32, 67], ⟨189, true, (26011/62500)⟩⟩, ⟨.polynomial 58, [24, 69, 68], ⟨689, true, (346259/1000000)⟩⟩, ⟨.polynomial 59, [92, 90, 43, 51, 61], ⟨234, true, (67609/500000)⟩⟩, ⟨.polynomial 61, [51, 9, 85, 84, 41], ⟨358, true, (196231/1000000)⟩⟩, ⟨.polynomial 62, [21, 80, 19, 86, 57], ⟨48, true, (4411/20000)⟩⟩]
def state49 : List Endpoint := [⟨48, true, (4411/20000)⟩, ⟨358, true, (196231/1000000)⟩, ⟨234, true, (67609/500000)⟩, ⟨689, true, (346259/1000000)⟩, ⟨189, true, (26011/62500)⟩, ⟨156, true, (343499/1000000)⟩, ⟨469, true, (174701/500000)⟩, ⟨149, true, (323833/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 63, [2, 81, 18, 87, 58], ⟨248, true, (162173/1000000)⟩⟩, ⟨.polynomial 7, [15, 82, 88, 9, 59], ⟨148, true, (28347/125000)⟩⟩, ⟨.polynomial 64, [89, 82, 15, 83, 60], ⟨489, true, (157461/1000000)⟩⟩, ⟨.polynomial 9, [89, 84, 4, 11, 63], ⟨345, true, (49139/250000)⟩⟩, ⟨.polynomial 9, [62, 64, 90, 85, 12], ⟨358, false, (210203/500000)⟩⟩, ⟨.polynomial 10, [107, 12, 104, 22, 70], ⟨14, true, (143817/1000000)⟩⟩, ⟨.polynomial 79, [108, 10, 105, 21, 71], ⟨18, true, (152997/1000000)⟩⟩, ⟨.polynomial 87, [101, 12, 99, 48, 37], ⟨126, true, (65621/500000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (65621/500000)⟩, ⟨18, true, (152997/1000000)⟩, ⟨14, true, (143817/1000000)⟩, ⟨358, false, (210203/500000)⟩, ⟨345, true, (49139/250000)⟩, ⟨489, true, (157461/1000000)⟩, ⟨148, true, (28347/125000)⟩, ⟨248, true, (162173/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 80, [102, 83, 100, 14, 38], ⟨269, true, (149537/1000000)⟩⟩, ⟨.polynomial 65, [102, 81, 33, 6, 73], ⟨479, true, (49533/500000)⟩⟩, ⟨.polynomial 66, [6, 108, 91, 41, 97, 29, 5], ⟨46, true, (4537/31250)⟩⟩, ⟨.polynomial 67, [92, 32, 12, 60, 98, 111, 69], ⟨78, true, (222913/1000000)⟩⟩, ⟨.polynomial 68, [93, 109, 13, 106, 99, 104, 70], ⟨268, true, (14521/125000)⟩⟩, ⟨.polynomial 92, [7, 69, 92, 114, 38, 9, 55], ⟨47, true, (32599/250000)⟩⟩, ⟨.polynomial 69, [13, 97, 11, 111, 107, 50, 78], ⟨346, true, (133183/1000000)⟩⟩, ⟨.polynomial 70, [14, 89, 12, 106, 104, 41, 81], ⟨578, true, (67309/500000)⟩⟩]
def state51 : List Endpoint := [⟨578, true, (67309/500000)⟩, ⟨346, true, (133183/1000000)⟩, ⟨47, true, (32599/250000)⟩, ⟨268, true, (14521/125000)⟩, ⟨78, true, (222913/1000000)⟩, ⟨46, true, (4537/31250)⟩, ⟨479, true, (49533/500000)⟩, ⟨269, true, (149537/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨578, true, (67309/500000)⟩, ⟨346, true, (133183/1000000)⟩, ⟨47, true, (32599/250000)⟩, ⟨268, true, (14521/125000)⟩, ⟨78, true, (222913/1000000)⟩, ⟨46, true, (4537/31250)⟩, ⟨479, true, (49533/500000)⟩, ⟨269, true, (149537/1000000)⟩, ⟨126, true, (65621/500000)⟩, ⟨18, true, (152997/1000000)⟩, ⟨14, true, (143817/1000000)⟩, ⟨345, true, (49139/250000)⟩, ⟨489, true, (157461/1000000)⟩, ⟨148, true, (28347/125000)⟩, ⟨248, true, (162173/1000000)⟩, ⟨48, true, (4411/20000)⟩, ⟨358, true, (196231/1000000)⟩, ⟨689, true, (346259/1000000)⟩, ⟨156, true, (343499/1000000)⟩, ⟨145, true, (312739/1000000)⟩, ⟨389, true, (198283/500000)⟩, ⟨139, true, (6304/15625)⟩, ⟨137, true, (343499/1000000)⟩, ⟨247, true, (6867/20000)⟩, ⟨245, true, (24899/62500)⟩, ⟨56, true, (36031/100000)⟩, ⟨25, true, (51543/125000)⟩, ⟨17, true, (52271/500000)⟩, ⟨678, true, (160259/1000000)⟩, ⟨27, true, (28293/125000)⟩, ⟨456, false, (390813/1000000)⟩, ⟨36, true, (99441/1000000)⟩, ⟨26, true, (26017/200000)⟩, ⟨368, true, (31233/250000)⟩, ⟨179, true, (131781/1000000)⟩, ⟨467, true, (3147/20000)⟩, ⟨146, true, (104009/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 24, 25, 26, 28, 32, 34, 35, 39, 41, 44, 45, 46, 47, 48, 52, 53, 56, 57, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 71, [64, 22, 16, 62, 70, 61, 41], ⟨178, true, (1923/10000)⟩⟩, ⟨.polynomial 93, [25, 57, 76, 7, 78, 58, 31], ⟨279, true, (70253/500000)⟩⟩, ⟨.polynomial 72, [34, 7, 79], ⟨24, true, (368269/1000000)⟩⟩, ⟨.polynomial 83, [83, 10, 69], ⟨239, true, (335537/1000000)⟩⟩, ⟨.polynomial 88, [81, 12, 40], ⟨124, true, (21613/50000)⟩⟩, ⟨.polynomial 31, [78, 8, 33], ⟨278, true, (369427/1000000)⟩⟩, ⟨.polynomial 89, [7, 74, 42], ⟨134, true, (434201/1000000)⟩⟩, ⟨.polynomial 84, [42, 13, 63], ⟨469, true, (43677/125000)⟩⟩]
def state52 : List Endpoint := [⟨469, true, (43677/125000)⟩, ⟨134, true, (434201/1000000)⟩, ⟨278, true, (369427/1000000)⟩, ⟨124, true, (21613/50000)⟩, ⟨239, true, (335537/1000000)⟩, ⟨24, true, (368269/1000000)⟩, ⟨279, true, (70253/500000)⟩, ⟨178, true, (1923/10000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 76, [7, 42, 63], ⟨189, true, (417081/1000000)⟩⟩, ⟨.polynomial 36, [26, 51], ⟨168, true, (70631/500000)⟩⟩, ⟨.polynomial 38, [29], ⟨134, false, (687261/1000000)⟩⟩, ⟨.polynomial 38, [4], ⟨145, false, (565799/1000000)⟩⟩, ⟨.polynomial 39, [23], ⟨135, false, (200861/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 87, 96, 42, 28, 27, 77], ⟨478, true, (59757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 17, 95, 46, 24, 9, 27], ⟨146, true, (209229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 18, 96, 47, 17, 38, 1], ⟨467, true, (15791/100000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (15791/100000)⟩, ⟨146, true, (209229/1000000)⟩, ⟨478, true, (59757/500000)⟩, ⟨135, false, (200861/250000)⟩, ⟨145, false, (565799/1000000)⟩, ⟨134, false, (687261/1000000)⟩, ⟨168, true, (70631/500000)⟩, ⟨189, true, (417081/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 54, 41, 47, 98, 37, 76], ⟨169, true, (220957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 50, 98, 48, 44, 39, 16], ⟨167, true, (79163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 18, 22, 101, 100, 78, 9], ⟨179, true, (26387/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 11, 26, 96, 97, 89, 39], ⟨368, true, (62647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 26, 18, 43, 98, 90, 40], ⟨378, true, (53057/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [61, 49, 24, 94, 106, 48, 30], ⟨16, true, (52027/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 39, 29, 25, 46, 86, 85], ⟨456, true, (106979/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [70, 78, 21, 17, 99, 35], ⟨479, true, (49569/500000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (49569/500000)⟩, ⟨456, true, (106979/500000)⟩, ⟨16, true, (52027/500000)⟩, ⟨378, true, (53057/250000)⟩, ⟨368, true, (62647/500000)⟩, ⟨179, true, (26387/200000)⟩, ⟨167, true, (79163/500000)⟩, ⟨169, true, (220957/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 92, 25, 110, 21, 109], ⟨26, true, (130249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 10, 93, 26, 70, 37, 67], ⟨689, false, (8734/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 44, 94, 64, 110, 63], ⟨36, true, (3981/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 45, 95, 65, 68, 15], ⟨456, false, (77847/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 89, 50, 67, 114, 54, 113], ⟨27, true, (22953/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [75, 12, 95, 97, 99, 42, 41], ⟨468, true, (120211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 11, 6, 92, 0, 20, 47], ⟨678, true, (32087/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 30, 31, 92, 56, 9, 112], ⟨67, true, (175567/1000000)⟩⟩]
def state55 : List Endpoint := [⟨67, true, (175567/1000000)⟩, ⟨678, true, (32087/200000)⟩, ⟨468, true, (120211/1000000)⟩, ⟨27, true, (22953/100000)⟩, ⟨456, false, (77847/200000)⟩, ⟨36, true, (3981/40000)⟩, ⟨689, false, (8734/15625)⟩, ⟨26, true, (130249/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨67, true, (175567/1000000)⟩, ⟨678, true, (32087/200000)⟩, ⟨27, true, (22953/100000)⟩, ⟨456, false, (77847/200000)⟩, ⟨36, true, (3981/40000)⟩, ⟨689, false, (8734/15625)⟩, ⟨26, true, (130249/1000000)⟩, ⟨479, true, (49569/500000)⟩, ⟨456, true, (106979/500000)⟩, ⟨16, true, (52027/500000)⟩, ⟨378, true, (53057/250000)⟩, ⟨368, true, (62647/500000)⟩, ⟨179, true, (26387/200000)⟩, ⟨167, true, (79163/500000)⟩, ⟨169, true, (220957/1000000)⟩, ⟨467, true, (15791/100000)⟩, ⟨146, true, (209229/1000000)⟩, ⟨135, false, (200861/250000)⟩, ⟨134, false, (687261/1000000)⟩, ⟨168, true, (70631/500000)⟩, ⟨239, true, (335537/1000000)⟩, ⟨279, true, (70253/500000)⟩, ⟨178, true, (1923/10000)⟩, ⟨346, true, (133183/1000000)⟩, ⟨47, true, (32599/250000)⟩, ⟨268, true, (14521/125000)⟩, ⟨46, true, (4537/31250)⟩, ⟨126, true, (65621/500000)⟩, ⟨18, true, (152997/1000000)⟩, ⟨345, true, (49139/250000)⟩, ⟨248, true, (162173/1000000)⟩, ⟨145, true, (312739/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 28, 30, 31, 33, 34, 35, 37, 40, 41, 43, 46, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [37, 50, 12, 22, 31, 59, 58], ⟨457, true, (126741/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [6, 51, 52, 2, 10, 29, 78], ⟨17, true, (104821/1000000)⟩⟩, ⟨.polynomial 42, [4, 80, 71], ⟨25, true, (41553/100000)⟩⟩, ⟨.polynomial 90, [7, 29, 26], ⟨34, true, (94473/250000)⟩⟩, ⟨.polynomial 43, [8, 4, 66], ⟨37, true, (92023/250000)⟩⟩, ⟨.polynomial 44, [29, 83, 4], ⟨45, true, (350137/1000000)⟩⟩, ⟨.polynomial 45, [84, 6, 60], ⟨56, true, (361567/1000000)⟩⟩, ⟨.polynomial 48, [79, 77, 15], ⟨245, true, (199979/500000)⟩⟩]
def state56 : List Endpoint := [⟨245, true, (199979/500000)⟩, ⟨56, true, (361567/1000000)⟩, ⟨45, true, (350137/1000000)⟩, ⟨37, true, (92023/250000)⟩, ⟨34, true, (94473/250000)⟩, ⟨25, true, (41553/100000)⟩, ⟨17, true, (104821/1000000)⟩, ⟨457, true, (126741/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 91, [80, 35, 24], ⟨124, true, (433471/1000000)⟩⟩, ⟨.polynomial 49, [81, 77, 24], ⟨247, true, (34391/100000)⟩⟩, ⟨.polynomial 85, [37, 35, 29], ⟨128, true, (6073/15625)⟩⟩, ⟨.polynomial 86, [34, 74, 27], ⟨134, true, (108853/250000)⟩⟩, ⟨.polynomial 0, [78, 72, 19], ⟨349, true, (13287/31250)⟩⟩, ⟨.polynomial 51, [76, 75, 26], ⟨137, true, (172163/500000)⟩⟩, ⟨.polynomial 52, [77, 25, 33], ⟨138, true, (89889/250000)⟩⟩, ⟨.polynomial 53, [78, 76, 29], ⟨139, true, (406957/1000000)⟩⟩]
def state57 : List Endpoint := [⟨139, true, (406957/1000000)⟩, ⟨138, true, (89889/250000)⟩, ⟨137, true, (172163/500000)⟩, ⟨349, true, (13287/31250)⟩, ⟨134, true, (108853/250000)⟩, ⟨128, true, (6073/15625)⟩, ⟨247, true, (34391/100000)⟩, ⟨124, true, (433471/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 54, [26, 76, 66], ⟨389, true, (99557/250000)⟩⟩, ⟨.polynomial 55, [16, 74, 73], ⟨145, true, (312741/1000000)⟩⟩, ⟨.polynomial 56, [75, 25, 30], ⟨149, true, (324073/1000000)⟩⟩, ⟨.polynomial 77, [34, 26, 70], ⟨469, true, (10939/31250)⟩⟩, ⟨.polynomial 57, [76, 74, 33], ⟨156, true, (172163/500000)⟩⟩, ⟨.polynomial 78, [43, 33, 71], ⟨189, true, (83447/200000)⟩⟩, ⟨.polynomial 58, [23, 73, 72], ⟨689, true, (69287/200000)⟩⟩, ⟨.polynomial 59, [96, 94, 43, 53, 65], ⟨234, true, (5443/40000)⟩⟩]
def state58 : List Endpoint := [⟨234, true, (5443/40000)⟩, ⟨689, true, (69287/200000)⟩, ⟨189, true, (83447/200000)⟩, ⟨156, true, (172163/500000)⟩, ⟨469, true, (10939/31250)⟩, ⟨149, true, (324073/1000000)⟩, ⟨145, true, (312741/1000000)⟩, ⟨389, true, (99557/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [53, 9, 89, 88, 42], ⟨358, true, (24593/125000)⟩⟩, ⟨.polynomial 62, [21, 84, 19, 90, 61], ⟨48, true, (221263/1000000)⟩⟩, ⟨.polynomial 63, [2, 85, 18, 91, 62], ⟨248, true, (162911/1000000)⟩⟩, ⟨.polynomial 7, [15, 86, 92, 9, 63], ⟨148, true, (227379/1000000)⟩⟩, ⟨.polynomial 64, [93, 86, 15, 87, 64], ⟨489, true, (157487/1000000)⟩⟩, ⟨.polynomial 9, [93, 88, 4, 11, 67], ⟨345, true, (196807/1000000)⟩⟩, ⟨.polynomial 9, [66, 68, 94, 89, 12], ⟨358, false, (420403/1000000)⟩⟩, ⟨.polynomial 10, [111, 12, 108, 22, 74], ⟨14, true, (14439/100000)⟩⟩]
def state59 : List Endpoint := [⟨14, true, (14439/100000)⟩, ⟨358, false, (420403/1000000)⟩, ⟨345, true, (196807/1000000)⟩, ⟨489, true, (157487/1000000)⟩, ⟨148, true, (227379/1000000)⟩, ⟨248, true, (162911/1000000)⟩, ⟨48, true, (221263/1000000)⟩, ⟨358, true, (24593/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 79, [112, 10, 109, 21, 75], ⟨18, true, (19201/125000)⟩⟩, ⟨.polynomial 87, [105, 12, 103, 49, 36], ⟨126, true, (132261/1000000)⟩⟩, ⟨.polynomial 80, [106, 87, 104, 14, 37], ⟨269, true, (75149/500000)⟩⟩, ⟨.polynomial 65, [106, 85, 56, 6, 77], ⟨479, true, (49571/500000)⟩⟩, ⟨.polynomial 66, [6, 112, 95, 40, 101, 29, 5], ⟨46, true, (145537/1000000)⟩⟩, ⟨.polynomial 67, [96, 32, 12, 61, 102, 115, 73], ⟨78, true, (111987/500000)⟩⟩, ⟨.polynomial 68, [97, 113, 13, 110, 103, 108, 74], ⟨268, true, (29081/250000)⟩⟩, ⟨.polynomial 92, [7, 73, 96, 118, 37, 9, 56], ⟨47, true, (65353/500000)⟩⟩]
def state60 : List Endpoint := [⟨47, true, (65353/500000)⟩, ⟨268, true, (29081/250000)⟩, ⟨78, true, (111987/500000)⟩, ⟨46, true, (145537/1000000)⟩, ⟨479, true, (49571/500000)⟩, ⟨269, true, (75149/500000)⟩, ⟨126, true, (132261/1000000)⟩, ⟨18, true, (19201/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨47, true, (65353/500000)⟩, ⟨268, true, (29081/250000)⟩, ⟨78, true, (111987/500000)⟩, ⟨46, true, (145537/1000000)⟩, ⟨479, true, (49571/500000)⟩, ⟨269, true, (75149/500000)⟩, ⟨126, true, (132261/1000000)⟩, ⟨18, true, (19201/125000)⟩, ⟨14, true, (14439/100000)⟩, ⟨345, true, (196807/1000000)⟩, ⟨489, true, (157487/1000000)⟩, ⟨148, true, (227379/1000000)⟩, ⟨248, true, (162911/1000000)⟩, ⟨48, true, (221263/1000000)⟩, ⟨358, true, (24593/125000)⟩, ⟨234, true, (5443/40000)⟩, ⟨689, true, (69287/200000)⟩, ⟨156, true, (172163/500000)⟩, ⟨145, true, (312741/1000000)⟩, ⟨389, true, (99557/250000)⟩, ⟨139, true, (406957/1000000)⟩, ⟨137, true, (172163/500000)⟩, ⟨247, true, (34391/100000)⟩, ⟨245, true, (199979/500000)⟩, ⟨56, true, (361567/1000000)⟩, ⟨25, true, (41553/100000)⟩, ⟨17, true, (104821/1000000)⟩, ⟨457, true, (126741/1000000)⟩, ⟨678, true, (32087/200000)⟩, ⟨27, true, (22953/100000)⟩, ⟨456, false, (77847/200000)⟩, ⟨36, true, (3981/40000)⟩, ⟨26, true, (130249/1000000)⟩, ⟨368, true, (62647/500000)⟩, ⟨179, true, (26387/200000)⟩, ⟨467, true, (15791/100000)⟩, ⟨146, true, (209229/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 26, 30, 32, 33, 37, 38, 39, 41, 42, 43, 44, 46, 51, 52, 55, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [12, 66, 10, 80, 76, 33, 47], ⟨346, true, (8347/62500)⟩⟩, ⟨.polynomial 70, [13, 58, 11, 75, 73, 28, 50], ⟨578, true, (134701/1000000)⟩⟩, ⟨.polynomial 71, [66, 23, 16, 64, 72, 63, 43], ⟨178, true, (192707/1000000)⟩⟩, ⟨.polynomial 93, [26, 59, 78, 7, 80, 60, 33], ⟨279, true, (14147/100000)⟩⟩, ⟨.polynomial 83, [84, 9, 70], ⟨239, true, (168149/500000)⟩⟩, ⟨.polynomial 88, [82, 11, 41], ⟨124, true, (43449/100000)⟩⟩, ⟨.polynomial 31, [79, 7, 34], ⟨278, true, (369759/1000000)⟩⟩, ⟨.polynomial 89, [6, 75, 43], ⟨134, true, (435781/1000000)⟩⟩]
def state61 : List Endpoint := [⟨134, true, (435781/1000000)⟩, ⟨278, true, (369759/1000000)⟩, ⟨124, true, (43449/100000)⟩, ⟨239, true, (168149/500000)⟩, ⟨279, true, (14147/100000)⟩, ⟨178, true, (192707/1000000)⟩, ⟨578, true, (134701/1000000)⟩, ⟨346, true, (8347/62500)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 84, [43, 12, 64], ⟨469, true, (87513/250000)⟩⟩, ⟨.polynomial 76, [6, 43, 64], ⟨189, true, (208821/500000)⟩⟩, ⟨.polynomial 36, [26, 52], ⟨168, true, (70667/500000)⟩⟩, ⟨.polynomial 94, [26], ⟨123, true, (5443/40000)⟩⟩, ⟨.polynomial 38, [30], ⟨134, false, (687259/1000000)⟩⟩, ⟨.polynomial 38, [5], ⟨145, false, (564219/1000000)⟩⟩, ⟨.polynomial 39, [23], ⟨135, false, (803193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 89, 98, 44, 52, 3, 0], ⟨137, false, (553457/1000000)⟩⟩]
def state62 : List Endpoint := [⟨137, false, (553457/1000000)⟩, ⟨135, false, (803193/1000000)⟩, ⟨145, false, (564219/1000000)⟩, ⟨134, false, (687259/1000000)⟩, ⟨123, true, (5443/40000)⟩, ⟨168, true, (70667/500000)⟩, ⟨189, true, (208821/500000)⟩, ⟨469, true, (87513/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 90, 99, 45, 29, 28, 80], ⟨478, true, (11971/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 18, 98, 49, 25, 11, 28], ⟨146, true, (2101/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 19, 99, 50, 18, 40, 1], ⟨467, true, (158191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 57, 43, 50, 101, 39, 79], ⟨169, true, (55713/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 53, 101, 51, 46, 41, 17], ⟨167, true, (19841/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 19, 23, 104, 103, 81, 11], ⟨179, true, (66001/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 13, 27, 99, 100, 92, 41], ⟨368, true, (125471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 27, 19, 45, 101, 93, 42], ⟨378, true, (213077/1000000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (213077/1000000)⟩, ⟨368, true, (125471/1000000)⟩, ⟨179, true, (66001/500000)⟩, ⟨167, true, (19841/125000)⟩, ⟨169, true, (55713/250000)⟩, ⟨467, true, (158191/1000000)⟩, ⟨146, true, (2101/10000)⟩, ⟨478, true, (11971/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [64, 52, 25, 97, 109, 50, 31], ⟨16, true, (521/5000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 41, 30, 26, 48, 89, 88], ⟨456, true, (53661/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [73, 81, 22, 19, 102, 36], ⟨479, true, (19863/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 9, 95, 26, 72, 37, 69], ⟨689, false, (558927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 45, 96, 66, 114, 53, 113], ⟨26, true, (26069/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 46, 97, 67, 113, 66], ⟨36, true, (24889/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 47, 98, 68, 71, 16], ⟨456, false, (12131/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 92, 52, 70, 117, 56, 116], ⟨27, true, (231267/1000000)⟩⟩]
def state64 : List Endpoint := [⟨27, true, (231267/1000000)⟩, ⟨456, false, (12131/31250)⟩, ⟨36, true, (24889/250000)⟩, ⟨26, true, (26069/200000)⟩, ⟨689, false, (558927/1000000)⟩, ⟨479, true, (19863/200000)⟩, ⟨456, true, (53661/250000)⟩, ⟨16, true, (521/5000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨27, true, (231267/1000000)⟩, ⟨456, false, (12131/31250)⟩, ⟨36, true, (24889/250000)⟩, ⟨26, true, (26069/200000)⟩, ⟨689, false, (558927/1000000)⟩, ⟨479, true, (19863/200000)⟩, ⟨456, true, (53661/250000)⟩, ⟨16, true, (521/5000)⟩, ⟨378, true, (213077/1000000)⟩, ⟨368, true, (125471/1000000)⟩, ⟨179, true, (66001/500000)⟩, ⟨167, true, (19841/125000)⟩, ⟨169, true, (55713/250000)⟩, ⟨467, true, (158191/1000000)⟩, ⟨146, true, (2101/10000)⟩, ⟨137, false, (553457/1000000)⟩, ⟨135, false, (803193/1000000)⟩, ⟨134, false, (687259/1000000)⟩, ⟨168, true, (70667/500000)⟩, ⟨239, true, (168149/500000)⟩, ⟨279, true, (14147/100000)⟩, ⟨178, true, (192707/1000000)⟩, ⟨578, true, (134701/1000000)⟩, ⟨346, true, (8347/62500)⟩, ⟨47, true, (65353/500000)⟩, ⟨268, true, (29081/250000)⟩, ⟨46, true, (145537/1000000)⟩, ⟨126, true, (132261/1000000)⟩, ⟨18, true, (19201/125000)⟩, ⟨345, true, (196807/1000000)⟩, ⟨489, true, (157487/1000000)⟩, ⟨148, true, (227379/1000000)⟩, ⟨248, true, (162911/1000000)⟩, ⟨689, true, (69287/200000)⟩, ⟨145, true, (312741/1000000)⟩, ⟨56, true, (361567/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨357, true, (17179/125000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 41, 42, 43, 44, 48, 50, 56, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [15, 11, 65, 66, 67, 37], ⟨356, true, (139709/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 13, 65, 67, 69, 32, 31], ⟨468, true, (120297/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 12, 7, 62, 0, 20, 35], ⟨678, true, (8027/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 24, 25, 62, 38, 10, 82], ⟨67, true, (176147/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [44, 57, 14, 25, 38, 66, 65], ⟨457, true, (63371/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [9, 58, 59, 2, 12, 33, 85], ⟨17, true, (26237/250000)⟩⟩, ⟨.polynomial 42, [6, 87, 78], ⟨25, true, (417267/1000000)⟩⟩, ⟨.polynomial 90, [9, 33, 30], ⟨34, true, (75729/200000)⟩⟩]
def state65 : List Endpoint := [⟨34, true, (75729/200000)⟩, ⟨25, true, (417267/1000000)⟩, ⟨17, true, (26237/250000)⟩, ⟨457, true, (63371/500000)⟩, ⟨67, true, (176147/1000000)⟩, ⟨678, true, (8027/50000)⟩, ⟨468, true, (120297/1000000)⟩, ⟨356, true, (139709/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 43, [10, 4, 73], ⟨37, true, (368703/1000000)⟩⟩, ⟨.polynomial 44, [33, 90, 4], ⟨45, true, (21903/62500)⟩⟩, ⟨.polynomial 45, [91, 6, 67], ⟨56, true, (362147/1000000)⟩⟩, ⟨.polynomial 46, [89, 84, 10], ⟨235, true, (325709/1000000)⟩⟩, ⟨.polynomial 48, [87, 85, 18], ⟨245, true, (100161/250000)⟩⟩, ⟨.polynomial 91, [88, 40, 27], ⟨124, true, (435361/1000000)⟩⟩, ⟨.polynomial 49, [89, 85, 27], ⟨247, true, (344191/1000000)⟩⟩, ⟨.polynomial 85, [42, 40, 33], ⟨128, true, (389919/1000000)⟩⟩]
def state66 : List Endpoint := [⟨128, true, (389919/1000000)⟩, ⟨247, true, (344191/1000000)⟩, ⟨124, true, (435361/1000000)⟩, ⟨245, true, (100161/250000)⟩, ⟨235, true, (325709/1000000)⟩, ⟨56, true, (362147/1000000)⟩, ⟨45, true, (21903/62500)⟩, ⟨37, true, (368703/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 86, [39, 82, 30], ⟨134, true, (109163/250000)⟩⟩, ⟨.polynomial 0, [86, 80, 22], ⟨349, true, (425361/1000000)⟩⟩, ⟨.polynomial 51, [84, 83, 29], ⟨137, true, (43091/125000)⟩⟩, ⟨.polynomial 52, [85, 28, 37], ⟨138, true, (71961/200000)⟩⟩, ⟨.polynomial 53, [86, 84, 32], ⟨139, true, (102213/250000)⟩⟩, ⟨.polynomial 54, [29, 84, 74], ⟨389, true, (399077/1000000)⟩⟩, ⟨.polynomial 55, [17, 82, 81], ⟨145, true, (156371/500000)⟩⟩, ⟨.polynomial 56, [83, 28, 33], ⟨149, true, (324317/1000000)⟩⟩]
def state67 : List Endpoint := [⟨149, true, (324317/1000000)⟩, ⟨145, true, (156371/500000)⟩, ⟨389, true, (399077/1000000)⟩, ⟨139, true, (102213/250000)⟩, ⟨138, true, (71961/200000)⟩, ⟨137, true, (43091/125000)⟩, ⟨349, true, (425361/1000000)⟩, ⟨134, true, (109163/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 77, [37, 29, 78], ⟨469, true, (175253/500000)⟩⟩, ⟨.polynomial 57, [84, 82, 36], ⟨156, true, (43091/125000)⟩⟩, ⟨.polynomial 78, [47, 36, 79], ⟨189, true, (417709/1000000)⟩⟩, ⟨.polynomial 58, [24, 81, 80], ⟨689, true, (17327/50000)⟩⟩, ⟨.polynomial 59, [104, 102, 47, 60, 73], ⟨234, true, (273/2000)⟩⟩, ⟨.polynomial 60, [111, 95, 65, 28, 45], ⟨36, true, (99563/1000000)⟩⟩, ⟨.polynomial 61, [59, 10, 98, 97, 47], ⟨358, true, (196947/1000000)⟩⟩, ⟨.polynomial 62, [23, 93, 21, 99, 70], ⟨48, true, (221587/1000000)⟩⟩]
def state68 : List Endpoint := [⟨48, true, (221587/1000000)⟩, ⟨358, true, (196947/1000000)⟩, ⟨36, true, (99563/1000000)⟩, ⟨234, true, (273/2000)⟩, ⟨689, true, (17327/50000)⟩, ⟨189, true, (417709/1000000)⟩, ⟨156, true, (43091/125000)⟩, ⟨469, true, (175253/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨48, true, (221587/1000000)⟩, ⟨358, true, (196947/1000000)⟩, ⟨36, true, (99563/1000000)⟩, ⟨234, true, (273/2000)⟩, ⟨689, true, (17327/50000)⟩, ⟨189, true, (417709/1000000)⟩, ⟨156, true, (43091/125000)⟩, ⟨469, true, (175253/500000)⟩, ⟨149, true, (324317/1000000)⟩, ⟨145, true, (156371/500000)⟩, ⟨389, true, (399077/1000000)⟩, ⟨139, true, (102213/250000)⟩, ⟨137, true, (43091/125000)⟩, ⟨349, true, (425361/1000000)⟩, ⟨134, true, (109163/250000)⟩, ⟨128, true, (389919/1000000)⟩, ⟨247, true, (344191/1000000)⟩, ⟨124, true, (435361/1000000)⟩, ⟨245, true, (100161/250000)⟩, ⟨235, true, (325709/1000000)⟩, ⟨56, true, (362147/1000000)⟩, ⟨37, true, (368703/1000000)⟩, ⟨25, true, (417267/1000000)⟩, ⟨17, true, (26237/250000)⟩, ⟨457, true, (63371/500000)⟩, ⟨678, true, (8027/50000)⟩, ⟨356, true, (139709/1000000)⟩, ⟨27, true, (231267/1000000)⟩, ⟨456, false, (12131/31250)⟩, ⟨26, true, (26069/200000)⟩, ⟨368, true, (125471/1000000)⟩, ⟨179, true, (66001/500000)⟩, ⟨467, true, (158191/1000000)⟩, ⟨146, true, (2101/10000)⟩, ⟨135, false, (803193/1000000)⟩, ⟨279, true, (14147/100000)⟩, ⟨47, true, (65353/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 31, 32, 33, 35, 41, 42, 45, 46, 48, 52, 56, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 63, [3, 62, 18, 68, 39], ⟨248, true, (163249/1000000)⟩⟩, ⟨.polynomial 7, [15, 63, 69, 10, 40], ⟨148, true, (227757/1000000)⟩⟩, ⟨.polynomial 64, [70, 63, 15, 64, 41], ⟨489, true, (157541/1000000)⟩⟩, ⟨.polynomial 8, [85, 75, 84, 22, 55], ⟨357, true, (137439/1000000)⟩⟩, ⟨.polynomial 9, [71, 66, 5, 13, 45], ⟨345, true, (98453/500000)⟩⟩, ⟨.polynomial 9, [44, 46, 72, 67, 14], ⟨358, false, (210201/500000)⟩⟩, ⟨.polynomial 10, [89, 14, 86, 23, 52], ⟨14, true, (144797/1000000)⟩⟩, ⟨.polynomial 79, [90, 12, 87, 22, 53], ⟨18, true, (9621/62500)⟩⟩]
def state69 : List Endpoint := [⟨18, true, (9621/62500)⟩, ⟨14, true, (144797/1000000)⟩, ⟨358, false, (210201/500000)⟩, ⟨345, true, (98453/500000)⟩, ⟨357, true, (137439/1000000)⟩, ⟨489, true, (157541/1000000)⟩, ⟨148, true, (227757/1000000)⟩, ⟨248, true, (163249/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 87, [83, 14, 81, 41, 36], ⟨126, true, (132921/1000000)⟩⟩, ⟨.polynomial 80, [84, 65, 82, 16, 37], ⟨269, true, (37703/250000)⟩⟩, ⟨.polynomial 65, [84, 63, 45, 7, 55], ⟨479, true, (24831/250000)⟩⟩, ⟨.polynomial 66, [6, 90, 73, 13, 79, 31, 5], ⟨46, true, (4553/31250)⟩⟩, ⟨.polynomial 67, [74, 33, 13, 48, 80, 93, 51], ⟨78, true, (112223/500000)⟩⟩, ⟨.polynomial 68, [75, 91, 14, 88, 81, 86, 52], ⟨268, true, (23277/200000)⟩⟩, ⟨.polynomial 92, [7, 10, 74, 96, 37, 9, 48], ⟨47, true, (65431/500000)⟩⟩, ⟨.polynomial 69, [14, 79, 12, 93, 89, 45, 60], ⟨346, true, (66867/500000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (66867/500000)⟩, ⟨47, true, (65431/500000)⟩, ⟨268, true, (23277/200000)⟩, ⟨78, true, (112223/500000)⟩, ⟨46, true, (4553/31250)⟩, ⟨479, true, (24831/250000)⟩, ⟨269, true, (37703/250000)⟩, ⟨126, true, (132921/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 70, [15, 71, 13, 88, 86, 40, 63], ⟨578, true, (134743/1000000)⟩⟩, ⟨.polynomial 71, [79, 29, 18, 77, 85, 76, 56], ⟨178, true, (192891/1000000)⟩⟩, ⟨.polynomial 93, [36, 72, 91, 7, 93, 73, 46], ⟨279, true, (71029/500000)⟩⟩, ⟨.polynomial 26, [4, 100, 43], ⟨45, true, (87651/250000)⟩⟩, ⟨.polynomial 83, [98, 10, 84], ⟨239, true, (84203/250000)⟩⟩, ⟨.polynomial 88, [96, 12, 54], ⟨124, true, (436021/1000000)⟩⟩, ⟨.polynomial 31, [93, 8, 47], ⟨278, true, (14797/40000)⟩⟩, ⟨.polynomial 89, [7, 89, 56], ⟨134, true, (218417/500000)⟩⟩]
def state71 : List Endpoint := [⟨134, true, (218417/500000)⟩, ⟨278, true, (14797/40000)⟩, ⟨124, true, (436021/1000000)⟩, ⟨239, true, (84203/250000)⟩, ⟨45, true, (87651/250000)⟩, ⟨279, true, (71029/500000)⟩, ⟨178, true, (192891/1000000)⟩, ⟨578, true, (134743/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 84, [56, 13, 78], ⟨469, true, (70103/200000)⟩⟩, ⟨.polynomial 76, [7, 56, 78], ⟨189, true, (417893/1000000)⟩⟩, ⟨.polynomial 36, [30, 66], ⟨168, true, (141377/1000000)⟩⟩, ⟨.polynomial 94, [30], ⟨123, true, (273/2000)⟩⟩, ⟨.polynomial 38, [37], ⟨134, false, (343629/500000)⟩⟩, ⟨.polynomial 38, [5], ⟨145, false, (281583/500000)⟩⟩, ⟨.polynomial 39, [25], ⟨135, false, (401547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [83, 103, 112, 58, 68, 3, 0], ⟨137, false, (34583/62500)⟩⟩]
def state72 : List Endpoint := [⟨137, false, (34583/62500)⟩, ⟨135, false, (401547/500000)⟩, ⟨145, false, (281583/500000)⟩, ⟨134, false, (343629/500000)⟩, ⟨123, true, (273/2000)⟩, ⟨168, true, (141377/1000000)⟩, ⟨189, true, (417893/1000000)⟩, ⟨469, true, (70103/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [84, 104, 113, 59, 32, 31, 94], ⟨478, true, (119799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 19, 112, 62, 26, 11, 31], ⟨146, true, (26337/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 20, 113, 63, 19, 50, 1], ⟨467, true, (79163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 61, 55, 37, 115, 46, 93], ⟨169, true, (44769/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 66, 115, 38, 59, 48, 18], ⟨167, true, (31783/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 20, 24, 118, 117, 95, 11], ⟨179, true, (2063/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 13, 28, 113, 114, 106, 48], ⟨368, true, (125561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 28, 20, 55, 115, 107, 49], ⟨378, true, (213509/1000000)⟩⟩]
def state73 : List Endpoint := [⟨378, true, (213509/1000000)⟩, ⟨368, true, (125561/1000000)⟩, ⟨179, true, (2063/15625)⟩, ⟨167, true, (31783/200000)⟩, ⟨169, true, (44769/200000)⟩, ⟨467, true, (79163/500000)⟩, ⟨146, true, (26337/125000)⟩, ⟨478, true, (119799/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨378, true, (213509/1000000)⟩, ⟨368, true, (125561/1000000)⟩, ⟨179, true, (2063/15625)⟩, ⟨167, true, (31783/200000)⟩, ⟨169, true, (44769/200000)⟩, ⟨467, true, (79163/500000)⟩, ⟨146, true, (26337/125000)⟩, ⟨137, false, (34583/62500)⟩, ⟨135, false, (401547/500000)⟩, ⟨145, false, (281583/500000)⟩, ⟨134, false, (343629/500000)⟩, ⟨168, true, (141377/1000000)⟩, ⟨278, true, (14797/40000)⟩, ⟨239, true, (84203/250000)⟩, ⟨45, true, (87651/250000)⟩, ⟨279, true, (71029/500000)⟩, ⟨178, true, (192891/1000000)⟩, ⟨578, true, (134743/1000000)⟩, ⟨346, true, (66867/500000)⟩, ⟨47, true, (65431/500000)⟩, ⟨268, true, (23277/200000)⟩, ⟨46, true, (4553/31250)⟩, ⟨269, true, (37703/250000)⟩, ⟨126, true, (132921/1000000)⟩, ⟨18, true, (9621/62500)⟩, ⟨345, true, (98453/500000)⟩, ⟨357, true, (137439/1000000)⟩, ⟨489, true, (157541/1000000)⟩, ⟨148, true, (227757/1000000)⟩, ⟨248, true, (163249/1000000)⟩, ⟨48, true, (221587/1000000)⟩, ⟨689, true, (17327/50000)⟩, ⟨156, true, (43091/125000)⟩, ⟨145, true, (156371/500000)⟩, ⟨137, true, (43091/125000)⟩, ⟨245, true, (100161/250000)⟩, ⟨56, true, (362147/1000000)⟩, ⟨25, true, (417267/1000000)⟩, ⟨17, true, (26237/250000)⟩, ⟨457, true, (63371/500000)⟩, ⟨678, true, (8027/50000)⟩, ⟨356, true, (139709/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 36, 37, 38, 39, 40, 44, 46, 49, 52, 58, 60, 62, 63, 64, 65, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [43, 40, 20, 76, 88, 38, 24], ⟨16, true, (104273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [51, 32, 23, 21, 36, 68, 67], ⟨456, true, (214953/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [52, 60, 17, 14, 81, 29], ⟨479, true, (9943/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 9, 74, 21, 51, 30, 48], ⟨689, false, (558897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 36, 75, 45, 93, 41, 92], ⟨26, true, (2611/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 37, 76, 46, 92, 47], ⟨36, true, (3983/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 38, 77, 47, 50, 15], ⟨456, false, (193781/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 71, 41, 33, 96, 44, 95], ⟨27, true, (232191/1000000)⟩⟩]
def state74 : List Endpoint := [⟨27, true, (232191/1000000)⟩, ⟨456, false, (193781/500000)⟩, ⟨36, true, (3983/40000)⟩, ⟨26, true, (2611/20000)⟩, ⟨689, false, (558897/1000000)⟩, ⟨479, true, (9943/100000)⟩, ⟨456, true, (214953/1000000)⟩, ⟨16, true, (104273/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [15, 11, 78, 79, 80, 34], ⟨356, true, (139743/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 13, 78, 80, 82, 37, 36], ⟨468, true, (120357/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 12, 7, 75, 0, 21, 41], ⟨678, true, (5019/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 27, 28, 75, 47, 10, 95], ⟨67, true, (35283/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [8, 70, 71, 1, 11, 36, 97], ⟨17, true, (21003/200000)⟩⟩, ⟨.polynomial 42, [5, 99, 90], ⟨25, true, (418191/1000000)⟩⟩, ⟨.polynomial 90, [8, 35, 32], ⟨34, true, (75801/200000)⟩⟩, ⟨.polynomial 43, [9, 3, 85], ⟨37, true, (36899/100000)⟩⟩]
def state75 : List Endpoint := [⟨37, true, (36899/100000)⟩, ⟨34, true, (75801/200000)⟩, ⟨25, true, (418191/1000000)⟩, ⟨17, true, (21003/200000)⟩, ⟨67, true, (35283/200000)⟩, ⟨678, true, (5019/31250)⟩, ⟨468, true, (120357/1000000)⟩, ⟨356, true, (139743/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 45, [102, 4, 78], ⟨56, true, (72483/200000)⟩⟩, ⟨.polynomial 46, [100, 95, 8], ⟨235, true, (325743/1000000)⟩⟩, ⟨.polynomial 48, [98, 96, 16], ⟨245, true, (400953/1000000)⟩⟩, ⟨.polynomial 91, [99, 42, 25], ⟨124, true, (436617/1000000)⟩⟩, ⟨.polynomial 49, [100, 96, 25], ⟨247, true, (172163/500000)⟩⟩, ⟨.polynomial 85, [44, 41, 32], ⟨128, true, (390683/1000000)⟩⟩, ⟨.polynomial 86, [40, 93, 28], ⟨134, true, (43743/100000)⟩⟩, ⟨.polynomial 0, [97, 91, 20], ⟨349, true, (106369/250000)⟩⟩]
def state76 : List Endpoint := [⟨349, true, (106369/250000)⟩, ⟨134, true, (43743/100000)⟩, ⟨128, true, (390683/1000000)⟩, ⟨247, true, (172163/500000)⟩, ⟨124, true, (436617/1000000)⟩, ⟨245, true, (400953/1000000)⟩, ⟨235, true, (325743/1000000)⟩, ⟨56, true, (72483/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 51, [95, 94, 27], ⟨137, true, (68983/200000)⟩⟩, ⟨.polynomial 52, [96, 26, 36], ⟨138, true, (179969/500000)⟩⟩, ⟨.polynomial 53, [97, 95, 30], ⟨139, true, (81969/200000)⟩⟩, ⟨.polynomial 54, [27, 95, 85], ⟨389, true, (399509/1000000)⟩⟩, ⟨.polynomial 56, [93, 25, 30], ⟨149, true, (162231/500000)⟩⟩, ⟨.polynomial 77, [34, 26, 88], ⟨469, true, (87689/250000)⟩⟩, ⟨.polynomial 57, [94, 92, 33], ⟨156, true, (68983/200000)⟩⟩, ⟨.polynomial 78, [47, 33, 89], ⟨189, true, (417923/1000000)⟩⟩]
def state77 : List Endpoint := [⟨189, true, (417923/1000000)⟩, ⟨156, true, (68983/200000)⟩, ⟨469, true, (87689/250000)⟩, ⟨149, true, (162231/500000)⟩, ⟨389, true, (399509/1000000)⟩, ⟨139, true, (81969/200000)⟩, ⟨138, true, (179969/500000)⟩, ⟨137, true, (68983/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨189, true, (417923/1000000)⟩, ⟨156, true, (68983/200000)⟩, ⟨469, true, (87689/250000)⟩, ⟨149, true, (162231/500000)⟩, ⟨389, true, (399509/1000000)⟩, ⟨139, true, (81969/200000)⟩, ⟨138, true, (179969/500000)⟩, ⟨137, true, (68983/200000)⟩, ⟨349, true, (106369/250000)⟩, ⟨134, true, (43743/100000)⟩, ⟨128, true, (390683/1000000)⟩, ⟨247, true, (172163/500000)⟩, ⟨124, true, (436617/1000000)⟩, ⟨245, true, (400953/1000000)⟩, ⟨235, true, (325743/1000000)⟩, ⟨56, true, (72483/200000)⟩, ⟨37, true, (36899/100000)⟩, ⟨34, true, (75801/200000)⟩, ⟨25, true, (418191/1000000)⟩, ⟨17, true, (21003/200000)⟩, ⟨678, true, (5019/31250)⟩, ⟨356, true, (139743/1000000)⟩, ⟨27, true, (232191/1000000)⟩, ⟨456, false, (193781/500000)⟩, ⟨26, true, (2611/20000)⟩, ⟨368, true, (125561/1000000)⟩, ⟨179, true, (2063/15625)⟩, ⟨467, true, (79163/500000)⟩, ⟨146, true, (26337/125000)⟩, ⟨135, false, (401547/500000)⟩, ⟨134, false, (343629/500000)⟩, ⟨239, true, (84203/250000)⟩, ⟨45, true, (87651/250000)⟩, ⟨279, true, (71029/500000)⟩, ⟨47, true, (65431/500000)⟩, ⟨345, true, (98453/500000)⟩, ⟨248, true, (163249/1000000)⟩, ⟨48, true, (221587/1000000)⟩, ⟨145, true, (156371/500000)⟩, ⟨457, true, (63371/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨38, false, (6329857277811/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 33, 34, 37, 38, 40, 42, 45, 46, 47, 51, 57, 61, 62, 65, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 58, [20, 57, 56], ⟨689, true, (21663/62500)⟩⟩, ⟨.polynomial 95, [33, 83, 38, 16, 52], ⟨46, true, (18233/125000)⟩⟩, ⟨.polynomial 59, [81, 79, 33, 38, 50], ⟨234, true, (68363/500000)⟩⟩, ⟨.polynomial 60, [88, 72, 43, 24, 32], ⟨36, true, (4979/50000)⟩⟩, ⟨.polynomial 61, [39, 10, 75, 74, 34], ⟨358, true, (98519/500000)⟩⟩, ⟨.polynomial 62, [22, 70, 37, 76, 47], ⟨48, true, (221743/1000000)⟩⟩, ⟨.polynomial 63, [3, 71, 19, 77, 48], ⟨248, true, (40853/250000)⟩⟩, ⟨.polynomial 7, [16, 72, 78, 45, 49], ⟨148, true, (227993/1000000)⟩⟩]
def state78 : List Endpoint := [⟨148, true, (227993/1000000)⟩, ⟨248, true, (40853/250000)⟩, ⟨48, true, (221743/1000000)⟩, ⟨358, true, (98519/500000)⟩, ⟨36, true, (4979/50000)⟩, ⟨234, true, (68363/500000)⟩, ⟨46, true, (18233/125000)⟩, ⟨689, true, (21663/62500)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 64, [79, 72, 16, 73, 50], ⟨489, true, (19697/125000)⟩⟩, ⟨.polynomial 8, [94, 84, 93, 23, 64], ⟨357, true, (137443/1000000)⟩⟩, ⟨.polynomial 9, [80, 75, 5, 48, 54], ⟨345, true, (196951/1000000)⟩⟩, ⟨.polynomial 10, [97, 14, 94, 23, 60], ⟨14, true, (18133/125000)⟩⟩, ⟨.polynomial 79, [98, 12, 95, 22, 61], ⟨18, true, (77061/500000)⟩⟩, ⟨.polynomial 87, [91, 14, 89, 41, 36], ⟨126, true, (5333/40000)⟩⟩, ⟨.polynomial 80, [92, 73, 90, 16, 37], ⟨269, true, (151117/1000000)⟩⟩, ⟨.polynomial 65, [92, 71, 48, 6, 63], ⟨479, true, (24859/250000)⟩⟩]
def state79 : List Endpoint := [⟨479, true, (24859/250000)⟩, ⟨269, true, (151117/1000000)⟩, ⟨126, true, (5333/40000)⟩, ⟨18, true, (77061/500000)⟩, ⟨14, true, (18133/125000)⟩, ⟨345, true, (196951/1000000)⟩, ⟨357, true, (137443/1000000)⟩, ⟨489, true, (19697/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 67, [81, 32, 11, 50, 87, 100, 58], ⟨78, true, (7021/31250)⟩⟩, ⟨.polynomial 68, [82, 98, 12, 95, 88, 93, 59], ⟨268, true, (116413/1000000)⟩⟩, ⟨.polynomial 92, [6, 8, 81, 103, 37, 7, 47], ⟨47, true, (130947/1000000)⟩⟩, ⟨.polynomial 69, [12, 86, 10, 100, 96, 44, 67], ⟨346, true, (133827/1000000)⟩⟩, ⟨.polynomial 70, [13, 78, 11, 95, 93, 59, 70], ⟨578, true, (33691/250000)⟩⟩, ⟨.polynomial 71, [86, 28, 16, 84, 92, 83, 63], ⟨178, true, (7719/40000)⟩⟩, ⟨.polynomial 93, [35, 79, 98, 6, 100, 80, 45], ⟨279, true, (14239/100000)⟩⟩, ⟨.polynomial 26, [4, 107, 62], ⟨45, true, (350689/1000000)⟩⟩]
def state80 : List Endpoint := [⟨45, true, (350689/1000000)⟩, ⟨279, true, (14239/100000)⟩, ⟨178, true, (7719/40000)⟩, ⟨578, true, (33691/250000)⟩, ⟨346, true, (133827/1000000)⟩, ⟨47, true, (130947/1000000)⟩, ⟨268, true, (116413/1000000)⟩, ⟨78, true, (7021/31250)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 83, [105, 9, 91], ⟨239, true, (337117/1000000)⟩⟩, ⟨.polynomial 88, [103, 11, 53], ⟨124, true, (437021/1000000)⟩⟩, ⟨.polynomial 31, [100, 8, 46], ⟨278, true, (370021/1000000)⟩⟩, ⟨.polynomial 89, [7, 96, 55], ⟨134, true, (437523/1000000)⟩⟩, ⟨.polynomial 84, [55, 12, 85], ⟨469, true, (175381/500000)⟩⟩, ⟨.polynomial 76, [7, 55, 85], ⟨189, true, (418007/1000000)⟩⟩, ⟨.polynomial 36, [29, 73], ⟨168, true, (28281/200000)⟩⟩, ⟨.polynomial 94, [28], ⟨123, true, (68363/500000)⟩⟩]
def state81 : List Endpoint := [⟨123, true, (68363/500000)⟩, ⟨168, true, (28281/200000)⟩, ⟨189, true, (418007/1000000)⟩, ⟨469, true, (175381/500000)⟩, ⟨134, true, (437523/1000000)⟩, ⟨278, true, (370021/1000000)⟩, ⟨124, true, (437021/1000000)⟩, ⟨239, true, (337117/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 38, [4], ⟨145, false, (562477/1000000)⟩⟩, ⟨.polynomial 39, [22], ⟨135, false, (803049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [89, 109, 118, 56, 74, 2, 0], ⟨137, false, (34579/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 110, 119, 57, 29, 28, 100], ⟨478, true, (59921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 18, 118, 60, 24, 10, 28], ⟨146, true, (6597/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 19, 119, 61, 18, 48, 1], ⟨467, true, (158393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 59, 53, 34, 121, 43, 99], ⟨169, true, (112177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [91, 64, 121, 35, 58, 46, 17], ⟨167, true, (159007/1000000)⟩⟩]
def state82 : List Endpoint := [⟨167, true, (159007/1000000)⟩, ⟨169, true, (112177/500000)⟩, ⟨467, true, (158393/1000000)⟩, ⟨146, true, (6597/31250)⟩, ⟨478, true, (59921/500000)⟩, ⟨137, false, (34579/62500)⟩, ⟨135, false, (803049/1000000)⟩, ⟨145, false, (562477/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨167, true, (159007/1000000)⟩, ⟨169, true, (112177/500000)⟩, ⟨467, true, (158393/1000000)⟩, ⟨146, true, (6597/31250)⟩, ⟨137, false, (34579/62500)⟩, ⟨135, false, (803049/1000000)⟩, ⟨145, false, (562477/1000000)⟩, ⟨168, true, (28281/200000)⟩, ⟨189, true, (418007/1000000)⟩, ⟨469, true, (175381/500000)⟩, ⟨278, true, (370021/1000000)⟩, ⟨239, true, (337117/1000000)⟩, ⟨45, true, (350689/1000000)⟩, ⟨279, true, (14239/100000)⟩, ⟨178, true, (7719/40000)⟩, ⟨578, true, (33691/250000)⟩, ⟨346, true, (133827/1000000)⟩, ⟨47, true, (130947/1000000)⟩, ⟨268, true, (116413/1000000)⟩, ⟨78, true, (7021/31250)⟩, ⟨269, true, (151117/1000000)⟩, ⟨126, true, (5333/40000)⟩, ⟨18, true, (77061/500000)⟩, ⟨345, true, (196951/1000000)⟩, ⟨357, true, (137443/1000000)⟩, ⟨489, true, (19697/125000)⟩, ⟨148, true, (227993/1000000)⟩, ⟨248, true, (40853/250000)⟩, ⟨46, true, (18233/125000)⟩, ⟨689, true, (21663/62500)⟩, ⟨156, true, (68983/200000)⟩, ⟨389, true, (399509/1000000)⟩, ⟨245, true, (400953/1000000)⟩, ⟨56, true, (72483/200000)⟩, ⟨25, true, (418191/1000000)⟩, ⟨17, true, (21003/200000)⟩, ⟨678, true, (5019/31250)⟩, ⟨356, true, (139743/1000000)⟩, ⟨134, false, (343629/500000)⟩, ⟨145, true, (156371/500000)⟩, ⟨457, true, (63371/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 38, 39, 41, 44, 53, 55, 58, 59, 60, 61, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [52, 15, 19, 83, 82, 60, 8], ⟨179, true, (66023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 10, 21, 78, 79, 71, 32], ⟨368, true, (125607/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [44, 38, 20, 75, 87, 37, 24], ⟨16, true, (52157/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 32, 23, 21, 35, 67, 66], ⟨456, true, (215099/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [53, 59, 17, 14, 80, 29], ⟨479, true, (12437/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [43, 8, 73, 21, 52, 30, 49], ⟨689, false, (558881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 36, 74, 43, 92, 40, 91], ⟨26, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 37, 75, 44, 91, 48], ⟨36, true, (49793/500000)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (49793/500000)⟩, ⟨26, true, (130659/1000000)⟩, ⟨689, false, (558881/1000000)⟩, ⟨479, true, (12437/125000)⟩, ⟨456, true, (215099/1000000)⟩, ⟨16, true, (52157/500000)⟩, ⟨368, true, (125607/1000000)⟩, ⟨179, true, (66023/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 38, 76, 45, 51, 14], ⟨456, false, (387179/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 9, 76, 77, 78, 33], ⟨356, true, (1747/12500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 11, 76, 78, 80, 36, 35], ⟨468, true, (60197/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 10, 6, 73, 0, 18, 40], ⟨678, true, (160651/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 26, 27, 73, 45, 9, 93], ⟨67, true, (8827/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 68, 69, 1, 10, 35, 95], ⟨17, true, (105053/1000000)⟩⟩, ⟨.polynomial 90, [6, 42, 30], ⟨34, true, (379277/1000000)⟩⟩, ⟨.polynomial 43, [7, 2, 82], ⟨37, true, (184563/500000)⟩⟩]
def state84 : List Endpoint := [⟨37, true, (184563/500000)⟩, ⟨34, true, (379277/1000000)⟩, ⟨17, true, (105053/1000000)⟩, ⟨67, true, (8827/50000)⟩, ⟨678, true, (160651/1000000)⟩, ⟨468, true, (60197/500000)⟩, ⟨356, true, (1747/12500)⟩, ⟨456, false, (387179/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 45, [99, 3, 75], ⟨56, true, (18127/50000)⟩⟩, ⟨.polynomial 46, [97, 92, 7], ⟨235, true, (1018/3125)⟩⟩, ⟨.polynomial 48, [95, 93, 14], ⟨245, true, (401099/1000000)⟩⟩, ⟨.polynomial 91, [96, 40, 22], ⟨124, true, (437429/1000000)⟩⟩, ⟨.polynomial 85, [41, 38, 27], ⟨128, true, (391143/1000000)⟩⟩, ⟨.polynomial 86, [37, 89, 24], ⟨134, true, (437931/1000000)⟩⟩, ⟨.polynomial 0, [93, 87, 17], ⟨349, true, (212771/500000)⟩⟩, ⟨.polynomial 51, [91, 90, 23], ⟨137, true, (345007/1000000)⟩⟩]
def state85 : List Endpoint := [⟨137, true, (345007/1000000)⟩, ⟨349, true, (212771/500000)⟩, ⟨134, true, (437931/1000000)⟩, ⟨128, true, (391143/1000000)⟩, ⟨124, true, (437429/1000000)⟩, ⟨245, true, (401099/1000000)⟩, ⟨235, true, (1018/3125)⟩, ⟨56, true, (18127/50000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨137, true, (345007/1000000)⟩, ⟨349, true, (212771/500000)⟩, ⟨134, true, (437931/1000000)⟩, ⟨128, true, (391143/1000000)⟩, ⟨124, true, (437429/1000000)⟩, ⟨245, true, (401099/1000000)⟩, ⟨235, true, (1018/3125)⟩, ⟨56, true, (18127/50000)⟩, ⟨37, true, (184563/500000)⟩, ⟨34, true, (379277/1000000)⟩, ⟨17, true, (105053/1000000)⟩, ⟨678, true, (160651/1000000)⟩, ⟨356, true, (1747/12500)⟩, ⟨456, false, (387179/1000000)⟩, ⟨26, true, (130659/1000000)⟩, ⟨479, true, (12437/125000)⟩, ⟨368, true, (125607/1000000)⟩, ⟨179, true, (66023/500000)⟩, ⟨167, true, (159007/1000000)⟩, ⟨169, true, (112177/500000)⟩, ⟨467, true, (158393/1000000)⟩, ⟨146, true, (6597/31250)⟩, ⟨135, false, (803049/1000000)⟩, ⟨168, true, (28281/200000)⟩, ⟨239, true, (337117/1000000)⟩, ⟨45, true, (350689/1000000)⟩, ⟨279, true, (14239/100000)⟩, ⟨178, true, (7719/40000)⟩, ⟨47, true, (130947/1000000)⟩, ⟨345, true, (196951/1000000)⟩, ⟨248, true, (40853/250000)⟩, ⟨134, false, (343629/500000)⟩, ⟨145, true, (156371/500000)⟩, ⟨457, true, (63371/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨158, false, (7046439311389/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 19, 22, 23, 24, 25, 26, 27, 29, 31, 35, 36, 37, 38, 41, 47, 51, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 52, [61, 16, 23], ⟨138, true, (90003/250000)⟩⟩, ⟨.polynomial 53, [62, 60, 20], ⟨139, true, (205177/500000)⟩⟩, ⟨.polynomial 56, [57, 17, 19], ⟨149, true, (162271/500000)⟩⟩, ⟨.polynomial 77, [23, 18, 52], ⟨469, true, (350889/1000000)⟩⟩, ⟨.polynomial 57, [58, 56, 22], ⟨156, true, (345007/1000000)⟩⟩, ⟨.polynomial 78, [32, 22, 53], ⟨189, true, (418021/1000000)⟩⟩, ⟨.polynomial 58, [17, 55, 54], ⟨689, true, (346651/1000000)⟩⟩, ⟨.polynomial 59, [77, 75, 31, 37, 49], ⟨234, true, (68423/500000)⟩⟩]
def state86 : List Endpoint := [⟨234, true, (68423/500000)⟩, ⟨689, true, (346651/1000000)⟩, ⟨189, true, (418021/1000000)⟩, ⟨156, true, (345007/1000000)⟩, ⟨469, true, (350889/1000000)⟩, ⟨149, true, (162271/500000)⟩, ⟨139, true, (205177/500000)⟩, ⟨138, true, (90003/250000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 60, [84, 69, 42, 20, 30], ⟨36, true, (24897/250000)⟩⟩, ⟨.polynomial 61, [38, 8, 72, 71, 40], ⟨358, true, (98541/500000)⟩⟩, ⟨.polynomial 62, [19, 67, 35, 73, 46], ⟨48, true, (55463/250000)⟩⟩, ⟨.polynomial 63, [3, 68, 16, 74, 47], ⟨248, true, (163493/1000000)⟩⟩, ⟨.polynomial 7, [14, 69, 75, 44, 48], ⟨148, true, (45629/200000)⟩⟩, ⟨.polynomial 64, [76, 69, 14, 70, 49], ⟨489, true, (39399/250000)⟩⟩, ⟨.polynomial 9, [76, 71, 4, 46, 52], ⟨345, true, (49243/250000)⟩⟩, ⟨.polynomial 10, [92, 12, 89, 19, 58], ⟨14, true, (72617/500000)⟩⟩]
def state87 : List Endpoint := [⟨14, true, (72617/500000)⟩, ⟨345, true, (49243/250000)⟩, ⟨489, true, (39399/250000)⟩, ⟨148, true, (45629/200000)⟩, ⟨248, true, (163493/1000000)⟩, ⟨48, true, (55463/250000)⟩, ⟨358, true, (98541/500000)⟩, ⟨36, true, (24897/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 79, [93, 10, 90, 19, 59], ⟨18, true, (154229/1000000)⟩⟩, ⟨.polynomial 87, [86, 12, 84, 38, 30], ⟨126, true, (133577/1000000)⟩⟩, ⟨.polynomial 80, [87, 69, 85, 14, 31], ⟨269, true, (75649/500000)⟩⟩, ⟨.polynomial 65, [87, 67, 45, 5, 61], ⟨479, true, (99499/1000000)⟩⟩, ⟨.polynomial 67, [77, 28, 10, 48, 83, 95, 56], ⟨78, true, (224787/1000000)⟩⟩, ⟨.polynomial 68, [78, 93, 11, 90, 84, 88, 57], ⟨268, true, (58213/500000)⟩⟩, ⟨.polynomial 69, [10, 81, 8, 94, 90, 38, 64], ⟨346, true, (66937/500000)⟩⟩, ⟨.polynomial 70, [11, 73, 9, 89, 87, 56, 67], ⟨578, true, (5391/40000)⟩⟩]
def state88 : List Endpoint := [⟨578, true, (5391/40000)⟩, ⟨346, true, (66937/500000)⟩, ⟨268, true, (58213/500000)⟩, ⟨78, true, (224787/1000000)⟩, ⟨479, true, (99499/1000000)⟩, ⟨269, true, (75649/500000)⟩, ⟨126, true, (133577/1000000)⟩, ⟨18, true, (154229/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨578, true, (5391/40000)⟩, ⟨346, true, (66937/500000)⟩, ⟨268, true, (58213/500000)⟩, ⟨78, true, (224787/1000000)⟩, ⟨479, true, (99499/1000000)⟩, ⟨269, true, (75649/500000)⟩, ⟨126, true, (133577/1000000)⟩, ⟨18, true, (154229/1000000)⟩, ⟨14, true, (72617/500000)⟩, ⟨345, true, (49243/250000)⟩, ⟨489, true, (39399/250000)⟩, ⟨148, true, (45629/200000)⟩, ⟨48, true, (55463/250000)⟩, ⟨358, true, (98541/500000)⟩, ⟨36, true, (24897/250000)⟩, ⟨689, true, (346651/1000000)⟩, ⟨156, true, (345007/1000000)⟩, ⟨139, true, (205177/500000)⟩, ⟨137, true, (345007/1000000)⟩, ⟨245, true, (401099/1000000)⟩, ⟨235, true, (1018/3125)⟩, ⟨56, true, (18127/50000)⟩, ⟨17, true, (105053/1000000)⟩, ⟨678, true, (160651/1000000)⟩, ⟨356, true, (1747/12500)⟩, ⟨456, false, (387179/1000000)⟩, ⟨26, true, (130659/1000000)⟩, ⟨179, true, (66023/500000)⟩, ⟨146, true, (6597/31250)⟩, ⟨134, false, (343629/500000)⟩, ⟨145, true, (156371/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨278, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (6662132168377/11000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨58, false, (1064374914259/1375000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (1581452667939/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 22, 24, 29, 30, 31, 34, 35, 36, 37, 38, 41, 45, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 71, [48, 18, 13, 47, 53, 46, 33], ⟨178, true, (193017/1000000)⟩⟩, ⟨.polynomial 93, [20, 44, 58, 5, 60, 45, 26], ⟨279, true, (142581/1000000)⟩⟩, ⟨.polynomial 73, [28, 64, 4], ⟨28, true, (68017/200000)⟩⟩, ⟨.polynomial 83, [64, 8, 53], ⟨239, true, (168649/500000)⟩⟩, ⟨.polynomial 88, [63, 10, 32], ⟨124, true, (437681/1000000)⟩⟩, ⟨.polynomial 31, [60, 7, 28], ⟨278, true, (370077/1000000)⟩⟩, ⟨.polynomial 96, [53, 10, 33], ⟨149, true, (64909/200000)⟩⟩, ⟨.polynomial 76, [6, 34, 49], ⟨189, true, (418063/1000000)⟩⟩]
def state89 : List Endpoint := [⟨189, true, (418063/1000000)⟩, ⟨149, true, (64909/200000)⟩, ⟨278, true, (370077/1000000)⟩, ⟨124, true, (437681/1000000)⟩, ⟨239, true, (168649/500000)⟩, ⟨28, true, (68017/200000)⟩, ⟨279, true, (142581/1000000)⟩, ⟨178, true, (193017/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 36, [23, 42], ⟨168, true, (70711/500000)⟩⟩, ⟨.polynomial 39, [18], ⟨135, false, (200757/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [51, 12, 72, 36, 18, 5, 21], ⟨146, true, (42273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 35, 32, 25, 74, 28, 56], ⟨169, true, (22461/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [51, 12, 15, 76, 75, 57, 4], ⟨179, true, (132053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [45, 36, 15, 68, 79, 35, 20], ⟨16, true, (104337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [52, 56, 12, 8, 72, 24], ⟨479, true, (99533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [44, 4, 67, 16, 51, 25, 49], ⟨689, false, (69859/125000)⟩⟩]
def state90 : List Endpoint := [⟨689, false, (69859/125000)⟩, ⟨479, true, (99533/1000000)⟩, ⟨16, true, (104337/1000000)⟩, ⟨179, true, (132053/1000000)⟩, ⟨169, true, (22461/100000)⟩, ⟨146, true, (42273/200000)⟩, ⟨135, false, (200757/250000)⟩, ⟨168, true, (70711/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨689, false, (69859/125000)⟩, ⟨479, true, (99533/1000000)⟩, ⟨16, true, (104337/1000000)⟩, ⟨179, true, (132053/1000000)⟩, ⟨169, true, (22461/100000)⟩, ⟨135, false, (200757/250000)⟩, ⟨168, true, (70711/500000)⟩, ⟨189, true, (418063/1000000)⟩, ⟨149, true, (64909/200000)⟩, ⟨239, true, (168649/500000)⟩, ⟨28, true, (68017/200000)⟩, ⟨279, true, (142581/1000000)⟩, ⟨178, true, (193017/1000000)⟩, ⟨269, true, (75649/500000)⟩, ⟨18, true, (154229/1000000)⟩, ⟨489, true, (39399/250000)⟩, ⟨148, true, (45629/200000)⟩, ⟨48, true, (55463/250000)⟩, ⟨689, true, (346651/1000000)⟩, ⟨156, true, (345007/1000000)⟩, ⟨137, true, (345007/1000000)⟩, ⟨235, true, (1018/3125)⟩, ⟨56, true, (18127/50000)⟩, ⟨356, true, (1747/12500)⟩, ⟨145, true, (156371/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 15, 21, 23, 26, 27, 28, 31, 32, 34, 36, 37, 40, 46, 47, 49, 51, 53, 58, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [5, 19, 36, 23, 47, 25], ⟨36, true, (99591/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [29, 5, 35, 37, 38, 17, 16], ⟨468, true, (60209/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [29, 5, 3, 34, 0, 8, 20], ⟨678, true, (80339/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [3, 32, 33, 0, 5, 17, 48], ⟨17, true, (4203/40000)⟩⟩]
def state91 : List Endpoint := [⟨17, true, (4203/40000)⟩, ⟨678, true, (80339/500000)⟩, ⟨468, true, (60209/500000)⟩, ⟨36, true, (99591/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-55463/250000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-168649/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-418063/1000000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((343629/500000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-4203/40000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-345007/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-75649/500000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-142581/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-18127/50000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,7,9,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[2, 9]), ((-449/1000),[])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-68017/200000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]), (-1,[1]), ((-1018/3125),[])]
def factor35 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-64909/200000),[])]
def factor36 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-99591/1000000),[])]
namespace CoordinateRelation41
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation41
def factor41 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
def factor43 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor44 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-193017/1000000),[])]
def factor45 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (2,3,5,9) [6, 7] false
end CoordinateRelation46
def factor46 : Polynomial := [(1,[2]), (1,[4, 13]), (-1,[1, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation47
def rel : Relation := Relation.quad (2,3,7,9) [6] false
end CoordinateRelation47
def factor47 : Polynomial := [(1,[2, 9]), (1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation48
def rel : Relation := Relation.quad (2,6,5,9) [7] false
end CoordinateRelation48
def factor48 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (1,[4, 13]), (-1,[1, 13]), (-1,[12]), ((-449/1000),[])]
namespace CoordinateRelation49
def rel : Relation := Relation.quad (3,5,9,6) [7] false
end CoordinateRelation49
def factor49 : Polynomial := [(1,[4, 13]), (-1,[12]), (1,[2]), (-1,[6, 13]), (1,[7, 12]), (-1,[2, 7]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (55463/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((55463/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (168649/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((168649/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (418063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((418063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (156371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((156371/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (4203/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((4203/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (345007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((345007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (75649/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((75649/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (142581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((142581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (18127/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((18127/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (68017/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((68017/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (1018/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((1018/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (64909/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((64909/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (99591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((99591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation41.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (193017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((193017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation47.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation47.rel.index facts true).getD [] = (CoordinateRelation47.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation47.rel.terms) hs (by decide +kernel) hr
    unfold factor47
    norm_num [CoordinateRelation47.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,6,5,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation48.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation48.rel.index facts true).getD [] = (CoordinateRelation48.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.rel.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,5,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation49.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation49.rel.index facts true).getD [] = (CoordinateRelation49.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation49.rel.terms) hs (by decide +kernel) hr
    unfold factor49
    norm_num [CoordinateRelation49.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((380091/1000000),(97677/250000)), ((77391/250000),(3427/10000)), ((336451/500000),(718699/1000000)), ((12429/20000),(680513/1000000)), ((328757/500000),(70291/100000)), ((83737/125000),(680513/1000000)), ((486781/1000000),(268301/500000)), ((6181/20000),(362463/1000000)), ((47461/100000),(198269/400000)), ((705973/1000000),(90443/125000)), ((189109/200000),1), ((240561/687500),(40897/100000)), ((77391/250000),(64181/200000)), ((236343/250000),1)]

def box0 : Box := [((62133/500000),(574467/1000000)), ((125803/1000000),(536899/1000000)), ((463101/1000000),(204729/250000)), ((571163/1000000),(863479/1000000)), ((600211/1000000),(874197/1000000)), ((425483/1000000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((819803/1000000),1), ((240561/687500),(31657/55000)), ((125803/1000000),(411921/1000000)), ((793871/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62133/500000)⟩, ⟨1,3,true,(571163/1000000)⟩, ⟨2,1,false,(536899/1000000)⟩, ⟨2,2,true,(463101/1000000)⟩, ⟨3,10,true,(819803/1000000)⟩, ⟨3,13,true,(793871/1000000)⟩, ⟨4,2,false,(204729/250000)⟩, ⟨5,4,true,(600211/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62133/500000),(532479/1000000)), ((125803/1000000),(491117/1000000)), ((463101/1000000),(204729/250000)), ((571163/1000000),(430811/500000)), ((600211/1000000),(874197/1000000)), ((425483/1000000),(744463/1000000)), ((269787/1000000),(88721/125000)), ((134177/1000000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((147311/250000),(200137/250000)), ((819803/1000000),1), ((240561/687500),(31657/55000)), ((125803/1000000),(411921/1000000)), ((406207/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(744463/1000000)⟩, ⟨6,13,true,(406207/500000)⟩, ⟨7,3,false,(430811/500000)⟩, ⟨8,7,true,(134177/1000000)⟩, ⟨9,1,false,(491117/1000000)⟩, ⟨10,0,false,(532479/1000000)⟩, ⟨11,9,true,(147311/250000)⟩, ⟨12,9,false,(200137/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62133/500000),(532479/1000000)), ((125803/1000000),(491117/1000000)), ((463101/1000000),(204729/250000)), ((571163/1000000),(430811/500000)), ((600211/1000000),(874197/1000000)), ((425483/1000000),(744463/1000000)), ((282457/1000000),(81071/125000)), ((134177/1000000),(93307/200000)), ((271797/1000000),(198269/400000)), ((147311/250000),(763627/1000000)), ((819803/1000000),1), ((240561/687500),(31657/55000)), ((125803/1000000),(411921/1000000)), ((406207/500000),1)]
def cutGroup2 : List Cut := [⟨13,6,false,(81071/125000)⟩, ⟨14,8,true,(132721/500000)⟩, ⟨15,6,true,(277101/1000000)⟩, ⟨16,8,true,(8387/31250)⟩, ⟨17,7,false,(93307/200000)⟩, ⟨18,8,true,(271797/1000000)⟩, ⟨18,9,false,(763627/1000000)⟩, ⟨19,6,true,(282457/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134177/1000000),(532479/1000000)), ((125803/1000000),(491117/1000000)), ((600211/1000000),(764293/1000000)), ((582529/1000000),(744463/1000000)), ((600211/1000000),(204729/250000)), ((571163/1000000),(744463/1000000)), ((282457/1000000),(81071/125000)), ((134177/1000000),(93307/200000)), ((271797/1000000),(198269/400000)), ((147311/250000),(763627/1000000)), ((819803/1000000),1), ((240561/687500),(31657/55000)), ((125803/1000000),(11999/31250)), ((406207/500000),1)]
def cutGroup3 : List Cut := [⟨20,12,false,(11999/31250)⟩, ⟨21,3,false,(744463/1000000)⟩, ⟨21,5,true,(571163/1000000)⟩, ⟨22,2,true,(600211/1000000)⟩, ⟨22,4,false,(204729/250000)⟩, ⟨23,0,true,(134177/1000000)⟩, ⟨24,2,false,(764293/1000000)⟩, ⟨24,3,true,(582529/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((9499/62500),(31391/62500)), ((152387/1000000),(491117/1000000)), ((600211/1000000),(764293/1000000)), ((582529/1000000),(744463/1000000)), ((600211/1000000),(764293/1000000)), ((582529/1000000),(744463/1000000)), ((282457/1000000),(81071/125000)), ((134177/1000000),(93307/200000)), ((33123/100000),(198269/400000)), ((147311/250000),(763627/1000000)), ((819803/1000000),1), ((240561/687500),(511841/1000000)), ((152387/1000000),(11999/31250)), ((406207/500000),1)]
def cutGroup4 : List Cut := [⟨24,11,false,(511841/1000000)⟩, ⟨25,4,false,(764293/1000000)⟩, ⟨26,0,false,(31391/62500)⟩, ⟨26,12,true,(152387/1000000)⟩, ⟨27,1,true,(152387/1000000)⟩, ⟨28,8,true,(33123/100000)⟩, ⟨29,5,true,(582529/1000000)⟩, ⟨0,0,true,(9499/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6973/40000),(31391/62500)), ((81559/500000),(85399/200000)), ((623069/1000000),(764293/1000000)), ((582529/1000000),(744463/1000000)), ((600211/1000000),(764293/1000000)), ((582529/1000000),(744463/1000000)), ((282457/1000000),(81071/125000)), ((134177/1000000),(93307/200000)), ((33123/100000),(198269/400000)), ((147311/250000),(763627/1000000)), ((428559/500000),1), ((240561/687500),(511841/1000000)), ((81559/500000),(11999/31250)), ((207317/250000),1)]
def cutGroup5 : List Cut := [⟨30,0,true,(6973/40000)⟩, ⟨31,1,true,(81559/500000)⟩, ⟨32,2,true,(623069/1000000)⟩, ⟨33,12,true,(81559/500000)⟩, ⟨34,1,false,(438533/1000000)⟩, ⟨2,1,false,(85399/200000)⟩, ⟨3,10,true,(428559/500000)⟩, ⟨3,13,true,(207317/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6973/40000),(31391/62500)), ((81559/500000),(85399/200000)), ((623069/1000000),(764293/1000000)), ((149159/250000),(744463/1000000)), ((646477/1000000),(764293/1000000)), ((582529/1000000),(724583/1000000)), ((282457/1000000),(81071/125000)), ((154697/1000000),(93307/200000)), ((33123/100000),(198269/400000)), ((147311/250000),(763627/1000000)), ((925153/1000000),1), ((240561/687500),(248867/500000)), ((81559/500000),(11999/31250)), ((113909/125000),1)]
def cutGroup6 : List Cut := [⟨4,3,true,(149159/250000)⟩, ⟨4,10,true,(925153/1000000)⟩, ⟨4,11,false,(248867/500000)⟩, ⟨5,4,true,(646477/1000000)⟩, ⟨6,5,false,(4541/6250)⟩, ⟨6,13,true,(113909/125000)⟩, ⟨35,5,false,(724583/1000000)⟩, ⟨8,7,true,(154697/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6973/40000),(31391/62500)), ((81559/500000),(99733/250000)), ((623069/1000000),(764293/1000000)), ((149159/250000),(744463/1000000)), ((646477/1000000),(764293/1000000)), ((582529/1000000),(724583/1000000)), ((161853/500000),(588089/1000000)), ((154697/1000000),(410901/1000000)), ((354651/1000000),(198269/400000)), ((170133/250000),(763627/1000000)), ((925153/1000000),1), ((240561/687500),(248867/500000)), ((81559/500000),(11999/31250)), ((113909/125000),1)]
def cutGroup7 : List Cut := [⟨36,6,true,(56743/200000)⟩, ⟨9,1,false,(99733/250000)⟩, ⟨11,8,true,(354651/1000000)⟩, ⟨11,9,true,(656143/1000000)⟩, ⟨37,6,true,(161853/500000)⟩, ⟨13,6,false,(588089/1000000)⟩, ⟨38,9,true,(170133/250000)⟩, ⟨17,7,false,(410901/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((247179/1000000),(31391/62500)), ((81559/500000),(99733/250000)), ((623069/1000000),(764293/1000000)), ((149159/250000),(724583/1000000)), ((646477/1000000),(764293/1000000)), ((582529/1000000),(724583/1000000)), ((82723/250000),(588089/1000000)), ((43429/250000),(407793/1000000)), ((41839/100000),(198269/400000)), ((170133/250000),(148007/200000)), ((925153/1000000),1), ((240561/687500),(248867/500000)), ((81559/500000),(13621/40000)), ((113909/125000),1)]
def cutGroup8 : List Cut := [⟨18,0,true,(247179/1000000)⟩, ⟨18,8,true,(41839/100000)⟩, ⟨18,9,false,(148007/200000)⟩, ⟨39,7,false,(407793/1000000)⟩, ⟨19,6,true,(82723/250000)⟩, ⟨40,7,true,(43429/250000)⟩, ⟨20,12,false,(13621/40000)⟩, ⟨21,3,false,(724583/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((247179/1000000),(112869/250000)), ((81559/500000),(99733/250000)), ((646477/1000000),(375893/500000)), ((612973/1000000),(724583/1000000)), ((646477/1000000),(375893/500000)), ((149159/250000),(724583/1000000)), ((82723/250000),(588089/1000000)), ((43429/250000),(407793/1000000)), ((41839/100000),(198269/400000)), ((170133/250000),(148007/200000)), ((925153/1000000),1), ((240561/687500),(461517/1000000)), ((194803/1000000),(13621/40000)), ((113909/125000),1)]
def cutGroup9 : List Cut := [⟨21,5,true,(149159/250000)⟩, ⟨22,2,true,(646477/1000000)⟩, ⟨24,2,false,(375893/500000)⟩, ⟨24,3,true,(612973/1000000)⟩, ⟨24,11,false,(461517/1000000)⟩, ⟨25,4,false,(375893/500000)⟩, ⟨26,0,false,(112869/250000)⟩, ⟨26,12,true,(194803/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((259489/1000000),(112869/250000)), ((199959/1000000),(79377/200000)), ((646477/1000000),(375893/500000)), ((612973/1000000),(724583/1000000)), ((646477/1000000),(375893/500000)), ((612973/1000000),(724583/1000000)), ((168919/500000),(588089/1000000)), ((125949/500000),(407793/1000000)), ((41839/100000),(198269/400000)), ((170133/250000),(148007/200000)), ((925153/1000000),1), ((240561/687500),(461517/1000000)), ((199959/1000000),(13621/40000)), ((113909/125000),1)]
def cutGroup10 : List Cut := [⟨27,1,true,(194803/1000000)⟩, ⟨41,7,true,(125949/500000)⟩, ⟨42,6,true,(168919/500000)⟩, ⟨29,5,true,(612973/1000000)⟩, ⟨30,0,true,(259489/1000000)⟩, ⟨31,1,true,(199959/1000000)⟩, ⟨33,12,true,(199959/1000000)⟩, ⟨3,1,false,(79377/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((259489/1000000),(112869/250000)), ((199959/1000000),(374777/1000000)), ((646477/1000000),(375893/500000)), ((612973/1000000),(724583/1000000)), ((328757/500000),(375893/500000)), ((612973/1000000),(175437/250000)), ((399979/1000000),(538939/1000000)), ((125949/500000),(407793/1000000)), ((41839/100000),(198269/400000)), ((170133/250000),(148007/200000)), ((189109/200000),1), ((240561/687500),(461517/1000000)), ((199959/1000000),(13621/40000)), ((188291/200000),1)]
def cutGroup11 : List Cut := [⟨4,10,true,(189109/200000)⟩, ⟨5,4,true,(328757/500000)⟩, ⟨6,5,false,(175437/250000)⟩, ⟨6,13,true,(188291/200000)⟩, ⟨36,6,true,(184057/500000)⟩, ⟨9,1,false,(374777/1000000)⟩, ⟨37,6,true,(399979/1000000)⟩, ⟨13,6,false,(538939/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((380091/1000000),(112869/250000)), ((199959/1000000),(374777/1000000)), ((646477/1000000),(375893/500000)), ((612973/1000000),(347193/500000)), ((328757/500000),(70291/100000)), ((612973/1000000),(680513/1000000)), ((399979/1000000),(538939/1000000)), ((125949/500000),(362463/1000000)), ((47461/100000),(198269/400000)), ((705973/1000000),(90443/125000)), ((189109/200000),1), ((240561/687500),(461517/1000000)), ((199959/1000000),(13621/40000)), ((188291/200000),1)]
def cutGroup12 : List Cut := [⟨38,3,false,(347193/500000)⟩, ⟨38,5,false,(680513/1000000)⟩, ⟨38,9,true,(705973/1000000)⟩, ⟨17,7,false,(362463/1000000)⟩, ⟨18,0,true,(380091/1000000)⟩, ⟨18,4,false,(70291/100000)⟩, ⟨18,8,true,(47461/100000)⟩, ⟨18,9,false,(90443/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((380091/1000000),(112869/250000)), ((213501/1000000),(374699/1000000)), ((646477/1000000),(375893/500000)), ((612973/1000000),(680513/1000000)), ((328757/500000),(70291/100000)), ((612973/1000000),(680513/1000000)), ((51027/125000),(538939/1000000)), ((125949/500000),(362463/1000000)), ((47461/100000),(198269/400000)), ((705973/1000000),(90443/125000)), ((189109/200000),1), ((240561/687500),(223321/500000)), ((223117/1000000),(64181/200000)), ((236343/250000),1)]
def cutGroup13 : List Cut := [⟨19,1,false,(374699/1000000)⟩, ⟨19,6,true,(51027/125000)⟩, ⟨43,12,true,(223117/1000000)⟩, ⟨43,13,true,(236343/250000)⟩, ⟨44,11,false,(223321/500000)⟩, ⟨45,1,true,(213501/1000000)⟩, ⟨20,12,false,(64181/200000)⟩, ⟨21,3,false,(680513/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((380091/1000000),(97677/250000)), ((77391/250000),(374699/1000000)), ((328757/500000),(718699/1000000)), ((12429/20000),(680513/1000000)), ((328757/500000),(70291/100000)), ((83737/125000),(680513/1000000)), ((51027/125000),(538939/1000000)), ((125949/500000),(362463/1000000)), ((47461/100000),(198269/400000)), ((705973/1000000),(90443/125000)), ((189109/200000),1), ((240561/687500),(40897/100000)), ((77391/250000),(64181/200000)), ((236343/250000),1)]
def cutGroup14 : List Cut := [⟨22,2,true,(328757/500000)⟩, ⟨24,2,false,(718699/1000000)⟩, ⟨24,3,true,(12429/20000)⟩, ⟨24,11,false,(40897/100000)⟩, ⟨26,0,false,(97677/250000)⟩, ⟨26,5,true,(83737/125000)⟩, ⟨26,12,true,(77391/250000)⟩, ⟨27,1,true,(77391/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨41,7,true,(6181/20000)⟩, ⟨42,6,true,(5211/12500)⟩, ⟨46,1,false,(73609/200000)⟩, ⟨46,2,true,(330109/500000)⟩, ⟨47,1,false,(3427/10000)⟩, ⟨47,2,true,(336451/500000)⟩, ⟨48,6,true,(486781/1000000)⟩, ⟨49,6,false,(268301/500000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  exact coordinate_bounds p hbox hs hstate91


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-65750854003/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-39757637291/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-135116975379/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-13729330491/80000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-69685882941/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-28904527323/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-7822017223/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-143974511203/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-1190696107/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3162980009/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-82276870247/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-10369819719/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-18151556493/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-18371411781/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-325981583721/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-50596361447/200000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-175281079881/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-4759397993/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-15295059893/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2590784299611/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hm := p.domain.triangle_checked (t := (0,6,8)) (sg := true)
    (ps := []) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
      [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((22864356431/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(198269/400000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(240561/687500),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmmppmmmpl.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmplh
